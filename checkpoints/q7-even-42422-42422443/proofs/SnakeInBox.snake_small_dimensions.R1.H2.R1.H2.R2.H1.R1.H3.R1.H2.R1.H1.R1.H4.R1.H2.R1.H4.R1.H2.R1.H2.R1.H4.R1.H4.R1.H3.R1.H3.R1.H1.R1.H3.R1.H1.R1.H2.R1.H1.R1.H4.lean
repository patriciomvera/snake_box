import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 990895282852429856) (lf 90117)) (node (lf 88521357582479) (lf 113258758144078) (lf 88521357582479) (lf 88521357582479)) (node (lf 102816351084699) (lf 7896134307331279798330) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510305311) (lf 1022431476971077688) (lf 6510305311) (lf 6510305311))) (node (node (lf 1384593) (lf 3211577) (lf 990910678431367236) (lf 1384593)) (node (lf 8486285992611741450374) (lf 16912449564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 112156629172300) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 7305604284502109274124) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715087) (lf 3482023) (lf 10805715087) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 9298276032309361573990) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 6936723447322287325198) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 1144001175697211422) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593222676) (lf 119858445107246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369477) (lf 1130491477735243802) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 7010483406417541988374) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335429) (lf 3162383) (lf 1044956070567280672) (lf 1335429)) (node (lf 53328528777233) (lf 1035945571099918422) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570745373) (lf 13825114190) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523472927) (lf 1044959920871243838) (lf 8523472927) (lf 8523472927))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 11879653541) (lf 117653516222492) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 9371909873022863589454) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 7969732107153134878732) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 96218744414351) (lf 1035914782559600670) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 124809334849548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638077617) (lf 6936669407425293664276) (lf 15638077617) (lf 15638077617))) (node (node (lf 85232590831888008332066826) (lf 98962489376775) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308723) (lf 9371927869829187059758) (lf 12819308723) (lf 12819308723)) (node (lf 135804250415255) (lf 1022407286104293408) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 6936696432321592819738) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3244315) (lf 6936804525309719674918) (lf 565253)) (node (lf 11476983971) (lf 1144040758115811430) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 17046683732) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280644) (lf 124809335472216) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918813498284261508) (lf 3391829) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550791339) (lf 126450683084828) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 136347495694420) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 8560136003903971360780) (lf 2056363) (lf 2056363))) (node (node (lf 99516071190675) (lf 1089564) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842846736) (lf 9372080983420424912926) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 936862535504150670) (lf 138003474399246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056439) (lf 8560009907512451268628) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 14362386518) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974287270038) (lf 136351522422836) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769369) (lf 1022418281489170468) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 990896381961420826) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204817) (lf 3227943) (lf 990895284463042616) (lf 204817)) (node (lf 6641602578041397330052) (lf 98962489376796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 16643981408) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 8412526032412612132894) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 9372062999808240975958) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 6936651389728249266190) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 10603446277) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 1044959918052671508) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 990895282047123476) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 1135006070466150452) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733439131) (lf 1022431475763118118) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484317) (lf 8560036935707285307424) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 990896382364074016) (lf 155655)) (node (lf 105014032031895) (lf 119855693643860) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224218816401005428890) (lf 981886979791339578) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523620431) (lf 1044959920468590648) (lf 8523620431) (lf 8523620431))) (node (node (lf 1646761) (lf 3359035) (lf 1646761) (lf 1646761)) (node (lf 3825541159) (lf 1026932871938015260) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878448541828) (lf 963882476886474828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016101) (lf 6493974566855176880140) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1022401787203895308) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958121) (lf 7969786151448175050766) (lf 1958121) (lf 1958121))) (node (node (lf 10805780629) (lf 11543814188) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447589) (lf 8043699246124900122670) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 1022418280818081818) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114800375) (lf 7969714098252183502870) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335431) (lf 3178773) (lf 7231916400593078714404) (lf 1335431)) (node (lf 10625756950164884619280) (lf 1144031962022789206) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 125358150811726) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 124809335308356) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 15637815465) (lf 136347495596060) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 1144027563506270286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 990883186882166796) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 8412679154799943008286) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1022401787338113038) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 7969687075554907602964) (lf 958515) (lf 958515))) (node (node (lf 120407194820747) (lf 12482723845) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819308695) (lf 1144009971320225838) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 1022418281220735008) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130793) (lf 7674566195271317061658) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1613957) (lf 3211553) (lf 7969840207837843128358) (lf 1613957)) (node (lf 55528357437477) (lf 837756396002066460) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911243935) (lf 126458199326806) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132901) (lf 5903597691702104670220) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863667727) (lf 3178841) (lf 43433863667727) (lf 43433863667727)) (node (lf 6862972516324592599178) (lf 1035953265466703900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 1144050653250650196) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 990900779068473356) (lf 8389501029) (lf 8389501029))) (node (node (lf 98966046916740) (lf 113258757996572) (lf 98966046916740) (lf 98966046916740)) (node (lf 11879702697) (lf 9371756731943835041836) (lf 11879702697) (lf 11879702697)) (node (lf 1071970524325265550) (lf 1022407285298987028) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 990882087907393556) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477269) (lf 14630838362) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 98962489638964) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 1022425978070679588) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072827) (lf 990910675612794906) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598041) (lf 3440941) (lf 990896384243122236) (lf 598041)) (node (lf 8412526040113757855876) (lf 12482723868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 8559955859918876213260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 7896044219945569435678) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 1144034160576036954) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 5903651735997144842254) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 918821194328277022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 9371909854331165917228) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1022408384944848918) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 990900779605344276) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 17046683653) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064487963) (lf 9372062981116543303732) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126020867820241050) (lf 1022418282294476848) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089087) (lf 7674638256163890004000) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 7674737335355692335136) (lf 286731)) (node (lf 720663361889681550) (lf 139646903238740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064504349) (lf 113263388508236) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571287) (lf 1022435875286089788) (lf 8523571287) (lf 8523571287))) (node (node (lf 1812045835) (lf 3522875) (lf 1812045835) (lf 1812045835)) (node (lf 7046766629) (lf 113255335444508) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 9150611993433217990732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 7674566187574735667212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155307) (lf 8043708244528061857822) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 1022413881831981068) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 7969840194643703595022) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563942553) (lf 1144008872278605868) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025301) (lf 9371873826633658515502) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401671) (lf 1022425977399590938) (lf 5973401671) (lf 5973401671)) (node (lf 17114783975) (lf 6936804516513626652694) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3293461) (lf 8560118002699601379364) (lf 1597579)) (node (lf 10805821592) (lf 125353251864672) (lf 10805821592) (lf 10805821592)) (node (lf 138551150198964) (lf 139651802185806) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 1022435875957178438) (lf 827491) (lf 827491))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154485291) (lf 1026938369496236060) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 117654187327572) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 990888684440387596) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 981871586628550686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302181903) (lf 1022413881966198798) (lf 5302181903) (lf 5302181903)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 13690830853) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819259559) (lf 8486340042399976734772) (lf 12819259559) (lf 12819259559)) (node (lf 1108003719927611542) (lf 1022425977802244128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114393) (lf 990883187821690906) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 581639) (lf 3178789) (lf 7010609521500759752752) (lf 581639)) (node (lf 88255274414891845003001860) (lf 810742494416699420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 14630518874) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 990869992742436876) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 96216999387275) (lf 3342681) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538393350157) (lf 1144052852273938460) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 9371927891819419615318) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 5903624714399380570126) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 9060483100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 113261241024556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395977) (lf 1022420479438716948) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 990888684977258516) (lf 1859763) (lf 1859763))) (node (node (lf 10478020865789331144716) (lf 1106016) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11511308765289616048152) (lf 8043744285419708792884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311374549144) (lf 138003474579492) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 6789140497428692369440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3211569) (lf 7969885255928744820796) (lf 1253511)) (node (lf 10847144904496058220550) (lf 13825064988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412161093) (lf 138553901154406) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 6789077436038792790028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957263) (lf 3408231) (lf 5435957263) (lf 5435957263)) (node (lf 130304812916909) (lf 113260301500446) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 1035953265466703968) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 86870478979102) (lf 3825410071) (lf 3825410071)) (node (lf 33538661834773) (lf 810743596881182766) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107603027) (lf 1022424877619511318) (lf 6107603027) (lf 6107603027)) (node (lf 16712114357) (lf 5903651740395191353366) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112411) (lf 963882479369502796) (lf 4228112411) (lf 4228112411)) (node (lf 94905178115550791936065562) (lf 117660227125306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103053766861) (lf 1022431476434206768) (lf 139103053766861) (lf 139103053766861)) (node (lf 1148555360443678910) (lf 6936804522011184791584) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 990906277968871456) (lf 548899)) (node (lf 855771350710796430) (lf 117656804655190) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860061) (lf 13690994764) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523571231) (lf 1022424880303865918) (lf 8523571231) (lf 8523571231))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 11342766245) (lf 1026933971449659420) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 963883576398102606) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 6493992581253686394892) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 9298086841542593069086) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1022424876948422668) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941681) (lf 6789077440436839301140) (lf 1941681) (lf 1941681))) (node (node (lf 32437673631771) (lf 12080685108) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759956) (lf 963865984212058158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130522264061280282) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 7674692293861860409366) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7158066364012550996100) (lf 3277079) (lf 1044956070835716132) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 139647037456480) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 15301640276) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1022435876628267088) (lf 1859779) (lf 1859779))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234467) (lf 119853210615836) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1117012562409111636) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 7231970430594467725324) (lf 1958059) (lf 1958059))) (node (node (lf 83417800140907063963435012) (lf 86870344319004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215841098488869093392) (lf 8486529181489698734110) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 1022425976594284558) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 7231844334202947633172) (lf 2056437) (lf 2056437))) (node (node (lf 981886983751221386) (lf 13825531982) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16577454231) (lf 117659824472116) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348809) (lf 138003474546720) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712016057) (lf 7010609509406131847194) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1630343) (lf 3309861) (lf 7969930285327948841008) (lf 1630343)) (node (lf 125905692565667) (lf 1116987273641295900) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113810124955787) (lf 3490139) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 783713202218582046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 5682272792713718054926) (lf 1941709) (lf 1941709))) (node (node (lf 118207768879251) (lf 138547391594524) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 11543511084) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 972858890016981012) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599349) (lf 7010609506107596963860) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121435) (lf 15436128358) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622745) (lf 9371927873127721943092) (lf 12416622745) (lf 12416622745)) (node (lf 136354006106264) (lf 1022420480646676518) (lf 136354006106264) (lf 136354006106264)) (node (lf 1711436586065690684) (lf 6789149504627947126816) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1253509) (lf 3375413) (lf 1044956072446328892) (lf 1253509)) (node (lf 15503532199) (lf 786460) (lf 15503532199) (lf 15503532199)) (node (lf 97926090784102505085681668) (lf 139654889193596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 990874390789013516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3342697) (lf 3288604689) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 10603986974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1135033558256894048) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958095) (lf 7674566188674247294990) (lf 1958095) (lf 1958095))) (node (node (lf 5972893717) (lf 86870344859678) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 112161863598126) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 124809334931478) (lf 14430134419) (lf 14430134419)) (node (lf 1135043461982748852) (lf 6051252714582900473878) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4228112399) (lf 963883578881130574) (lf 4228112399) (lf 4228112399)) (node (lf 103916399648923) (lf 126456320278586) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 1044959919931719728) (lf 16913244364) (lf 16913244364)) (node (lf 2072825) (lf 7010609512704666730528) (lf 2072825) (lf 2072825)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 8560136014899087638560) (lf 155653)) (node (lf 105014166282391) (lf 1144027563976278094) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 102261024522298) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510272591) (lf 1022435875017654328) (lf 6510272591) (lf 6510272591))) (node (node (lf 1646737) (lf 3227961) (lf 8560262135479863541828) (lf 1646737)) (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 918844288368394372) (lf 1026932871938080844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016103) (lf 7674539165976971395084) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456911) (lf 3359091) (lf 11879456911) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 6936768483318561112078) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 1144001175831429150) (lf 10805780631) (lf 10805780631)) (node (lf 101716973740197) (lf 11677728814) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1022407285701640218) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 7231844335302459260950) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597573) (lf 3211535) (lf 8560036937906308562980) (lf 1597573)) (node (lf 10625473221738958618640) (lf 1117010364258517078) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11658900734476825231388) (lf 117661569302606) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 12913153246644708950046) (lf 1022425980218163268) (lf 12913153246644708950046) (lf 12913153246644708950046))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 12416524453) (lf 6443139100) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 981897974907617358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 990882087370522636) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 105015105904783) (lf 1116979577060229150) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 138003474382860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1712305) (lf 7010456383720266088468) (lf 1712305) (lf 1712305))) (node (node (lf 102815008776339) (lf 1026919677798285319) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606375) (lf 1035923578652721198) (lf 12416606375) (lf 12416606375)) (node (lf 118211661586583) (lf 1022408385615937568) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 7010483408616565243930) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3277083) (lf 8560118003799113007142) (lf 1155205)) (node (lf 12013887651) (lf 1144050653720461432) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 119861129461846) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 138003475005528) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452171) (lf 136347495694364) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 139646433230932) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 990896381021896716) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 229383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1369121227708629008) (lf 95669054717996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781587041621250719886) (lf 1044959917650018318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025429) (lf 14362402902) (lf 33537051025429) (lf 33537051025429)) (node (lf 1107986675349635222) (lf 138550545711156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103971162662587912732344344) (lf 1022420480512458788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 990899680496353306) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3260711) (lf 1044956072177893432) (lf 335889)) (node (lf 8412490009117514285188) (lf 1026919677798285340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 16912449632) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7674512144379207122956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 102265185058846) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 7969669057857863204878) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171532435) (lf 10604290078) (lf 118208171532435) (lf 118208171532435)) (node (lf 1532083) (lf 139649520484396) (lf 1532083) (lf 1532083)) (node (lf 14027448521) (lf 1022401787874983958) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 8560136008302017871892) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 16912449541) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424494424216) (lf 1144013269855109172) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 121510733373595) (lf 1022435873809694758) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980484285) (lf 6789194540624220913696) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 7305793446681575456800) (lf 286727)) (node (lf 105014032031887) (lf 6443139077) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 1116994970223116346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510207007) (lf 1022424880169648188) (lf 6510207007) (lf 6510207007))) (node (node (lf 7379454317793767374980) (lf 3391803) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 1035940071326973980) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878649892996) (lf 9150548943038434689100) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 6789122472035066576908) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 34637904994319) (lf 9371864810638310735902) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849541) (lf 1022405085738827788) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927441) (lf 6936804512115580141582) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393365) (lf 918828890909671468) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 7896134300734210031662) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 1022420479841370138) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 990879889018322966) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3195157) (lf 7969786163542802956324) (lf 1597575)) (node (lf 10625756950164750401552) (lf 119855693693018) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100905971885) (lf 126457662455886) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287299617) (lf 138003474841668) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637881001) (lf 139646433132572) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 9150611994532729618510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 6936768482219049484300) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 7010555477762724118670) (lf 9150548917749667250206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465223) (lf 1022405085873045518) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 990876590349172756) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577454265) (lf 9372062977818008420398) (lf 16577454265) (lf 16577454265)) (node (lf 1108004270019068054) (lf 1022420480244023328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130777) (lf 7969714100451206758426) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 122887) (lf 3244321) (lf 990895283255083046) (lf 122887)) (node (lf 55528894341157) (lf 10603446300) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 136353804124246) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 6493893502061884063756) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 1117018059967332380) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 981902372954128470) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 990906276626694156) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966248267908) (lf 5637373959) (lf 98966248267908) (lf 98966248267908)) (node (lf 11879702673) (lf 102266124582956) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1022408384810631188) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 6936723450620822208532) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 786437) (lf 33537319477261) (lf 33537319477261)) (node (lf 66524279119897) (lf 1026919677798547508) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1022431475628900388) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 1044956070164627482) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598057) (lf 3457325) (lf 8560145037491505184828) (lf 598057)) (node (lf 1368103) (lf 102261024309276) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 138553766936676) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 5682272791614206427148) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140973581) (lf 3457381) (lf 1140973581) (lf 1140973581)) (node (lf 97318390243469) (lf 837756398552432670) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 9150612001129799385178) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 6936669404126758780942) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 927828393583034398) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 9371927868729675431980) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1022413882503069718) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 990906277163565076) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870935) (lf 17046741118) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 1022420481317765168) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14093884496544902529086) (lf 7969786161343779700768) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 990900780410650656) (lf 548875)) (node (lf 855771900802187414) (lf 981902375437156438) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860085) (lf 13690896460) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107619359) (lf 124809335242812) (lf 6107619359) (lf 6107619359))) (node (node (lf 1812062219) (lf 3195197) (lf 1812062219) (lf 1812062219)) (node (lf 3825606697) (lf 963883575726948380) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 963883575726997582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 7969714092754625363980) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524510351) (lf 927828391100006430) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960662733) (lf 1022418279878557708) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941737) (lf 990895281644470286) (lf 1941737) (lf 1941737))) (node (node (lf 14564139161) (lf 11678031918) (lf 14564139161) (lf 14564139161)) (node (lf 103915996881045) (lf 95663954755630) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401623) (lf 1022431474957811738) (lf 5973401623) (lf 5973401623)) (node (lf 17114783959) (lf 7969822184643240591382) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3162391) (lf 7010609514903689986084) (lf 1335443)) (node (lf 10805821584) (lf 125351037239303) (lf 10805821584) (lf 10805821584)) (node (lf 138551150198956) (lf 14362001492) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 124809335324742) (lf 843875) (lf 843875))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959791659) (lf 1035945568885194780) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1026938369496236116) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 6936804511016068513804) (lf 1958115) (lf 1958115))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715618958) (lf 9371927861033094037534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 1022418280012775438) (lf 114912858300615) (lf 114912858300615)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 981871590588432522) (lf 13691297868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819259543) (lf 112162266251316) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 16712114361) (lf 6936768489915630878746) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1171591) (lf 3195173) (lf 7674692308155511570480) (lf 1171591)) (node (lf 88255274414894044227608580) (lf 11543085084) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 125358956118106) (lf 17114325151) (lf 17114325151)) (node (lf 8707908163813707907236) (lf 5682263784414951669772) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 96217938927759) (lf 3359067) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124849165) (lf 94568603549726) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 1026938369496318038) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 6936642382528994508814) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 125351036682247) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466419) (lf 11543412780) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1022424877485293588) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 6936804515414115024916) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 15301640197) (lf 1302559) (lf 1302559)) (node (lf 1405189058262794264) (lf 963869282746941492) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136354006220952) (lf 1044959919126413348) (lf 136354006220952) (lf 136354006220952)) (node (lf 1711436586065756268) (lf 6936714450018637217824) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1384583) (lf 3244337) (lf 7969930291925018607676) (lf 1384583)) (node (lf 10847144907794660253702) (lf 688156) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55530505183301) (lf 139653412798566) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 6936651388628737638412) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 10603888670) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 1117018059967332448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 963857190602063902) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286629) (lf 9371756733043346669614) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1022425977131155478) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 6936669408524805292054) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696838159) (lf 112159112298572) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124557991190806554) (lf 119859250413626) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832845004) (lf 1022435874480783408) (lf 14832845004) (lf 14832845004)) (node (lf 17114833145) (lf 7969822190140798730272) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 8560226086891635212320) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1026938371710943318) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 136353133035596) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523538511) (lf 1022431477373730878) (lf 8523538511) (lf 8523538511))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 11879653543) (lf 1035941170838618140) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 8412679181188222074958) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 6789140486433576091660) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 9371873817837565493278) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629901) (lf 1022425976460066828) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906513073) (lf 6936651393026784149524) (lf 15906513073) (lf 15906513073))) (node (node (lf 50029859676187) (lf 98961684070407) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002839869819446395028) (lf 9371909855430677545006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 124809334964250) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 7969840199041750106134) (lf 2023639) (lf 2023639)))) (node (node (node (lf 106501) (lf 3293463) (lf 6789194543922755797030) (lf 106501)) (node (lf 11208532131) (lf 1035953267547095140) (lf 11208532131) (lf 11208532131)) (node (lf 34638576082975) (lf 15435874388) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 124809335406672) (lf 1859747) (lf 1859747))) (node (node (lf 112711552835723) (lf 3260753) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550774955) (lf 1026940568519524380) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1144034160575987796) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 7674692288364302270476) (lf 1859787) (lf 1859787))) (node (node (lf 83418980732527781374738436) (lf 98959536390151) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879528) (lf 9371972897029367824414) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 113813078204559) (lf 1022431474152505358) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 7674566191972782178324) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1089620) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577257623) (lf 119858847760436) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 16711884985) (lf 7674692296060883664922) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 57349) (lf 3326245) (lf 7231970454783723536440) (lf 57349)) (node (lf 125906229436579) (lf 11677319196) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 139652607492186) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798918) (lf 6789068428839538032652) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113811198697611) (lf 3539291) (lf 113811198697611) (lf 113811198697611)) (node (lf 90673421238059478307602444) (lf 7895990176750040891422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 9150611998930776129622) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 5903633721598635327502) (lf 1941677) (lf 1941677))) (node (node (lf 10671562903) (lf 139646903238684) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 125355869110316) (lf 1482931) (lf 1482931)) (node (lf 12396644407632368042000) (lf 1022435872601735188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121131109) (lf 7231970434992514236436) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (node (lf 16711622837) (lf 1026919677798645812) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1022421580158320678) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 6936723457217891975200) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384581) (lf 3424565) (lf 7969930293024530235454) (lf 1384581)) (node (lf 11745419427) (lf 15301640220) (lf 11745419427) (lf 11745419427)) (node (lf 97926681079912863791333380) (lf 8486430127586663841868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 5903651734897633214476) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5436088337) (lf 3359083) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 125354929586206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 1144040757645852768) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958063) (lf 7969714093854136991758) (lf 1958063) (lf 1958063))) (node (node (lf 3825475609) (lf 86870479077406) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 113261375242286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 138003474464790) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 6125039690877872898070) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615255) (lf 963883579015348302) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399583387) (lf 136351925076026) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305367) (lf 1022420481854636088) (lf 6510305367) (lf 6510305367)) (node (lf 17047716088) (lf 7231970441589584003104) (lf 17047716088) (lf 17047716088)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 7674701306558673305632) (lf 548869)) (node (lf 105014166282383) (lf 1144027564110495822) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 8412679170193105797178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620439) (lf 124809335210040) (lf 8523620439) (lf 8523620439))) (node (node (lf 1384601) (lf 3277113) (lf 990910679236673616) (lf 1384601)) (node (lf 2751782949) (lf 112155823800348) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 1035940071327039564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 7969687071156861091852) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940559) (lf 3391859) (lf 14026940559) (lf 14026940559)) (node (lf 1433647) (lf 8412634118803669221406) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 1022398488668962828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 7010555459613533536270) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 810742494416699399) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995749) (lf 125356003328046) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623812) (lf 1022408385213284378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 7305631311597431685142) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1138823) (lf 3244303) (lf 6789194542823244169252) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399665325) (lf 119860592590926) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288977) (lf 1022431477776384068) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624369291) (lf 3342661) (lf 13624369291) (lf 13624369291)) (node (lf 15637749925) (lf 125351037141020) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 9371927887421373104206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 6936723446222775697420) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 105015105872015) (lf 8043744273325080887326) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1044959917515800588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469257216176) (lf 7305604288900155785236) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 120407194820755) (lf 1135006071070359604) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416606359) (lf 1116988373153349678) (lf 12416606359) (lf 12416606359)) (node (lf 135804116066455) (lf 1022413883174158368) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 7231844337501482516506) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3490077) (lf 7010609516003201613862) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325087) (lf 14362083414) (lf 12819325087) (lf 12819325087)) (node (lf 107598678058756990325784612) (lf 1044959922616074328) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 918828891648401540) (lf 3473749) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758563) (lf 138546787385372) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 1117018059967332436) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 7305793435686459179020) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83572884127876) (lf 1105948) (lf 83572884127876) (lf 83572884127876)) (node (lf 97318524526761) (lf 8043564137036567134252) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074416656526) (lf 1022401787740766228) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 6936714443421567451156) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 14630469637) (lf 33537051025421) (lf 33537051025421)) (node (lf 1107989974287171734) (lf 139650057355316) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103972048106303450790821912) (lf 1022421580024102948) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007707) (lf 990900780007997466) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3309863) (lf 7231979464182001549372) (lf 598033)) (node (lf 8412526037914533249156) (lf 1035926877187244060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 17046683744) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969660049559096819724) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581174406) (lf 3375461) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 7600896314765679738910) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 1026940568519573594) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 990874390923231246) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 10603446279) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 8043744281021662281772) (lf 1466531) (lf 1466531)) (node (lf 14027448465) (lf 1022405086409916438) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 990896381558767636) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214846479) (lf 16912523388) (lf 2214846479) (lf 2214846479)) (node (lf 1531963) (lf 9150611980239078457396) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 124809335062566) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980353213) (lf 6936768493214165762080) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 990899680899006496) (lf 548871)) (node (lf 105014031999119) (lf 6443139079) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1135009369001033786) (lf 1548349) (lf 1548349)) (node (lf 8523620383) (lf 1022425979681292348) (lf 8523620383) (lf 8523620383))) (node (node (lf 1138699) (lf 3440955) (lf 1138699) (lf 1138699)) (node (lf 3288670245) (lf 1117004865827602460) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 6936696424625011425292) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 34637770711055) (lf 927828390294700062) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 1022407284762116108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958097) (lf 7010609502809062080526) (lf 1958097) (lf 1958097))) (node (node (lf 14563877013) (lf 963864887183458348) (lf 14563877013) (lf 14563877013)) (node (lf 101716973625493) (lf 8043708253324154880046) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 1130506870898262042) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130775) (lf 8560009908611962896406) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3227925) (lf 8560081973902582349860) (lf 1204363)) (node (lf 88521290481808) (lf 119855827910746) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 136353267253326) (lf 103916332548268) (lf 103916332548268)) (node (lf 1585320401054597152) (lf 1044959921273897028) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 42333143965709) (lf 3260743) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123428) (lf 981902372551442460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 9150621001731984375886) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 7674638245168773726220) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 9298122870339612098590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 6051252713483388846100) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416508055) (lf 102266661453876) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 1130506871300915232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130745) (lf 990879889286758426) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 188423) (lf 3277089) (lf 6936804530807277813808) (lf 188423)) (node (lf 88253503491431971867082756) (lf 927828389891653660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866527) (lf 138552827412566) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 7674485122781442850828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370651179753903570950) (lf 3227993) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538393350181) (lf 1144039658134208540) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 8412697199984778100822) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 990910674673270796) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 117656804573212) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 1022413882368851988) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 990883187419037716) (lf 2056371) (lf 2056371))) (node (node (lf 33537050976269) (lf 1089632) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405154423310975000) (lf 1116991671688134708) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043033) (lf 1022435873675477028) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056411) (lf 6125057710773940551712) (lf 2056411) (lf 2056411)))) (node (node (node (lf 79791760605869320014184452) (lf 3457327) (lf 990899682778054716) (lf 79791760605869320014184452)) (node (lf 56628003282983) (lf 1144016568389681180) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505150531) (lf 139653278580836) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 5903633720499123699724) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3506533) (lf 2214731791) (lf 2214731791)) (node (lf 130304007577765) (lf 8486340030305348829214) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 9150621008329054142554) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7010456380421731205134) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 927828393717252126) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1022418280549646358) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 990910675210141716) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 113262180548666) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 1022424879364341808) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783935) (lf 990888685782564896) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 8560181050895361425440) (lf 286739)) (node (lf 855771900802187406) (lf 117654187327493) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 33539064438813) (lf 117661435084876) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571279) (lf 138003474776124) (lf 8523571279) (lf 8523571279))) (node (node (lf 9597722763) (lf 3244349) (lf 9597722763) (lf 9597722763)) (node (lf 7046832169) (lf 981897974504865820) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 113256140800078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 990879888347234316) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 105015240155303) (lf 8412643126002923978782) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301325) (lf 1022420478901846028) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906709713) (lf 7969930266636251168782) (lf 15906709713) (lf 15906709713))) (node (node (lf 7969822190145161576596) (lf 11678048302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6936804533563976614036) (lf 1026916379263664174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1130517866014703642) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 7010609507207108591638) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3211543) (lf 7969840206738331500580) (lf 1597587)) (node (lf 88521290481808) (lf 126452763508832) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 14630469716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 138003474858054) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 1117010363385823260) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 1035945568885194836) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 990893082486964236) (lf 2056431) (lf 2056431))) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959233624260750) (lf 1026907583170740254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 1022420479036063758) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395718072385586) (lf 6936696429023057936404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621714) (lf 13825064965) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819161239) (lf 113261777895476) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 1022435873407041568) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 990888685379911706) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1237127) (lf 3227941) (lf 7969840213335401267248) (lf 1237127)) (node (lf 95119098552483) (lf 94563637493788) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551768223) (lf 126458467762266) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113810124972175) (lf 3391835) (lf 113810124972175) (lf 113810124972175)) (node (lf 90671650296583557193433100) (lf 95668115193886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 1035945568885276758) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 7010429358823966933006) (lf 1941733) (lf 1941733))) (node (node (lf 10256777031044749778950) (lf 126450682527751) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1022425976996937748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 7969822183543728963604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454295) (lf 15301910628) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 9371909858729212428340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 1022413883576811558) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 990882088712699936) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646727) (lf 3260721) (lf 990906279847919676) (lf 1646727)) (node (lf 11342766243) (lf 14362001436) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 138555109113976) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 7010438364923710062604) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 117658348077086) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1144039658134208608) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 6936696425724523053070) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 963857190736281630) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286613) (lf 102266258800686) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 1022431474689376278) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 7010456384819777716246) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563215) (lf 1144026464464650316) (lf 2080563215) (lf 2080563215)) (node (lf 105016045559987) (lf 12483035194) (lf 105016045559987) (lf 105016045559987)) (node (lf 16913244378) (lf 124809335144496) (lf 16913244378) (lf 16913244378)) (node (lf 2089213) (lf 990893083829141536) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 990910676015448096) (lf 1138821)) (node (lf 53328528793629) (lf 1026938371845161046) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810925) (lf 138552156323916) (lf 68723570810925) (lf 68723570810925)) (node (lf 5839118367) (lf 124809335259198) (lf 5839118367) (lf 5839118367))) (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 12416524455) (lf 1117005965339246620) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 8486466157483194499150) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007727) (lf 6936714439023520940044) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 963857187447930910) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1022431474018287628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908945) (lf 990874391325884436) (lf 1908945) (lf 1908945))) (node (node (lf 50031738724379) (lf 963869285229969460) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 981880382721572910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 138003474497562) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 990895282181341206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 172037) (lf 3326231) (lf 6936768496512700645414) (lf 172037)) (node (lf 11476967587) (lf 1117018059967332359) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 16643981396) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 138003474939984) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3342673) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234443) (lf 1144034160575987740) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 125351037239380) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 7969840193544191967244) (lf 1859755) (lf 1859755))) (node (node (lf 83418980840614172431630340) (lf 102263507337244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215841098488869093392) (lf 9150620975343705309214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 1022435872199081998) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 1106004) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096216887446) (lf 12080382004) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 1022408385884373028) (lf 53332287348761) (lf 53332287348761)) (node (lf 136904835801273) (lf 7969840201240773361690) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 139271) (lf 3162407) (lf 7674692312553558081592) (lf 139271)) (node (lf 99517413531813) (lf 918829986595848220) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 15301640288) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 6936642381429482881036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198828687) (lf 3277151) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292645) (lf 8486285987109820284958) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 9371972927815693402198) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 6124994650483552600078) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171548823) (lf 774706006252159006) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 126455380754476) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 124809334915092) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131093) (lf 7674692292762348781588) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022421519) (lf 16644087928) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 1035926877187604532) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388194831515674) (lf 1022424878693253158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980549853) (lf 7969741125347505913888) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1646725) (lf 3473717) (lf 7969930296323065118788) (lf 1646725)) (node (lf 15503515811) (lf 15435874332) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943860034904068) (lf 9298086866831360507980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282196222757233557544) (lf 6936669403027247153164) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5436219409) (lf 3457387) (lf 5436219409) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 126454441230366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12248998395249496195084) (lf 1144050653250650208) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 990879888481452046) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 1026907585385365534) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 11677630510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 1044959918186889238) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 6789122477532624715798) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 981897977524863054) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276699) (lf 138550948364346) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510305359) (lf 1022424879901212728) (lf 6510305359) (lf 6510305359)) (node (lf 3227907) (lf 7674692299359418548256) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7969849211738563002400) (lf 90119)) (node (lf 87421577519247) (lf 117656670355540) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150619963546) (lf 9371909862027747311674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510272543) (lf 138003474743352) (lf 6510272543) (lf 6510272543))) (node (node (lf 1646745) (lf 3309881) (lf 8560262142076933308496) (lf 1646745)) (node (lf 3288670247) (lf 112156629106716) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 1117004865827668044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 990876589812301836) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805715085) (lf 3424627) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994343) (lf 8486421095098641645598) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301387) (lf 1022399588180606988) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 7674638246268285353998) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 11543085061) (lf 14563877015) (lf 14563877015)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 1022413882771505178) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 7674566193072293806102) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204359) (lf 3260687) (lf 6936768495413189017636) (lf 1204359)) (node (lf 10625756950164884652056) (lf 1135024762768031830) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021045) (lf 13825212494) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288929) (lf 1022435875822960708) (lf 6510288929) (lf 6510288929))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 126450682986524) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1035941170838765646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 7969741114352389636108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 131404458746023) (lf 963857188119035934) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898083468) (lf 1022399588314824718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 7674539170375017906196) (lf 974965) (lf 974965))) (node (node (lf 102815008776331) (lf 1144013270325116980) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819308711) (lf 1135002771931267118) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270019068102) (lf 1130500274231050272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466033208) (lf 7305631313796454940698) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3178785) (lf 7674692302657953431590) (lf 1351813)) (node (lf 1351717) (lf 810734797835190300) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 125358687682646) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 127558584336488) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 12550758539) (lf 139646433230876) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 1117019159478976596) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 990899679556829196) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 112155286536199) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074416623758) (lf 1022405086275698708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 7231862348601457147924) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 14630821978) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989973884518550) (lf 963869282075836468) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048137830297584074776) (lf 1022424878559035428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 990906277566218266) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335897) (lf 3375405) (lf 7674701321951836094524) (lf 335897)) (node (lf 8412526040113556504708) (lf 1116991671687872540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 990873291277369356) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574514024582) (lf 3391845) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460059277) (lf 837756397747126302) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 1117012562409160794) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 8559964868217642598414) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429708439) (lf 10604306462) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 963864884700430380) (lf 1466515) (lf 1466515)) (node (lf 14027432137) (lf 1022407285433204758) (lf 14027432137) (lf 14027432137)) (node (lf 7852564565) (lf 990899680093700116) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228128799) (lf 16912539772) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 9150620987438333214772) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241098) (lf 1044959919260631078) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9335178535360133824700) (lf 7010555469509138186272) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 8560172043696106668064) (lf 155659)) (node (lf 7010483411371519295630) (lf 136347495596039) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 9150611983537613340730) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 1022431477239513148) (lf 6107619407) (lf 6107619407))) (node (node (lf 1006739467) (lf 3473723) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 1144026463994478620) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1144026463994642508) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016041) (lf 7010483400919983849484) (lf 16712016041) (lf 16712016041))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 7896134291938117009438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 1022408384273760268) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958065) (lf 7674692289463813898254) (lf 1958065) (lf 1958065))) (node (node (lf 12416458905) (lf 94566926254124) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025317) (lf 927837187193028654) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1022424877887946778) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 7305658333195195957270) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 3277077) (lf 990893084097576996) (lf 1335435)) (node (lf 88521290481808) (lf 1144034161046044762) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 138552290541646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859683) (lf 1022431477910601798) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 117654187327516) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 9298194954321929224270) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 7969786150348663422988) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 9371909846634584522782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 1022408384407977998) (lf 5436465167) (lf 5436465167)) (node (lf 974899) (lf 6125039689778361270292) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 963872583764852794) (lf 120409073868939) (lf 120409073868939)) (node (lf 16577405079) (lf 837768493180338228) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270018969750) (lf 1022424878290599968) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114409) (lf 990882088310046746) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 319495) (lf 3326241) (lf 8560118009296671146032) (lf 319495)) (node (lf 88255274378863047984037892) (lf 86867861291036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 139652339056726) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229124) (lf 7969633027961332547596) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81605370723245044590043142) (lf 3277145) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941055082509) (lf 1117019159478976540) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9298140915524447191126) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1044956069225103372) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256524826167014998022) (lf 8926265372) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 1022418280415428628) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 6936768486617095995412) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799962132) (lf 786439) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405189058262892584) (lf 1144013269855010868) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136354006221000) (lf 124809335046180) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056379) (lf 6493992592248802672672) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3178801) (lf 8560172059089269456956) (lf 1187975)) (node (lf 10846892702916925472774) (lf 13690830876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042021443) (lf 136354877866086) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 6493929530858903093260) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3359079) (lf 3288473615) (lf 3288473615)) (node (lf 103915728511117) (lf 112160789856286) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 9372081016405773746266) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 990876589946519566) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 86870344761374) (lf 2214797335) (lf 2214797335)) (node (lf 31339638579221) (lf 9372062976718496792620) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1022420479572934678) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 1044956069761974292) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595983) (lf 17046757502) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550600218) (lf 12482936890) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 1022425978875985968) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114718399) (lf 8560081971703559094304) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 7969930276531855818784) (lf 548883)) (node (lf 855771900802154638) (lf 117656670437462) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 119860458373196) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107553823) (lf 1044959920737026108) (lf 6107553823) (lf 6107553823))) (node (node (lf 10403029131) (lf 3277117) (lf 10403029131) (lf 10403029131)) (node (lf 7046897705) (lf 113256140750876) (lf 7046897705) (lf 7046897705)) (node (lf 113812943986883) (lf 8043744299713359953998) (lf 113812943986883) (lf 113812943986883)) (node (lf 893003) (lf 8560009903114404757516) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 8486430102297896402974) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1022421578413490188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941713) (lf 5903633724897170210836) (lf 1941713) (lf 1941713))) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8043744282121173909550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 1022435873004388378) (lf 5839052823) (lf 5839052823)) (node (lf 16577781975) (lf 7305757412386998288406) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3227927) (lf 990895283120865316) (lf 1597603)) (node (lf 10805772432) (lf 139646903238752) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 786516) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 1044959921408114758) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017453136398098436) (lf 3178833) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 1144031961552699420) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 1144031961552699476) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7010609501709550452748) (lf 1958091) (lf 1958091))) (node (node (lf 46732801187861) (lf 1105925) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1144001175227203614) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1022424877082640398) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621706) (lf 13825515598) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16577454247) (lf 12080283700) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882133) (lf 124809335013408) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712016089) (lf 990893083426488346) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1368199) (lf 3260709) (lf 990895283926171696) (lf 1368199)) (node (lf 99517413499043) (lf 1035922479140667420) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 136354072559706) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 113811198713999) (lf 3440987) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238059478307651620) (lf 7600842271570151194654) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769540) (lf 1144031961552781398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2072813) (lf 990873291411587086) (lf 2072813) (lf 2072813))) (node (node (lf 10256777031044682629126) (lf 136347495137287) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 12396576851988690042896) (lf 1022431474555158548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 990893083023835156) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 15301927012) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 981883681256456244) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 1022418281623388198) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756220) (lf 6494001599448057430048) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1187973) (lf 3309873) (lf 990910677894496316) (lf 1187973)) (node (lf 11745435815) (lf 14630469660) (lf 11745435815) (lf 11745435815)) (node (lf 55531042086981) (lf 139654620758136) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500754985) (lf 7969669056758351577100) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957261) (lf 3309929) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 119857371365406) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1117019159478976608) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 7010483402019495477262) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 981871589245796382) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1022435872735952918) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 990876590483390486) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228112407) (lf 113258623828046) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553297944780) (lf 138003474677808) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089209) (lf 8560118000500578123808) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8560262115688654241824) (lf 1204357)) (node (lf 53328528777241) (lf 1035945570965700694) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 139651667968076) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523538463) (lf 138003474792510) (lf 8523538463) (lf 8523538463))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 15637749927) (lf 1144027563506122780) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 9298122896727891165262) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904807) (lf 86867861733406) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 1022435872064864268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908913) (lf 5903651739295679725588) (lf 1908913) (lf 1908913))) (node (node (lf 50031738740763) (lf 98964972765236) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 9150566940944269787182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440164409) (lf 990896381692985366) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 303109) (lf 3162395) (lf 8560081975002093977638) (lf 303109)) (node (lf 12013838499) (lf 1144039658604183652) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 16912449620) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1044959922079203408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774698310208405636) (lf 3375445) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452195) (lf 125351037239324) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 126450683084884) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 990895281510252556) (lf 2056395) (lf 2056395))) (node (node (lf 83418980840616371656237060) (lf 229381) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369121227842879504) (lf 9298194927933650157598) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1071971074416656582) (lf 124809334865934) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 990879888884105236) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 14362001413) (lf 33537319477275) (lf 33537319477275)) (node (lf 1107989974287270054) (lf 125356405981236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769429) (lf 1022413883442593828) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 990895282449776666) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 204807) (lf 3211559) (lf 7969840217733447778360) (lf 204807)) (node (lf 125906229502117) (lf 12080021532) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 15435874400) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7010429357724455305228) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 6420178585566483398790) (lf 3318163) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511147) (lf 98966650126366) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 9150621006130030886998) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 6789077437138304417806) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429659287) (lf 810734803271188510) (lf 14429659287) (lf 14429659287)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 138003474448404) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 7969840197942238478356) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121431) (lf 16643981319) (lf 34636831121431) (lf 34636831121431)) (node (lf 16711622809) (lf 1116991671688233012) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 1022425978204897318) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549821) (lf 990883188224344096) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1253521) (lf 3178809) (lf 8560226106682844512324) (lf 1253521)) (node (lf 15503581351) (lf 16643981340) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311491) (lf 963882476215369804) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 7010456379322219577356) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 136350046027806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1144052852273938528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 8560009904213916385294) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 1134993976442454046) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 981902380672499858) (lf 1022405086678351898) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 6936696430122569564182) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282395) (lf 113258623926350) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523620443) (lf 1022425979412856888) (lf 8523620443) (lf 8523620443)) (node (lf 3260675) (lf 7969840204539308245024) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p36359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e374865a8ab3156411488bb11fe2132407c90b101e01b2427c8bd044a226442751e58ab246868d0806ca3c72b5421e8ae2a35301b48d4824ca3c31d84364863107360e64123840d0c861f548efc8e9122624828eec18501150c5618a828091932324419c917106546d60c791b4920b247c4828734a3b7476c5a58413168d476e20b841d1759476611291bfa37e20da465c5c90276232c415c9191055172625c85c8a3af46f440651d5909608aa8e9c17b221d474608b8150a39f473c2fd85fd0bfe32828e7d1cf1952183c66b51cf8c22185464c51cd9946186c66551cb99a2180c6524c978c0a182464b51c998ca471e62886111889440e44188729033440c40c51c5894e15228e1c05500ae0f1a483c913120e1cd2466c90b119947064238821922e20828dfc90b109546f648c8818a377022c8dcc1030a8946de0b383c2a36b043404551b380aa015c1e151b1821e022a666c5ff199946be3e685f4a35b11ac2c251ab917e161a8d4c853101920460368811119d469e1c58430a34b01b42ad91a1a342203a8d1c8cd2343242c45c519f869e022a8cec053066921564858854a337041404541b78326022a0dac1b7005a06d28cccc6b232f1b445ad51958566105c1f75193868e464637d8330a31f0f1c1df8125030a05a28c6c8911136236a8c5c10d04694626088808aa30f226c44848f5920223d28c2c4a10cd124a649488890fd71f0c3f5872f07d5460e862891aa3031ab43548453211145fe89886c4a24318cc890517d820603828bdc6bb0e9e17b28bcc2a707c545de2af8542a11f133c045508d8f9e4234204908f06d20dac89f483f922e20fa8bac84d22e72044036508d8f9e1b0c16282c7211945c642588839216220a443c8df110d23f633286908d4f23f4353516f8db613ac8a8513b8f9e1d4c1b4836b227617ba48ec57b0071200e401891ca2db0d8c893516b85821b128b4c0dd0a89459e15d911e91a724ac46951658f9e0b1c0d78408a2c7020c043822ea2c3128411948e18df243a2403c80711c1426e3e7909aa21b01b488683d4a2bf0b1c0d3912f888a44ba88fc7cf06c6447a2e9c7cf06c6111420245cf8b9e021c2e9515d8f9e11343f8515b81aa0d428acc7cf088e42228abc7cf035642528aac79b02ce0f1a8a9c79b078d16be0b385a98b5e1d142d451518df21b128a7c4ed09d200e28a6c7c30fa644948a4514b89421e5c33685490a7e0c9408280dea2931f0c3c186e90fd5451e15486908cbf18cc32f51458c6e1bfc25087970cd9450e14f82990ca123ee31b863b0501202640488fb0d4d450636d901505f60d1c14048d9900e236246ac91f11a944fe278913aa27b02940d6913b89de00e289cc4e709c600e289bc035036544d60528467025a00e2899c4290dca0bea479c8f3125d44c631c863b007144be3e78363081522ce48088b2a25b1b9c874512b8f861faa894c6350ee61b7432851278f36059c1e05125a22a24a2891c7530b6123ce48988f2a243123c32f511f888a100a88dc6b30d52446a88ec5750f36059c2d8511b8ee6194288cc19307c5445e46991159256246a436c90110d9444e07380e5005a01fc0b45111823a051a887c3d300da4436442881191fe2042885c3670eaa04a41e0510988ba12921cfc047053208ec1324395872a1cfc1cf5107821a08da05fc04305de02fa113c175023204e411391059056440e48c8848a20315d42f450ff824604843aa50fd86ba100a87dc79b02d143e61ad83c0828701141ad83670285407e0228771029508ce3cc8232a037406c7f182971fdd406e14982951fed405e80d901f097e405a80dc4c1097a406a808c4b3097a404287bc0450316022a333c6370cce1b1287ac23b04c543ce02c846309c2128a878c057056e0ae4140501585360a6417d500f9b6212c46d9500ba0164054257900ea01712d425d900aa1df090416450ed8986131428e50eb852a0a447f182eb1fa143a63e782bb0d89439e37f84e10d893f36143828d1f99439602b829d0115438e08f8142a1c30a4c1e650df823e062c0a150dd856e1b9c86dc4e50d89436602c84c90115435e17a90d0a1ab434406086e705f5434e1fb81b0a1a3010c05f48539232214a867c18f0469000600980070002433603684911016229e48b88a68fb7202448d87daa153092c20d8804a13f427c3ed891b1012222448183eb0d461cd284fc6950d321cd41f5888d920e244c44648b1823a0522434c7cd2151201623b8767015e18c432388e9100a21a4458909f0d4a140a865c07f0ba143263838548a18f06940d48038a12f15d43e690970bde13bc25250c592562222861c167043114062a684db0a01422e84585eea183126c01c509f8da6427a84cc6310ed21b3484c50bf82ce16aa85ec35d073942ee31a864ea17320dc4858824a16f1e6c3aa50b58f921b8c27287e70e7a17b2859c7c3087e066420a82b307dd42c61b18754a15f11fc01c50ad84ba022a855c7cd0aea42a627585e6a14f1f3484b50a58eca1b4420e87d4a1471f3c1b18402a14324b4445c91f1115427e05782d8a13b0d541f5509b86c60b0420150998496191a45bc821122e22da84bc4eb212b15d42f7509388ba130c3b78486a12324ac494508f8bda1d4c204508d8bda422e2bd857d007108ce31b870104fe19b2118c23100fe08ca844c7950fe1) (ReplayFast.packedGroup 6 0x49be406886504dd49b60c58146a4d702740735269a1fe051a933c0f924cb203443b8340a4c719c48c7c6cb231d498612f8396a4bf445c3ea525d8da21f5292dc771073149660a992579066200292ac773217545f604e917ca4a702740705251824a06c2927c4e10a7d492e3208585247f231c47652378d9e1f4a917c2b508321f548f9d18307dd479e08280e4a3c3043c11751d18eba16fc3d151c5901a21dc1a151b58202022a8cac5750bcd463e23b8640a297040c07245418d6e15028a0c45d094d444e2db87a2a1d71bfc8a550d58f9e48da869c03b23e542fe3e091e0a13f1f0484f509d80a6492a84bc635245d422e01291c49cfb470c8c7492b80ae4502113c1bb044d247e3e6908a9233010c86a4917852e43aa402c059212d1b4e3698804922718cc91f49118f3642fa485c1c91cf924263e3909c920701348e849018c66479a18ac057062923fe15391b491f31f1c8ca48f780aa444a477c09721a50fbe3e383ee8c8318c43204139807a04e232dc6330cb5093e01f824e84a300fc128424d807e093223dc04108f511e60208478816b00ec05a40b1807602c2059c03b016502de01d80b682a701340a94151809a05420abc04d02ad05560268154829f01340a7413d807a04f2065c04b0195033602580cc819f012c0674271809e09c2137c04f04dd04fe01e813e88fb010423e4253807e094a139c04f04e504ee01e813a89270144249449580a21252248c05109211976319865c9183247c46048e7923e239a409c92b1025238e49588ee8fff23fc3ff48a191fe2282431c8ff10c5215e47f8856903b23fc40e487591fe21d2413c8ff104d22ee47f88ba915b23fc45647fd92161ff244fc90b113d21864858860906f242c41b482d921620b2455c90b1155231e47188c6916b238c45a484591c62112353c9010d4d23a6489891090f7244c43d48c39226230a452c91311d1226644c88a491bf226447c48d19132234245ec899117922be44c88ae913b237c47b487791be21da432c8df10c9216646f88589127246444e485d9232224a40ac91710b91cd648487349027240c39a406d902a01b2406c81300d9202e406806c9003202c036401b9002006a3ffc7ff00351ff63fe801a87d71f1c1f543f38f8e0fca1f6c7c707d90fc63e383f08fa71f043e947d98f821f622eec7c50bb9190e31886428c8b18c432246478c62191a854c6d3215114ce02c8532a477014c91d52278c72489a8bec05322f947be31b91eea447157c9115193856e464a87dc05521f502fe08480bea28718d48a15111808a4442884c059221144ce15d9132a12b1f3484a51018f9a440287ec7cf21f943d614c90f4a1bf011486f50e3808a438a926c09721ad0a0602b8280894f016425344ab80b212aa252c0590949128e02c84a28953016425447f18f961fc2844c7cb2111098e02382628bd71f342f545e98f9a17a2205c7cf081517be3e685ee8bcf1f342f345ed8f9a17b285ac5f12169030e02180c28183010c06042458c760912234c63908d105260228148828b01140a240e380a6038a073c05301cd19b631b866c91630114458416980aa05a2072c05301c9037e02980de81c3014c07040c5808603120a3c045028d052e022814a8ca318d4328466b8c6e19aa334c6370cd10986023826084d3011c1344265808e0992133c04704cd1216024848489070124241448980921222243c049090d122e024848a88071f3c20144058f9e1012203c7cf080d10263e78408a14b1f0485246538c6a194a32ac6350ca91f9e3e487e6a47b014c91e4029808e00a2327c6d50c9d47ee36d91faa2f71f348bd48fb80ae23ea849c0492125492e06f809f01421b12444c889125624343d15249894e18e42328754a48f1d540979240a48b1af416382c50eaa490e2bb85790071490635e9240919705e402088caa4831aec053913089e7119c279802d0afd48fe374865ca47b041429a923a8a6714cc23184a4a4770284070523980a6015c19752078c6e09fc903523789ca17bc1ff86c4a46b1b3412582d6a4670d8c2229154a30b1e3437c86370d064612916d22d246301642d4522f8c761af413282fca43f0f7c90f51c5806213b48e2522d8f1a16a42d58465094948ae7618f65038e4022914c191046d489e26384cd08d148960dd81c71d0d488e37c84e10a8948863c791c3078e0efc8c7815f243f0f74045402980e600a4132521d9f5a3e2c0f48efca437009401381b2a4333d9c7e181c11d8d47f65808c63043a2a0244dc78f07be056c1e048919122226c8fe47db8f821f6a90bd09111c948563648761056a10f437891158f824452909c177221d48463b086c90fab1f043ea520f8c6e481a906c2bb05f9482e0578e9490fb21f4435c90110d548260e08d7e8faf1f043eb509d856a4272903c6830f1647ba902c2df0d89480e1358337061d44563ea8929a22a24a2832d06b0c7e4192900ce7d1d1a07047d04e7d8376071c73e47db8fb622228ffc5251365232e2c188ca8b3316643aa51fd926a45228fdc043008e0d1c15b82fca3f31dc48fc488d911a1cd28fcc045008e0d6c1ed839aa3ef092c6e151f5850a379a8ebd1d700d947ce03691d7016d47c603b807b06a147be37a866a8c9f18d432751ed86c60efa327c76f0d12193a8f5c3db086d23ae48088eaa3d31f2c3e7831908ad)) (q (ReplayFast.packedGroup 6 0x2e6e2b9856f19752dde15393369203450402c82ab09921a443bb8bce9177016432b84e10db2157c37c8b9b11761c9433782ab09921a4431a854512021f2c3fa87ed0d8a027c1918b730eee2ddc8a08bcfa4920e0c32a4b778752027c1918b730eee016424684e1265a0f242d5909f0ada2ddc11e877f0caa11ac5e787590f4a245448788f51006196c34987d2979f30fc3bf875d0f4a245448788f51182196c2c286ed0b7e2e9a5bbc57508a62bfc630860118ad2dce1f1845300fe037a480c439091a157c37c86d911761c9433788f309c2195c5cd84c905561a442a2863500b24cb41e483ab074224043e4877323761b143aa9245064615b422b80d521b20f645a4869d98ee18cc3bf87a5122a243c47a865b0d3a1bb44828b7706aa2dca5a4cb4917d21dac6644b498eba1d7c5e749018cae0aac264869107520eac21c848d0cde23cc27085450c6a240460386c506462e1a480c4e10cde195c15584c90d2218d42a283ab0752240421c848d11e62d243628c078e9616ac6274b49860a0ea41d083ab0cae0aac264869109c24cb421c86c1013e2dbc22b820b01aa43641ec8b4900b2195c48f909f2492338465b8ab719a2301c5ea87570efe15c420f9270a13f490c2d54b6f813e1b041d083ab00b24cb422280df00fe03fc1f185210eee49148a04b49860a0ea41d586570556132434884e1265a10e401b82c5047a0ae425384570b56035439e856d21b219541ec846b23b62d243688bc5150631045a6c76525112d265a68b4916de1d941aa877f213d240621c848d18f223ce3c1914911e624028dcc7530b5522ee2af84e10df246e438f86570db2157c37c88bb266b13843e587ed0a8a0c6499991410a42025422980dea283130c8a05333854e0164270932d0936126404581850b561cf43a9874f266a4ce4666c4870a4122ee5cd87fb0f920e9c153871f00b2157c36c84e1265a1be41d083a926660f643ba808b098643b429085f10fca155c362831105c20d422abc2370db2157c270932d00b2022c261852109321204256836d09ea18ec35e9345073a05140168115023e434420482cb068e115c0e985571c1e364c6d98e251b9638fc0df863f1561155e2949347199a054c41d883910b222ec2ab806301f6368c6d0934984720932666cd671ae235f431f8ccca68f01842ab88b9106e055c6bb817d1ac94d161758262a6670ea41d083ab0ff61f2432b82a70e3e157c36c84e1265a1be41f180872376126c9999335090e148499c93438e9e16aa9a0c04123414cfe6b083791ba54cf620a8a5ea6774cec207841114a54cee5a5841b14d14ce63628545266f0b84998533580b218d432886c50eaa08f42a2809f24854cce3ee8773090e14728ddc7c900b249248a087dd0a392e6e02c855f0db2138499686f90ff21fdc3dc87b30e4a2e6c8dd921f093231328ddc4e10abe1be48dc4b9b87be157c37c86d90e4a0a9c02c84e1265a2e6c24c91ba97370e8432b855f0df21b6439283a7054e0164270932d08724ccc99a8347069e487c261852101760bbc17582e1048a151406f911f0416247c66686c90ec2453455b8b9b180e33440ce922e999b33746668cd2a66b13849988544a66742ec2409140a6630c640818350a65f107c529532d8092010c290532b8c721d3c2538545041a16aa994c7cf06ba1dc420486bd0ea94c9e3e78363216d4c960c6814aa6130d8c98453238b6a04dc2b78586a36b46d41985321820e031298fc6ff04fa19b298ec82b10694c6e37f86c4a633025c0d9531781fe031298ac13706f94c4e1b183c0a6230a448b9530f8eb21f5a986c42124bb1d8c92e530b903a20ba984c443260f0b04205530589ba140a2e2d1730b894c0e096857f006206ca2e2c8cf0b894c069228402a5ff09fc1e352fd824a05a297dc1b51f45496e1ed925aa5f301fc0a252f782620f241cc52f58dfe1e5c2508668a5e7092c3b48642a5e3104c484525b86b6496a977c7630fad4bb61b28280a5d70d6c1ed8396a5d30adc17f52e7856e0cc2972c7770ea94b8e15b86c4a5c3092c1bd52df8e0a112c3f852dd88ee191a12fc25f07394b6e1ae924521f94b661fc8754a5af453c36252d590e6220c1ea52618eee4982949c6ff25254b4e3bb90baa5a3025401c52cf8da21f4a940c76525014b3612f8650a5970b1c20352c9883e1d943eb52c7912a20b409c52c59026246a8bad17504454b0e4078824a583022495fc0850bb14af63ac9236a5771b0c17f52b9820e148295bc081010a08ba8bfc1af035a0ffc8bf52b581061212959c1910bb2020c11a52b1a2060d0a957c19907d94ab61ae8398a55720ac40552a984be1b8432a52a78dbe121a952c6970fa54a8e38386c4a54315bc2c2529f86ba1d521b7c8c311d2241c2c3836f0f4d46868d08556a53b200c3e9529b8d921d843e95299813e039a94bc2bb21f94a5604c90d0a527128429f529188c2120a947c3210d8922ae45588b8a51b19bc2d987a2a51744943ea5289826e107c2c587d5250f231c492528588ba128a462c6cb0b6a1d9c2b784770b0a13ec45988c4a507066491740d18586034419850fb824a43ea940c41f0fa949fe3b19236a4fb11e444c806c91c7238c48644818dbe120485d527b87920e5a92ac6dd24a949e604e80dea4ef200c487527583261762939c75b0ce21e92938c355213d) (q (ReplayFast.packedGroup 6 0x423e09587549a030d6c3aa464b847e0992254c64b04c901ae29b84a880d301a4032806b049a2164418881f19e704e400780b099bb01a40328011002a3372676c11f0289339e1d783a50ea93376058930b027519363268486999b1e6c2d54cc58a1e120a46ec82711b92f9e04b80c0979f11748a08681090d208e04780cd016646f44114bcd82724c740a8484186ce00e241fc11b0342054441b8840902f024405881a1107e205a5d8c09501fe03823f5d091218a1faa447c7510e860f0a398c7c70e561a9c44789310fd51cae3958731175744ac5cfd0a107d52e6e04c810b01812e4e27585ee96ef490c84f85a702c643025b9c2a104c92dbe8a7931a96db0a8c1314b5d8f1e0efa5a6c10d219d2d260ee816f266e046c412883702a12cf6024908e802f45cc0368839115e054c00b8490920312f431580fb23c9155e326848a86e31be42af86d916ee1c943dc91bb06e1119606a80d708ad0dc62af86f90db20ea4270853f00b215142ab932d0d8a027c1b883ab08ca148c28e80ff22822d2484f44658df2157c27085450db2155c36283230a7e2ddc39287b905560dc41d5809f075211942f887fb16e62404331c5750b55119637c855f09c2151436c85570d8a0c8c29f8b770e4a1ee415584c906e20eac04f86631202129c5b9846507422f3c3aa469d9182243a331c6f90abe1b64270853f0a8a2ddc39287b9055613242ab86c506e21a44331809f055e0ea433780590d3a4cb421c83c9213e16ac11e82b90e7a15b432a846b0a322cf41f1818b031e2d343f28c6f16ba30ec5c9933b16da2dbc5604b9397622f7499e8b6f8b7e4cca5b6c13726763d3c7a282cf1cb92d365b78d0116da2f9c6638acf0da22d3259ec6f90abe1b64270853f0a8a2ddc39287b9055613242ab86c506e21a443318323055e19bc34e932d167a115c1ec80d521b12cf621c83c90fea114c59e8b6f98e22fe45b7841716b92dbe3ac91af0fad2cf66768b3d0c0233da331c32309c22dba1b8c6f90abe13842a286d90aae1b14191809f0a7e2ddc39284c905561ee43378059265a128424e86630cfe333407f90d901be082c243851d172611141b84b93923e2d2615c90d086e3027c19180ff01be0dc45a48bab17252e5e67985b519892e4e191809f01fe037c2298c6c9693336c5a4845319b92d2621c83c917261d743af83d9178d0dc6191818f08720f245a487e90ff62f3c3f283a107b21d542b68b9f06e2312c5c9c77d0f4a2434848912b0de22e642ff8b9686e32e7c3e186310f0a2e6c5c98bcd0f4a16dc48788c1120a161c1b886050c222f5a5e6c6050c22339a5c9c785172624bc47487a518792e7e3b387690eb62f325cdc7850fd22e6c9a88b9f225618443788b9c973f24bc49688e911161e945cf8c0b12122f7a5cdc785172624bc47487a517352e4e3c2912b0c0a1bc45c94b498c624d3c9a58b48973730f49a88c6096930f241ec8b9b169231dc3c087a5121e2ffc3e3890506aa2f129a8c5b526654d3e627934b8fea17d2999d0730c523ffa5d5c6050c2233925d2c69322552e7e5d28bab0bfe2e7a8d7c921123623a486287a50e5e0faa5bbc6f90abe13842a285570db21c7c8d786c516ee148437c855f09c21514081853f0db20eac9a69333228146be8d791bb8f9246ea8d7c6f90abe13842a286d90aae0a9c18c81030a7e016499687f9243e43b49a591aea69b0eac1d391eea697020c261835105c214829a3c11b029d4d0607780ed1fd14ce60c5838b07c54cde04980cca66b03ec0788ef0a65700f4020803f1e8d2aee3cc866c8aaf13842af86f90c6e18d42ab87b905561a44264853e8aaf1d0c3a786370d3a157c36c84e10df21c9455d9223041614fc2f7932b21da155c63787f90be9155e29484f50abe18dc37c86d90e4a0e9c34e8abb2446081410684e10a7e4cb4029863b0e86036484f9141265612b499a82a726621484177810308a6021c105879d0aae0f8a99ace391bc639146da8d771c4e013c14580fb02de4d022abc4e10e9e17bc2af86f90a7e157c37c86d90e4a1d4431b873b0aae16dc2dd8cbea49f12f471f4abb89c2493c55d8544a51308e41384be98c6a18e429084c3090d2aee3a187490c6e138408183192666037c8a080950a411a762af84e10df21a7429f48bb9c62378c32c8e448d3b195c2af86d909c21be445d858f2282147434e8abb0ff21ee43928be9235f46bc3624c0790b220325f4c6570b1e13848a085210c76042428e8059265a151404a831901be082c48f85f495771b642af84e10cae22ec2c791410a421be42a28be90d3a2aec9448c070e494a2615584c90d2218d436291bb8f961fea603d3350ff52aee36c86570b1e450429080950a3a123421c87c90fea17c43f286c50c7218ec31a84a7010e022426482370e4a0c649a280df0416301c8dd92891c2236d46cb8e271b9a06fc308863f15754a269388c610ce216dc65e52718b6a16ec61e51bb98ee18d43388c6c997733f43388cf4980f39146dd88f31c7e385c6cf862b037e2b1a5f4c4e10abe1be407f85448d3b157c27086f90d3a15125e7c7dd0f661fea34ec6d90abe138432b88bb0b1e450429080990d7a1b0402c848d265a1be421c83c901fe0c8c84e820b08a62ddc392866f0f720aac26490d911e61a44253803708ca0eac1d08b6f07b2247c3aa87570d3a) (ReplayFast.packedGroup 6 0x18d431b942f172a13445a4943da57e1a42a1dc537094950de532867114c54cae31f8dae996b0e7c4474bc782de05425a4c7e5085618d431d942f172a13444ef879d0bb2021413285cf0b1e064c0c3816b264a2f1c3728e471c0a18e431a848726561aec31b82cb052e2d2429282ef1b6e157c2528cb509764faca1accb31be94fae028804d1ae532d614b8e231bda014425a8cb381f247125a4d4110d7a15ac391852905fa030404b80951b6e37d46cd8d791a7e03e45a44b95a85e277c3ce842b172a021c04484d307c650d25cac9df172a16fc9f54b958dca10aca17941113be32d49f585bb286e50e4659934328721e84042807b0c7218d424386b30d7a0d343f28e051c5237d487282a3075237946e78e1d065a18fc1838b94a8731f9472354378e3a50ba9f5c7e51c8132d631c8635090e1e7431b863b04ca1a4465a8e271b9a391431f8c38996b1f942dd86370c6a1e743488e470f42381465983e3030a4d0a659c6350c6e32d43388cb2978f1b94215942f2822277c3ce86350c6e18ec9f59229046e021c04281830312099434887e5268639042dd85bf196a2f1c659867128394d0e3a19342a85f277c3ce842b0c6a18dc372942f27d6506c9f39229046e021c0428691286b1f9472394339c821e84702543189aa1a42a17c7e5285750ac6db542d81aa1512a15c6291c7550a66db94279c7618ac72049df8fca277aa01c7430ea2500aa12c6350c760a94132524b8d9611dc92554239b5e160c6da54218c6a18e4243541180ee02040858111212d503ea078da2913b2274406540f8cb236c29afc30926bd31be28784cb0909277ea08842b0dca0b2c3fc942114fe503c1a682830c6a18dc6db8df5043e08841a18c6f13be276c6348873238a220c33983d31c8e0aac70251b38e861d448d953e9808a4fa2a07cbc10c6a18ec132863728461a44043814b281e30f2a11c6b30d7618d431c9423090e1224265852305de1c92a11c6351c8e38a46e7863f18d1508611893eb28364f9c11b80850306507e3a187510c6e18ec1e083c3089e0a02a0ecdd31ac20ddc704541b80ee01e411b54198316052aa0bc06d113211f2a0ac92d11160fb2a09cdb70c4e3902448c43d11222422a08c7f918c1503e09b8d5ca81b34840e38d5ca81718d431c9409899a121aa03cdc10c7e37f29f5d3eb280b063c03b8236a7b3203c9ec53f78e861acc35d874f0b4e14fc9fb54018326022c1539400a80705941e1540185460bf29ffc10b0ad54ff614083c2a7ef4fcc35d874f239a17bc9fb93f9164e4fee30d8b12a7f306a40d29130a7ef187c9fac62119314fce3a186b30d761d3c02a805300b216c42a48a190c3628029f8c2a304c947363f491cf23994fbe09b8c36a7db36a46d083771a8d4fae9f39356826704cc1ab837ca7d3047c04b9130a7cf02040868107212d4f960408236a7c71dcc3f352cd8eee4b3247ec4c911f9204640885c2915712f4312852b092222ac2aa53e1915a233a9efc39f27ae1b8637090ba91fb0a7c47e4a3d8f4218fc51e53dd88ba121a9edc4eb0a8916962d185a50ea94f664258228a7af08ec13053d58212434281ec30d20794f4e1b482c508054f4632a82a521754f3e08481110a414ae63d687b30ea91c6e08792b88e231c6c38886c4a79b01540298218a79706ac89d93c6a7931b0c162891d0bcd4f1e0d593c5081544ee3a9913aa78b1b0c16282c7123d4f0e0869228a7831bdc8ac53698556063c9b453bf89c2157c94953bd904e210a9ddc78f07814ee60c18168a76f1c0c8ae53a78f224e9a9dac7d324ee1e8a9d9c703211144ee2f784f122754ec62ba85a6a75f095c9c853ad89421e5c2d351d5901e47529d5c78f21614ea68ab81ab0d86102a9d3c44726c1439e31b90e6a74b11ac32050b18f9e42c29d1c4e521294e861508350a73f206c058539d8356174a9cdc8e70f4523b621c90a2916b140c45a88eca733133c24546818d021efa9cbc7cb0f2a340293dc931125e23ac47486430f4a091c93d53958e8e0e5a9c8c35d27214e4e27291650a4a147408590d0a72342f41cb938f83160512473c8e7121d4e360c891e0a7174244895538986060bfc12b82bd00714e1e3a287bea70b1e3c1ed90f8a7071d9420987d4a70306342e852cd8dc24b3296dc7cf25b54dfe3b187d282b300cc0168159213d4df687f936ca6f703b40eb8222a637129c25190f32635049e09481270ea94de604a80ff21a203045d880df26ef13843839350a6eb4dac4004527822e04f228fc5270d5e147a28dc51b0a1a1b12427c0fb109e15529b9c369058a10229b8c139079a4dbe4438830a6db06240a248a390b2228a45cc0fb109622e4112855503a614a45d8536b906620540a7826f03a60c1406f4715807603dc400470b8e2a1c2c36253698f720f8a9b3c119037604ea9b2c7bd09aa1a4432a87bd0daa1a429b1c7770ca9151e457883c8a8315042a353618dfa1fc29afc80d10ee0cf29acd3590c164d643018adaa6bb022404285d0a6b7053c00a826ea6b32e2c3038ad6a6af063c11b53558516434a9a9c083046d4d4637392e2a69f20cc481534b823a0512985c107245146ee25a880e96bb0d6c5ae51238f36059c8919154a35f1e64380827f0cd5145e35786c305f5142637287750fcd0f1628485170d890ef61e28747077943064fb86151411)))) (q (q (ReplayFast.packedGroup 6 0x22141e8467d9b5636a43a886350e7636841cb8373288909b609f86e50e7623cc3f386b30d7a18d431b82cb05fe0bec13685530b8236a46da8daf1b4a05fc02084b9052619f43928db30d2203f426491c500a236c233ec6350e3a14546dd87a11876306c23b8c688b83062408382368aa7021412e814a84db1b9435e88f305f604fc39d87510c6a18ec1cc82650102021411b8da91b56351ca118375176d04fe37288f30d7a18d431b947d027e1c7415586910e3e135426484cf28a20bec1c6946f0aa604fc31b863505561a4426784d50dca23cca2886bd0e3e0bec1c682ff0992020c03e80750e3a51f413685c08cf3383c3158e108b83517453c426d8e9e1d0c3a88a5d012e2f9c89884f5024a0f1c2d6837104d9154e3a7813f0c6e18d41558691099e135439d86e511e6514435e871f05f60e3417f84c9010601f403a871d0fce51f43a187510c760a041d69473074e16b404a8403018244c427a85f1025e06d406e945d28de29e4136c26d1a9a355c6aa8d531ab603e422c88aa84db07247078e0b1c2238342c18c92827f1b9435e88f30e761f9c35986350c6e18ec136813f125640549a294730e4a041404a847d8a2a030209fc6e50d7a23cc39d87e728fa19e46d5826d0d66368c09f87230a2a042c17d8da517ce0304560838d1afe02546a38d2b065e070c1848a5a827f1b9435e88f30e761f9ca3e86791b760a2c027826d00861acc16587251b660a9c175834f097e368465382391b5e18fc127885110b6214c42b881511be226441782710cfa19646d88059027e2f9c9f484f51a8e11f4a2b9422827f01646d7803f1b5618d46bf813f0116131c6da8c5d0b8216fc405855308f904fe0b5818b0326351ca1181c306f204fa33cc26d0dca1cec47986bd0fce51f435986370c760b2c33c8acb0e4a0a9c175834f12562f6ca414cbb8c6a18dca1b8a66994f18d431c9478980f0a441458dbc97d3301c1294bdf808200fc6e34bdd897e12ec7124bdb8c6a18e45ed818b28f20f8c1b68ced17ba087c1108be9037e360c6c98bdf1b092fa66e18e0f1bb22f7e01f8291097e013c11c91a897bb18d431b94691b8637647058bdd0c7e515c67886591c192f766e18e0f1bb2384401f829101f612fc027823902fa46a25edc0430fea1d0c3a787510c6a18dc31c873b073a2974a2883e317ce064c0c283c706e212942d6945d17b64fdc65d4bdb99aa329c30d8cfa959f18d431b8bdf17b619c45ee4acb8d7a1c8c28a810b05f62f9c560838d2906297652e81c9037e351252ecd510376362a33cc26d0dca1af4479873b0fce0b2c3e88e170cf21c8c28a810b05f62f9c560838d1b3e0db46b081c3023205d4963945e8cf323cc70b826d0dca1af435986370c760b2c3e88725054e0bac4958dd31bce0a1411c8679039206fc6b08d9f12ab062c676467994f251ac0c983e306da093442a8895084509b637288f30d7a51f4165830105fe0a8c560838d0e460d1c33c826c917713e486946798c761b9447986bd06020a8c31b947d05fe0d1c1408ac106da1c8c1c686bb0c6a18e41658a8b09ea2fa424384ad099a2b24a3a867914ba277ca2c817512a622ec31585bf1a3a37844ab9354917718dc45d8de31a3e25549aa4ac99b5636ec6858d471b66368c6da803b039a03dc05b804f051605e48eb4a8b8c6a18e42444679a8ea29744ef9459007a05d409f882f105619e44a9c0f301f6347233cc6350c6e19e45658953159219dc8b946798cf22b3c4ab867522e519e6338867912aa202a4efc9df15852976a358a7884db18ec31b82810d761484a409475290a35846928e2d1c7e379c0ba80f309f212dc02790d3151609b452e5487901e202c40d8cf3905633caa42d475290718d453d8a7f0c6e19c453e54818c6a18dc6d58dbb1a16351c6d98daf039a13e4546947f951619c4544547d831e08dc086810705fd51ee0168144a8f314642445477807a01046a95475a8c634540e38d50a8c70724a3154738d6618dc31d828128e30e9c973546f8e861d3c2d386b30d7614fc6a38db31b6236d4a118c92a8db0e34560546b9c7e18ac72254698c6a06fc6c78d830c7e3172a33c04f009634baa32c09501c5518e0e58d04a8c351846fc82871bcd518614a828b1ba9517e70b81c908455176a2d8db50c4a36caa2dc6290c4e38e2a2ccd5b0c56355aa2bc193098e1762a2acdaf0376363aa29c08100fe0f8aa28c08701120f8a9ecc0f927b1324e29585911925513e101822ca7cf01dc9f3544d83fe07ec1e04c858312052a641cc87190a19c4641544b82a223242e148ab8b2222aa61dc6350c6e30f461c86711875512608f8148a88f438c03893e8903306f440c54458c7e2f92a21ca6f14e611dc53d4bb3976e2efc23b8bb2a8832084065481981e602440ea80b110320892a1fc8471066053a888c63b073e09940429111111d50f629591a0a7e34fc462f5439899650829f8c67118b92d2631a863705561a4404383e2958318d431d93f093bf18d431b8ac10ce22afa479c8f31692277c31a863718ba317c338943891e72d244ef879d0c6a18dc37288f30d22134c26787e50c6a1aec28e8c5d183230dc23b8e2891e71fd414f82ab00f650f431b866f16921d0c3a8871d18be31941df843911e612349fb543d93be1e74a17c6370c6a1354a1e4b95805a03025a4c9df0f3a) (q (ReplayFast.packedGroup 6 0x2e5c66d489f827e06541368581069a227a4efc19508b609b409a813f0dca1cec47987e70d7a1d4418082ff05422dcc1cc8ac3113e2b244ef4ac3922e268e6c581bd1a29065647986bd0dca06544d1830105420bfa4d1c6e511e60654040873b0fce09b43598be70a2a268c150872493471af41a682fa832b1b9439d88f30fce116c09a821b027e0654037807115862f9c28a85d90fea268a561c071004e1b9439d88f30d7a1d4431a863b0602331c13249a3a8ba4fcc51c41958c6a1b9439d88f3027e1af43a8863b1796065403f81091bb1065637288f3027e2f2c31c86350e761f9c22d848704da04d410d86bd17d20b2c3e8808b02d62b0c175809717ce4fa48988515022a04940ca85cf0b1e268c65d8cdf17ba38246788d6093472f9c28a82eb17be1d4439d839727d2268c6fd88df159d268e5f3851527d207244d18d61097e355a567ce171aa2382c6b78e0f052e12ec567804d01f6200410e934e958705ac37288f3027e2f2c31c86350e76116c243826d026a1af45f487510c760b2c180826506da0e6408f818d2262023404e8ac319ee2f9470b8e0b1a2a384469a84c1052e010407987a1009644325f2c1cb1a4a346468f8d0309820a5c5f24cf79bf6072c6894ac393be33dc70b8e110f421c8c33c8ac297d3011c021830088b709b409a813f0dca1cec47987e70d7a1d4431a863b0fa201d403e8083010e0224256845b17962fa465d8dd986020994676839899ef1f442118897103a520c69280f30161277e7048e0313be1c8c3158e0099771d4439d82cb05d6025c9f483972262045466f89a319e238246e08379197533c60ba88df258e108a66fc7510e760e5c70b8dfb11be32ea5f4cbcb0596337c70b8dfb052e05ec67882eb012e2f9c9f48dc32262146428a947711be04947058e0f1ade18fc07d804d17d133c6676947499bf2f2c0e489a319da518a5f2c0410f42012c076910c93471d4431a873b05960bac5f393e9072e352428c851528ee35846a78d571aa60a3c1b9863f02f603ec4d18be897971af43a886350c761cec17f82fb27d2376222dc4ad04da04d409f86e50e7623cc3f382cb08b62974451817b179633c45f281bf1b3e361c6c7829701f2010460d8cdf1ac52f960bd84ad00fa01d470b8deb1c160a5c07c804117ca44c408e8d6f19bf01348e24be5810e51ea455d1730f4222aa5e5c8f3026a116c52e808704da04fc372873b0fce1d4448b8d8b037a345417583970295245e4518a5d0ea218d431c873b039606fc6848d9f05d651e41cb8d831b1e4c941b9863f1b2e1e845f248a39bf606fc6c4445b811209b409f845b0b02227e479826d026a04fc16587d1290618d431d8e171b3e227c1328dd306e6297a44fce170ea218d431d873b06da0e5c2119345112e349440e889581e6191604880b088b71af447984ad011209b437286350c760b2c17d824704ca1f443fa845b0c5f520c70b445b8ea21af4204862f0c6a18dc39d948308b6367a2c0d4831c1109b609a813f0dca1cec47987e70d7a1d4431a863705961f44337871d0fea1c7c17f82fb19e2091ca1282a507321a4403a84ad09aa13249f4826d1bf6380c7008d890c5606fc53c426d8ea21af4204862f0c6a18dc39d88a30b02116c6c38293128609b22c0c67914f1116e1b6842314fe29ec5348a7d150622543bf875b0f8e0f9c1f49149113e24c4497927b11d623a448386cb0c8a1e8c2c0845b08f1228e451805104a7094c1498deb037e361a451ce0d037e3642129c17b04da06fc6f582531c1509b60bd8d871b1e094e0208cb2826b18d431b88a319be451c09f86e50e7623cc1368cdf0d7a1d444518ac907322dcc1808109245236a46a3817727da368431c8635281236bc1658dbb122e18fc65d82531796173c2ec8851026a163c0c3883302a635925b9c6350c762dca66fc6350dca1cec479826d11462b243a8813f07321af431d82fb257e0992564c18d0bb1228e31c86350dca1cec479826d281204fc35e87510c76020c043808911462b2417f82fb018209940168cc7828a0e62564c4d1098e13542568089010e020c31a863b059630ec6d48dab1b5e36ec6d98db1052e014456493452902342c07b84f9183605146b2811f02e235fc0e290d2959336ac6d486bd0ea21cec18083971b422f9c99283731afe351c0e18cba914709b426884c709aa12b404486390c6a1b9439d88f3281204fc35d87510c7613d42908ac90732099461d8daf1b624fb46d084591b760b2c48b863f04a6228c23d4c3b810e4d4a564c26d0b9e131c60d87430e9e16c2136c13f0dca1cec47987e70e861d3c31a86370c7618e4165826d19e2121c0418087011212b426584cf098630ec18a848909ea146411b8da91b6a36ec6d18db115921e8432c8c1b198e33dc2d685b519bd30ee31c863504da122431c86350dca1cec47987e704da121c044813f0e861af43a8863b0a320c041328c3b073137661cc826499e31af431a863928f20bfa649c7510e860efa61dc3c1183706049a54bdb821a2ede0c482368aa7154c132467d88aa1fc2136c26d027e23cc31b863b0e3e0d34391834f068e0a0433e82371597060c44748df91be35441b98d4891bf0dd41bb8dc28cfb18ec31b82810c6a36a46da8daf1b7636cc80b8da302fe010414b87a1009e19f49a282651a160db407b910c9157) (ReplayFast.packedGroup 6 0x4d161509344a68303c49a0533581fa4cd2489c7831225240e0b68902862b0a6c18a486f81de0d04a20886ea9df03fca77545f812a517aab1c18919d9394e0818e52a7bb130c9ee546581fe51929d9c45327654d863c89360a5531ddc954528589864a12299c4c50a6544262619108a1eb011c87a55618e0e037419a555f888e428aa93c3612a4d55760e38f52aab70d1c9745559a30e249c3eb468ba18a0faa240c68b0901555ea5f86688d271a4c34c8baaaaab13542ec41b7854e06da6ecc18b1bb153ce24194f3090d554e08580c49bb337641c755518b2a046c0a954ef812a2ec438380dea7c31644312801727c2170a00bc5910a561242002c0510b2a000e00b8005000653ba969c26125a6098aaa7c28b0c7e08e4127554d8ede1942aa5c52f03ea033aaa4c6f90e4a1abc2a255478e0e150a2abc4cf0aad5516312852f0aa9550e14b817f101d550636d8724aa7f05140a5802d003e0974868553d82125422a9dc10324f154e6075808f0a5e18a4a4288b70aa954de35c86c30a91337666e8068aa6b043c11b5533821614545f3553183ae3832a97c78d0b6154b60879228aa5704140715529814a028c36254e182165382a93c35f0071549637c84e12a471b643625521923e547e0d6803889f71b3c26e84faa363060c8d8529f8f9e4a7aa8ec6d909c2488ca8dc3132a33040c84e551789b613eaa8ac5bf0f4e1cb42c255138c7218dc3a787430b4e544626284a486670624116432b86661ae419553e38dba4f8aa87d0fd0eea3b5635887e6819311040648ed4aa03540428e52a7a54e148a849d131212611743aa83690071543649188eb0c8d542e39f83c0aa13025c86855078ea64f1aa82c0bb2a070af405355018dce434428f54ff8dea19a2a7ec6f50e4953ee8b988cf0b8d53e624194bf08be14faa7bc367025d5236251948d094d423e096908ea9eb023ca7a53e5810a4f92a7ac0eb016553ce36f8650a9e30b9436240198032093aa77c83902a553b611c826ea9d70f1406054e9808212dc8b954e7898e022aa41c0932905539601d80fb02de07540268302a9c7131429b84a2a9c31444060447d821611f2a6fc7b10f56049aa6ec1bb03aa0892a6dc37707a953661bb92bea9af06442ec4303a2e620e40a742f985f21ac418154d58b1e054aa69c5470929534633086fb0501533e01690d0a99b2f1c8dfd1bf0451532e0e094baa993133c24354c78992129a370c2610dc20992a62c5190181530e08380c0a20b04e48828222a983041c86843af8e6e0ebc1cc52e586b64b92a5fc45d0986120aa5ec4cd0ba152ee04880b2a3b305bc0ea91d902a152e60808234a96f05c414b814f07a652d6443883aa96707ec97e54b1811e52be07580cca95b049c0b443b387660ee43aa54ab909208aaa54c09501fe0302a53c11d041a05a2a52c3ab07421d524c0c9831302022aa51c2ab07c5528604b8918a93f047c8fa51bb80a246ea00fc01f004e022a00ec01d004a022a80fd01f02890e3e87f814487070e3c1c18754a93b12c4295855499e746f4679549b80fe020c2ec5499809a07548ba54978f76514c9145495828e407e80f90fea9271e343c584a6a4fb014422c927ca9230aac348548f83c22f1aa46c6ff0cd54d9e0ba9366a9170e2c86f54898132026c36254858a5e0794066464d899e19329ebc29927ad520e29680cca90307a418480caa8fb00c4241547783d24cda09fc03d027d124e22c8659092551ce1059278a8d3023c27c80b4a8c7061c97e545f81fe4342a22c043020e022a29ac5350a721b1240ec843103a02ca454c4af08b2124423c8893115150fe38187f08a1310ac284543788c2122229ec53b0a7a1b12189c313063a1b129fbc11906ee04e216dc28907990b5616a869905b54dee0279355901a4d4e44383cca69f013c25a8659101a21941385311807e05cc02684c126214d2e0b7811b03aa47640a752c78fca1fea95fc28f079947d60c68144a197020c86551a9850200bc06f514785560a8c3284005915a45cc0028490a21b1b642924e53813e0c4c071413b844a441409d439187221ecc1f14cc589963312706c093019537661c894189217242c72981bf1cb935be3ba877304c9268e4d181cb037e3422678c2fb060204240604ceb8b2a35f266fd015062a0f0266dcd1d0c56347a65dc3db2831303e5cb81bf0cf1301e3138e4497bb02748984bbfa67e385a5cbcd970c56364a561ce17037e367a46fc8df1b8237ec1bc8d4e93bf03b469d41358ff204d248bc373177d23ce1ed8ac0913f306c6b248979a8e05e46da485d86ea05dc09c462f82da045c0a745818e861d441028201078d116e5ee8e2d096e38fa211cc0723ea374a136c0150499094e1bc9348832b05f40ba8d5a827f45cc417813a826b23cc16587d1027e04d4136845b032a277c44f82530b0205ec31794831bf2367c14980f9122e35f45618423112e217443a884906724dec11183051a86074c567c0ff012a037a561c36d06ea22c46b0491782f6046c0ea88a3a87e088a129c8f30c7218d424382cb14ba228c60d8917037e385c70582531add245e6cf8d8f1ac6094e25d804d04a5227e4ef87510d7a23cc0ca84090c7218d4372873b0fce116c243826d026a04fc35d82eb072e227c52e88a3122e4c9470b8d8b1b86382c708863f0f42303c0ce8ceb212a))) (q (ReplayFast.packedGroup 6 0x39eab36d49b245143ae875809f0a9108d60c882348cd31bf433452e38dca04d4971566b899a122ab34c7930cf9599e02480470ca956f6ade8482accb1e4c2d3566388a64d8233ec7050cf949d6a289274abe715bcaf956618f42400ab2fc23b05f959764618584acb705942bc812eacb319fc8d75657ac661612b2ac79b236d594e12b82fcaca31d0c1b18445225e069c8e181a3226157e627086f90db214fc91193dd2bf21482b27c79b24895936a2f8542ac971cec31a8cc6abf302ec05e80dea60b246c46995cd0ae224844618923116657e498256498d761d52b23c4c129f544fe1af913eac8b549c3aa55f78ec61f042b795f6ac87306c9c256418f1e1dc41ed87be880f102c203835d086d58fe36f852088f718fc23d53878e7a4e1ab1ec1c11d2958ee23b9516ac7304dc4d356378e0e1512b1ac1ab225d58ce337846b217558c61ae9596ac5f1e2c33446a78de61a9ab06d0c511a615c40ce960c8cdb015c02c866c90c709bc4318838ac5b0224140465f891a197ab15c23b078558a611d8280ac4f4704112530786c64c1aacec4472b39557e15d955e8c9b118432655f78c6657dab12d0ff029156261b29588ac4713ac2f55621a11e06c2b0fc4eb22d14bae3b892eaac3b113c97f561b889e449ab0cc7770901231e2c288c70e69585e0ce9605231b46341f756158aea1d52b09c6eb1011584601b847f27a1583e0cb83f0a2271d74889488b91aa222cb06c5dd0d4a0fbaadbc75d2b6d582e38384eb0d89582604b81b8ac0f121c28f469da6c611ac34e5605833a57327adcffb038e3d6ab01c1ff04591a763ae8651073619bc098869ca2271e04889560181f64762affc75d07920e243d39363121e11ac4608584abfb423c0dc469d8d3a1622afdc3ab1bb157e60e0858aabef1e1c48355f584d60f241df557d86be55f2335c6fd0f2219aaaf9c5b70b0d57c62b884df0bb93e3677f81f51f1955f615c957cabdf1c14228908889074d8c2418650abdb00c401a81b09e0b079478255eba5524b34241c4cf090557a6270852284bf1ddc12f50db8db2436aaf3c79723dd579626d8502abc73d8475f81c7200157861538350abbf095c18055dd9f1207d477d55db9dea07d47bf55d9839a4002aebc29d07c5575677e81f51f153b860f081e51dc13b7e76f8f7d03ea3bca76fc1e103ca3b7aae9c2bb06ba10942045297884a4a5aae8d3c522761022857c777215d573e60d8216a60f111c20586b922b13d467a88fb503823ac2225c44b260d57362b884dcab971e342d555c99f6e3fd40de8eb49cd307240e58e6889bb13742ee55c7a912030272dc1c90396396a678ccf1012e0c02ae2c42922cd570e08480c4ab831aa435b851c88bf117c2444ed59daa1022adfcf13200207747ce50af8dbe42ec8578650ab7b096c01c509b8886426a7d9cfb31fc944de0189136ab771124ac74fb39d5606f47d955b983363eb2adbc7810b6e1e9aadacfed1ea206ec7da55b39eae3edc0e08eb4893f016424f8038ab631c148ac55af8d6e17baad6c10b2a1156ae041922cab53306c1cd55a7830e05a297fc79925fd56962b885dcab4701540298216ab4301fc071469d8d3a1e8aa68c4670afd24763e7840b0eaa423c0d7891ca28f0da4ab7840aa2371b743b993d1009218d43aa908f226a1184362857f228e0efc9eb94d12235451e3b986dd228e09841f1911b02be53441e3559fa7a20224267959ea287450c140559f84c21942aced0a30d724222acdd3c52276102a857c25b215d4f4632a93d104c139f61b193090aea06bc2bd8e7d04f600e2accc6d90df21384911853f28be4f7429051698e0e45a2acbc2c10892102aacac4e10db2488ca2f8522ab27025c0614cc786ba331c08f90bd16da0e62663c35d2722098c04282a3198d480e37a8725240647ba9cac737272956460c28168ab1f0b0487e558d823a05a2ac5c4e50db245faac4c2bf04f60912ac3c6c90ec2190aac2c4e50bd544fe3a98361227e17baac1c5e90bd615f42788038ab0315ec27785e6aaff1394896557d84ae0912abdc6f90a8955e6ab793728d3f1bec15b83470db60cb41cf82fa8d17246c34f868a922315d448855778576428aabac2b70db61b12ab9c233235e132425148e18db613ac470557186c61022ab7c02f006606caab6c02f057233c2ab5c0af08363a72945d28b225555a69c1918325e14abe1aa8411255d52660b7949896df18dc5b74003809a000a980c7cf260145fe3e7917ea1d718dc875400589660012ab3c28f26a504ee0ba813aa4fb12bc93e534f85164d3a9e4c2c727912f2e3558bcaa6e305dc9b8490182fa2402922c7cf2489492602c9248aacb01fc6765545897a5512aa1c4c12a854a863b192a0a3b3046c8ec52bf82de4afaa72c11b29c952060499480a9bb05bca6e415980f205629b2c2ab26c91cae34d872aa12f1aac84b4227807a089aaa8c1732aa1005e2598016a36301548d853f782ee4fdaa41c0f1290552160789484892712ec24952e58c6a4b92a68c29f29a151a6078946884a70a14129439183160e4240cc16f1031208e0758822979f133c5e7533d881e4cf2997c41d265d49ce3bf9272aa1f13342ea5505884e543a254c2a50951529e2739504a8830604a535349850a4d229f3c6ab27cd50463559410912b06f444a4b5d87b62d7298fc799263d) (q (ReplayFast.packedGroup 6 0x1f243ae8b5910262ef409b90a904963064b4984e50be22be47b39081184e17ac0d781ad28920fdc898916b170649ac06450818df2157cb2693dd0a393d9e2f88b590d9a0d8c84d9393170611ac95792170c8d204e1b1877d11b21d743ba84272c965a8484d8c450be22e0c2b785b718324abc23b965c8da71b8cb4b45178e7a179a1f2c8d90dae29e43be87c30c7a18c43e4875d07ca04d43698bbd026e10441aa8bab17061becb46834718324e6423b851710261f943ef8c451ece21e63cd96248da723641f281350efa1d743ba8509085617c48598c19125e145cb628b8287cb0f9431e88d90f3a1b4c21687e52d6e31142e785b70c36309caca8869183250dc23b90808da72d641598a79082a23643ae86d3177a04dc1aa90a904960dfc60c8879216a4314b0746d396b229e431e835b0eea5a842f88c1908ee02bc3698247072e0e741ec8145006a00b424480c31d7124d6b6f88d88d3b1e044094589926a23643e48a7918a2317436b86350ee61a745fa842706c64bdc5de8c45026e1fd463287810c6a1624497861b255e309c5c184eb22d516262db856f0eba230c47493d10b111a7646c87e50c6a23649e38c650efa1f1c1f28a7913a2273420687c90f3a1a741b6813706aa10b45d58b832cb255d462f84f109de18cc37488412356204c57c8c45089e5a8a5d5c43d0de20ad45d5469d91b218d43b993c718ca1df436b8a790f3a2ef41ad85092d562d6462285cf0ade16dc30f95eb183202bcaff8ecd0d3a564c99083931f9240741138f6cabd718d446c93c718ca1424b558c452b2a505630d8c26a7a358cc88953c78fea236249ac8d92dbe24d43be88d90eba2fd453c8c5118ba0d8c84d86350ee62e0c957892f118642cc5de813725ee57cc62252f78aea4c9a957c6f113a22734895843908824f1a91cd529036146ae0cc843f282a44aa49ac8d92dbe314462e96b511b21b5c3be93e30be224d457c92af125e1dcc53c87c70f3a44ac21c843d1706596462f863325ee2ef409b8355102631143cd85752d46447491c93d090271d742b785b7102646aa97bc8d90efa4f8c2f8893515f24abc497912b087a2e0c60c863514f21f243ce96ab2bd631142e78b590b6e186c20a80af184e3af4b0f8b9b2c154abe46c93e30be21dcc31a8a790eba21ec47490b3177a04dc208835506fe091c32886550cde52fc889911d188942ce47488c311b21d741ad96ab188a15bc2db92f6926b10fc8599187126a44ac8a486210de2187cb6850b3887e29e495790b3177a57ac5ac56df8fea3192b6ec735224d5b6e8b486c306615b660eb9174ad6b1bc43748b832cb2317a91fc1e51e19223623b918f247e4a82379c6f309b62022353c4172d6a4972352c44717e9137e26f86a68d4315c409b875d06aa0674208837d0bba1a94350888d07e15b5e85595f90bf15b569b88586ada71ae417f56d1988a2e0c62f9161184d4f1e9e38af8ad9f1b5485d56cd8db60bf25d2cba50fa54a3697a928d27595b2e14b9370ad931b6c17f56138c66584ab63c611164d4a9646a8803254a5692b62c43d2d21236646c879d0ff5515e84d93d3050123669e0875d25ba10e4229845117ea318c53c8af9170610640cc82b50f3f47cc3eb47358b56515c2d8437d86aa1d7446b88db11b2230c43d91870b0e0df41f8879f0d461cd2b61c4190fad5b062729194aab3104caac559fab3e599c04556bf887655a2b5ec10101c15aee39d863521ea0e5a420c365108148e609a86e50f9a0adcb0586fb068e4b8c91c82fb05fe5aec34f839f17620cbab5dc1350dca1f343b982590eaa0d9cb5d565dacba24baaf5c35b2bd6498412f803507b2051297bc58725ee56da9ccd3990916132c392458d8d961632b5dc6c309de13c45f48038ad731e4c3aa56b7ad561aec8ca4a87950e11dc55f56b5a30623e2aded6672b795ace1c28754ad63132c29f56af8dee1fc2b25c3632d5618ec35e964b08115ab62fc90aaad571f342ba879b2d4d5aa6023804507394f461b294bf27a15a9e3ba8d00ad4b1e4c3f852dd8dee42222c6c3c908ee1d7445288c325ba463c12387a1072a04c42c656a38aea1e6c0b39127223a515c2d5558d83025632aabc6f52aad5a8636b87e6ad3f19fc97a569d857a1b12861c44f2185555e33f9557217522d606e832a8a2f1b2c23b86d70f921bec1a392e3056e136428b82ff048e02a445a92dc9997187c665469f889e1a7ab4dc1ab2b2d5a6615d9524ad2f17c43f356958df2157c392569389ca06ac2f885ea9ab351246ac56918de244aab47c79923dd59362af964d2bd14fee14c8280a7eb4fd430f93faa7eb4fd4593538ba716246ab46c7cd0df64372b44c7e51e9158663f28f3ea1cb085c06e96848e571a8c39548e38ce249cc471891281a31bec13d83d90f360d6c8e1961925ca4394921834b01a1328eb44968d0c421864651568d99d2185c654568b842e084c04e80e2aab355644845689966e2cc430a8b12a2d71bec8b555758df655d2b43c4cd0bb15a162d585a90aee1292b41d46504215a0614d8350aaab057caaa567f835e06b4898567daa525882382c7cb0e0a4372afcc55f2bf156562af9594acf719fc39255e98db2157caf456798abe1384290567788a64222b3ac4292aed59ce213959cace30e5c6ec839cacdf097c6ec9260abfb54a4afe4e7b839a) (ReplayFast.packedGroup 6 0x1dfc6148bf7087a44ac4968803188d30a63bb96b718ce17fc614843908822bec8a6c9d713aa4f2c6294c29918a17fc3ab87770eea1cec8a68c53233223843048c28ada34ac487056b5893616c233bc0c92d6e23143bb96b5056a319c37b8677188f57fc53d46778efe1ddc2df88c506da1d5c39b89211236230c47490c523a21e9c33b87f12cee10e457d90810c02181c3058c53188e30a4853819707e61ccc1ac96d4ad6b5adc18287770eea1cdc5fb86f722ba2bec300860b0c0e314c61496b5188d5aee36c916aad6f03243bb8b852d6e5aecb61c77718d95aee3bb86090c1a18144eb89d518522bec24c8c46ad6f1ddcaf78b84ad6b42ac2fc96d7090531aeac585f8918b1dd43bb8c6a913b153426d88c48cf7227433d56a7813a4942b51c53f2d3b131c2535697813a06c2b49c78d0f7d59ee9328293052a1e92b3cc4eb27a1448e3c787bea187114c96e45af857e57ca24cc1670f361c1c06e844f2186085cb3c912304f609dcb3d909f0b5e16ac05184990ea60cc447f83c0acf7064404584c709a21502891c44f22464554ab0849b05862102b3cc0dd0e0e043c08696daace700bc01981b8acdf037427590c7093643229adc7250dae1fea3c4c7890fe120de41b886126b5597604780caacaf0bbca9e56518eaa423c2f081b8aa330ba49eb54dd8206546437c80e4a38313340248053020606da465c1c7119538360ee80ed29ba4704706413d82f2046409e564d8cde194ab25c4e10abe14729f0c4b327c14a8e16092a2ac6754946185611a8f64f52b07d58723be4a6a44ad1d711290bb637d82b7068e0bb417f560b88262f1293bd277242158163a896baa2d71f3c8b555ff8ec65b0a23dc4bb08f543763e690dcabb3071caec46df8dbe5842af9c7cd2c15436e3e690daaa8b03c4aa2554b81e2552aa40c0ef290105660388158a4f71b5493d55eb8db259e2971c7c925c54dee35e9650a31f1d9c8c752f38d9a4bca9bac04f26e92f960bd8be486df1d7c1b7509380b2424a483c03f26f5239e366867125e6239c93948dbad16040c10b46698f2219a246bd45f228259e2351c8d711b6241c8c386a307e156f62af853ea74b4e9494d55998dba599aab6c477278d555e33f8652aa2f248c45993c6a98701fc2b5544b8ce2162c47391d0a74b19c49d253d181ba43229e3c54d2a2d4e9693b91d0a7331b743b985bf0eba230c474965723a12f3608b8bcca7270ad41f550b58f2e42d29c5cc370bfe30d2972cc250bfe309a96dc3472a814b5e22e8484a55f0d1c392529d8bf2588a93dc6f52cf5498e392851d0cde4e925d2c90f121a200c8488ba4a42f1be496b51f382e6512a8d5c2572ad91a6e3e4869aa28f0adc37d83470659446e37d832e827b4aac09e50eb856e10b226ec19d09b942d625085b0a1670adc19742eda9520cba16ec2dd05da1b12463c63108ee231a56ecad725ea2b72576cae525ea2bb2840c4192d8606648f949358bf2179a489c2bb06a1241636a88e38eee56f246cc41914f11f4e349928a86fb15c41be469b8e0e4b8a34ac19d16610df61be86950d364e2c3e948d5854e43da445c35d073a047c9c846d3893611a228bc4e50be2145c3694813806606c23bdc6d70ee6555a379c5750bde440427285f88d4b4a744874651856a1bca2eec4e50be246522c5c75d24c50df63e08905120e24b44908ba481a3059c3cd873d0e7e5b72064c0c901a22fd41be84450d4a2be430c8c6486fb03445fa80c914f215c43ae837d188a16dc2c58bbd026e161c45f88d30c1e309c445879511aa4edc0cd8af88b170df462280d117ea032446c967311150df60688bf511b259d45ac89d1139a032453c879b06fa2ef449a858b18ba42a460c8615184e59d4241458b926a1df453c88d9139a27440688bf50f360df45de81372cea0d8c06485710bb61f243ae879d0ee61b74b27840b2236451c919826b27ae09f4b5a86510caa317c337846b0cba204c2c5437d8eea109c96d40d181a203242b887c511b21f244e88a79177a067409b84110d420df43bd877d0efe1e04af896050bba319462f8c45184e306426c88d50c6e1bf425093b30dc643ac36240d181a2311406493c711152356af8943f184d222e3088c648907157cacc40d181a203242418439278e31943be8a79033a23643ba835b0ae21d7430c8af9089e2e0c378912b125a235444595f12c0a17742068c2718321a5c9df927b0ce2317a241c0c901a223649e386d718ca29e40ce89d1139a18f43cd877506b6176c3e4861915f2059c893915507920f6413588e318be18dc37a92ff04fa5a9c1c78b830af2490c21e952909061f947e044838eea1f24b5085f3073a44e4b4e90f481a3236406496df0efa1e6c1ad857114f231740ce908116b210540688439111624b4b5a912a81a329e41ad879b21022d6420a87c925ca15dc36e819d139a1dd42ed861915f2449c8aa826b21660e2432884830cde19fc0688c5f1706244c21e888b11e142ce3e4879b0c6a376453c835b21022d6420a92e50dba27444e687752d420e742f9825b01a2490c8a18b830dea10f4a948fb8a10318d43e4842b2cdd3d9e87a83c29183025ca614813918223c22c4d2430b5903262c48935019231421f2c441225503261f288d917ea0324b3a813511c21114613862115f1032646c86d714f227444e6877d0c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x181c33793610e5a17bc52691af08722b940cb922f26b11dc646284df15da032439d87750eee194433480d1061e181c573472d8fe21b6486a4669970a1c14241458d8e5a195c18788c509be03442db91ef250e163432d8c250d922bb43c087770eea1d5c35284e10eae1e8c33786690db2157c9ee85f50a391cb63ba8c5518b20c3c3648757118a03443c084df0b6e19c49da465b81a2231426f86030191017e41687fd00be04e2328caed08a62ca22c6caed16f232321acc4e12b79034646284df01921cdc57696af01a22bb421c844708a611443288c050b1a2b8c56a830f118a137c8c786c9174a248c459956d10da0db43ab8359032e2bdc9d18af486b30ad491783588b1b0c3c46284df174a246c86289211186463c2df87770eae25c44368477240616342c2866f081a1ccc56d939315b91946305830f118a137c328918f15da1144229844701a21cf432d8c43184a27244e38c55246e4bd232dc7770eea1cf432d8b850f4916365d2892111d2230c23b858d2a29196e18786c90eae2dec5f6928314e119463058aed08a2114c26f88c5061e1ddc3b887750eae1cf432d8c710ce21cb2068c4df15da231418787750e6e18042fe8ad926c250fc573865101a2463c64e4ae79632463c58b4ad995da57bc2fe860109be15c446285bf061e1ddc3ba875708a62b6458c8b2d170a2c24925928d0ce22cfa56cc4df118a0c3c3bb8757231e13ec4368971970a2bc2436cbeb160d196e6178b851839194657687752766034464f44df95da1cdc26f84532d5d137e61b8651061e2ba4ae68aed118a1d5c39e929b1246248447a88e910da2b9c2fd8b1d1842137c590877f0f4616ccb3295ef091a196c56c44dfab9a2ba4328830f253621b457385fb163a25bc4b889230d921f04318873d09be30b458692378e3a2782616c5fd0ca1308694d89230d921f04318866f0ce22c8426fd2f5161a137c8d78ad890db1804328c75715d230b491b886d1842246c61695f515d20c3c36486312bf22df43288c12985b30d4b3184392bea2ba4576830f0e7a1cec37b90db055e13942f781972536246c8628c2d07dd598e5768b298e6e5aba436c86d15da1cdcb31486d986a2bb43bb87750e7a1cdca1f8b29170a21b291bd2371825598e228943eabf357bc57655f5ab9a2fba47cc41711f2460e8c19210ab9b2bb439b84472d5d0ffe1ff93c4aab71324252465b8dda196aaaac6db2ab519463e38650a74b03248c7c77f27491cb68c788eb122a16fc8e8872d24954efe11e82c8a407480c8c753a788322a0a941c43b25051ce636c873b0e72157ca9295eb0e4a0904a4482e105914d4e3018a9e994b040c18b968097ef182c6524beb97ee307c5bccb790dfa59dc5774b79861e4e9c36493530eae4d8421c8beb2bde2de49418a6ea74f1dd460e535397ee4e9c60f4f5b9eb63ae2638cc2f189a4d4c63853ad9356264c4948940a6a74bd485a955527594c7e2069210a54316dc943c47724fe4a1c950528d8eae1cf497a93ad0cde16cc9255203a3be49fa8f7c77518b10f9637883e4a2e31be429f42d785b203d416b514d8442073a882c28f2b0d42060a793531075419627290c7212933062df80c88ab305f407d855898d3126c29f4c47a2e20f32616c41914e5302e373851c97ef1fa4576c77117ed2ba63ba8c3e95bb2bb45744adb95ba2b6a602c775160123163b888c517ef1dd43fd4ba58d924dfa5afc10917cd278625090b525264c7c0b2914e92631b0cb1a453b8d8614ec19a48c58dee1dc4462967715fd23163b88c610c1624c43b88c5713c223143bb87710eea1cf439d87390e6e30f4616943f10d213ac21c8b290bde065c3538b5f2aea2e924f0c9310dee1dc43ba873d0e6e301462b89e113ba302c5fb8c2c98171cdc60287710dee457457f860b18c130163b88bfa97ef50fc43484eb18d617ba498c9310ee217f463044df856a137a498c93127662fda27dd29b1242230c49188b30ae211dc27d86250b092fde3b88aff0ee223143bb8bf72bde30b40cf81d3170a30146148601183130163008cc097ef1dc439b96af088e18046054ba58bf22e16afc848296532e4c3d2820b244524ce2b78932962b41948194b058e7a1cdc2d849338b6a1612068c77101a124c63b88c2c918b1dc43ba8c7490db1dd439e87a58bf221a234cd18f23be1f5233bc17522090c3e3b88777061e31a232ec92111d2248c47a877f0eae1cfc39b865d2bea1e92187c777061e30e21f9c6fb21b50c3eb5b88c507e60324378877d160a44ac496880326fe1b1c34c8757259e24cc403893110da16fc5d287a723a20a5c337867706da1cdc90191ef0a9609ac316830f02f603e4b684b0587e610e4220843d07e6231406485ff0cee1ddc3048605162a243c401927f160a314c5c28bf6962b03241f986050c121df42ff85bf0cee1ddc3ab873f0f4e2c541e4914d16512e164eb89d527952ca68938c04962b2c5459487570e7a4a321f9c3f30eee2fdc3bb88c52d8619dc9b08c4708721d5c57d95ef170a0ad48408a7aa33313942f751178a4217e2623c6772cc65b0a582cb29162a4efc58243f3ad864e9c33b43598b7e248448d88c311d243141f987330e5e0d642c391d12d961e9a614d5cd222e49fa33bc677019124a637882b5087a106449495fe8cef19dc3bb8c6d2d6e1ddc4628c670dda) (ReplayFast.packedGroup 6 0x31e435e875123d6472c20490a322da438ca3a8a82a397476c7088e0f1b5618ac63251b58e861d4431b863b07820c54447519ba65636828bbc6791b553d963a186bd0ea21aac17e9177068e0d341e184571eca05841069240a2ef1af435582fd068e0d3447d516d8c6a18dc31c8da11b4618fc32c8daf1b62130c88483710909456e1bb8dcca2af03642a24ac3881a0724561949f1ac145367178e2309f2346a897cd071aea13e46b85121a2422f12895cd4d0b0637b2890c24b1ba522366368c791882313c60f87611119447e14f88faa22b1d0c3a787510e921cec10181ff248d439631a86392991435631b86392ab542de31a8c6ca0f718d46368c41221e12b423a94211c5941b66278c65200b17ec62d4f6f8ea21d0c1df83f7013a238c13b84569ecb1d0c3a886370c760a041df88e308ad3ae63a1875106320c5c1df4cfd8c6a18ec1748ce18542098a198c6b30d7a113ca0f82010661330e3a18751077e0f0c0c182030d661af422b94b9065d32be9f390ce991b08b41df8203078521f61aa87690566092c91a887d06f531f66e7863f1c5131d635d86350d5618e42658c2f8a46122244acdaf1a32363c0798175112930a6339910e97bb04945ee48d38d661af48da88fa84ef1acc35e8277065d1f8eb1c895a8ddb134c39444df8192330a099d15f026626ec9bd9233088a45b414e879b06c6470c3f1827d09be490c1f180d1264d137e4dd879b06c611148e1916d2466059c0c986ed034e068c26f47e3826626ec9bd9233088a45b414e879b06c6059c3e79457185e0fec469842707c6064c0c78c29042e16a43f1853c9853021c64648d3888a234c3cd96ae91a731d463e8363088a48cc8b6829d185e065ca2b83fb081a26ec9bd93a90f9e316c63c87d71236234c6208c292be258cc60f4c8d83265a1263ac133191a31d43b18c3c98eb31d4646c75d0eb230fa63ec7e902661fea63dc10d2bc131c626885d88f6b13448cd46ed888a45b40c58193137648cc14e879b06c6470c0b3840b185e596c16384de8cbf3f547f682cf1d2916260648c6089bf1e6c13e849f0b1104ce1b18445275226ec9bd86ed2cea0aec897819702ce4e143e7865f081a137c9c5813318c631445de876518c61f5c614891b1832234ca9295f1184d04ce1b184452752137c09981578bfe29da099c363088a4ea40b3938522da26ec9bd84df0dda59d415d912f032e4e2c2fa87cf0f36226ca4a865f081a0f240e9858f0f6a31645dd8765026e4b2478e8921124a1eec3dc887b108a3db47b781330702453463881568f6b17fc26f46ed8ff2197c2228167270a10da32fc9bb0f360d8c22291c322da059c2e9911f26021bb439e87b50b59137e3fc865f09be31e232fc4df0cbd31c69888838985f565c3fe828091e300dc13e84a48ddb068c0d389bb246611148b6829d07f60b1424f945689bf11148b683631136059c3cd93b72cd24d843dd84df2d09197e222916d02ce4e143cd8bc51882197c39e8c2e8cbf0d8c22293a918b615c4638876513764dec8b683c9246609ac3cd91c302ce593c993912f0aee15e40cb81a700722a0c13d827d026e2e1c63986ed25924a9449088f1118621ec2c393150b661cbc32f85a898e3103420e957716c526ee4dd8167088a0d8c4e692ff2cd201f48b6879b18e243943dd87fa98e31114a02916c937725044e6909b084e26643cd8363088a470c919916d053a59d44e6909b084e01e41f1876d18e226ec4c44c7180f201dc01086dd2b3d26ee4dd8045008e04dcb44824b13a925664ac841b134927362228021246645b414e828126c20d8c9d489c713d617fc4e64c2f8f6a16aa616c4cf29f1308642090b6983b1a34347808a980b1e342ec486d89d621b25f6c07100ea1fdc2ec4beb80ea01c42e84ba58df2016402984e122ed2e7e8b4915a96f7131c268853e96f345a43c393d0967f56048639582965b1a0cb174b2988ee3ae2590c77f28952c663b693aa926324c48ab4b1780aa01642d84b0d8f360d943aa4b09a2621f3406887550af64ebc01c4b078c4a40124dec9bb137a022a576c0c1018a1b6ca444ae980b2539a573c6e50fcd2b968348ec3039a3d92463c767118d2b76a29935695b741b47b0858320ed2b6688485a892e31bc439348e3877e08241e148c5838e3ada436c7030a911e1e26284a68dd71e1c37547db81a21f3435d84f12c891a5e3e696490bdd16362bd857d0d5e1632282c4ed01b215221f8c7db07e113f6282869709f91ca631b86350d211c9e88a87270e522e7a393d12b0e4e4452416c2a504c51ff61b482c508151f4ea4480be8dd71bac89047a589de11a23bbc76b026e0dfa12fc4252ba60d7412f895524c11dd604b80388d271f34b0a468b8d261f4c34587d48ee3330467e85b519c11d5e109809d042d1cb60688047008a0e6a334c5fd1861196e8e791ca8ca30344b38458d89e2139447144df810608dcb45430f8c5241ea068c30f118a137c06885fb01910c3e32d858d0eea1cf433487a50cd2231426f80d10b6e1e0418787750eae19443969287274a31ea396ccaf18fa19c49cd858a8ca3231426f80d10b6e1944576830f0eea2de49438b190c0e0322334c8c509be03443288aed061e1ddc3ba87570e7a1cec39b866901921dc4396860716311cb637e80c909ca16dc2c787810d922e9449088e90f46)) (q (ReplayFast.packedGroup 6 0x532429046998c6a2b3436487650d322aaa446c6bb0c6a1aac6368c790d921d84940892311d619042358521183e1a64620487d89aa1ca22f6c751079e044c465872d08610f3e8da81130ea21cecad48436867718dc31d833b236a04340c183cf05360a041a385ed08664c2433dc1fb045917b619d83cf0c6e18ec14d8281068e46d41da8113043e1af43a8873b072e428c63c91db0e3e385a1e7c33b236a060c3a1875111ea0efa1abc7430ea20f3c1e1433b86761d0c3a8835707820f3e0c18231283608dc9bd808301020f3a1abc3b504624f94a0f433b8e861d441df83c3040608c213bc08301021ca2110c28f052636fa089c7fb008e1d0c31a863b0e7609dc3df94250d1e20b438f811306ae46cc3a1874f0d7a1d44355873b07322f2c17f818102820624994941f226202ec04a8c7915062ffc58185f9083256fa089c7430e7609dc3df871f0c6a18ec416868f0d1a088402391b30d761d3c35e87510d5618dc60e833b0782223ca0f8281064a044c5e582ff017a51142fc85ed18ca2a0c5818c5b284e56e2089c2f50462044a19dc7430e7609dc3df91b30e3e18d431d882d0d1a509419d835787260d5a1e7d1b319860ed44694357843e1d4431a873b18da42fc63c433b808e1d4439d8399023a21f213bc2212366087c35986bb0c6a1aac31d85b30f6e1c948da9345030e45b4a0585cb0a422232110c2d904ee088216cc7430e761c743df4221843e08843ce91b305b238240bd87231bf227b44f4829301f241ea16cc2470c6a18eca128721105a31b463c9587114a248498f84d10ea21cec1cc818d233d0b5614980f9068508863ce8047236618d431d8dbb1b525094390868f105a0db46d282cb05260cec16c830511f6223a10fc7430e7619bc63c82d506ae1e743df90b70cf61c8c614821f044109de02384d123661d0c3a8810f0322022c14c8c8c844313443a187510c6a18dc31d8c730cea09dc13190f50102088213bc047236618dc31d82cb04ee0db412e82d9111e507c1408305271a0cee6d48da5079e440c19d42d989a2061c8d8808b1b52369407492b1079d09de26887430ea218d431d8265073e5044110c085077e0f0c6de944f281d087e3a1866f0e761efc26887230ea218d431b863b043e0994133839f05060b2c1e18dbd18e627b44f48673044205ec65982d8843f091c3a1866f0e761efc26887230ec21b243ce875104ee0e642069211124623ac4358647008212ec10f42d99bde19646ea42219bae19646ff421f8ea21cec1cc840d048e1d0c31a863718e6319433a821f21ea2d8c47c83bf01520b6415982b117fe110c5c3421f93da0b2c5418221043e474c6598de891f3319402391b30e861d4431a863b04c643d404283bf078623e4836965b0ba141b63a1874f0ea21cec920820d16061a5c7b7c60118b523e63a18751078646cc31d86391ede049401c4277808e13448d987430ea218d431d818d0726467c13190f516c60efc1e1811d226209dca4f84390e861aec3a786bd2652029c5ff820d11f2076c58142778e861d3c3a8873b27d20254994827708ae059c34b906ca33f011c35e86ab05fe0974085808a87031af435582fb178a0e045b14c2998521d0c33782d50e760d5c3df952d0cf530a63a1873b0cde0b541ab867b0e4642dc3df879d0c6e502c5ef940723360a5c0bd919f01f231cc4f68c28a33f36fc31f8dec8dd71444242467ba16e0d5c3a1873b0cde0b543df879d23661acc3558725236a061c3758dbd22da502c33d516d8c6a18ec02382a1233e098a33dc6b30d5619bc39291b30d761d4431b863b0cf60a6c140834706963ae404595470e5a269c9968a371322280c12589f50a9a372a33dd4070cde116c8da87430ea20efc47a867a9b7b18dc31c859f094d23d6086944e8dd71d0c33782d50e760d5c3df86b30d561c948da8187216e1e7463c86370c7601f40418089095a172c26684c70dd60c54a2788f50cf6501a47ac6370c760c548da91b30e861d4431a873b16e633f49a28399023a5634a2088e3248119ee14b8bdf233605ec47a804f1b7a372c6e480fb0cb219ea6dec63f0472389471180fb269d23d66de863f1bb91bae35986ab0cde1c943a186bb0ea218dc31d83bf04d60a0475c95470c6e4a6c49188f518e6313c3758c30a15b38443d08dfa919746cc3a18751068e0d3417788fb1eca0efa43ed1310d5618e49c480b921590b5631b90b705aa0cda1c0c41d23ed0b5685b866f0d561acc16a872518f21af447983db0f762f141c09211214a103417d8b62870327bc4f58c6507b62f1447986c907921af4355892311660e045b1941105fa487c05485630ace30c42808c1e8703248443d892311d61d84364841d0496373432383810b06310216ac2d506af18d46368637066f31cc3388c7685ab27bc4f5863518da0a9c63c879d11e60f6c1ef87bb0e4645b416a834711f61b2404183db178a2e1c19b8bff2c160d5c9c14337866e31921bdc21d15050d5e31b8c731236431449086c90ea20d54b5f8909160610e48aa8c4f2bee310219bc7bb26f6433ca2e42d5866e0f2485b86c90ec22f145b1841d0496429443e82d517fe36849bd918a85ab248443d892310d623ac1258dcd1b96191c16a837b070218ac1ab88caa2db1c8c1538635243e23fc1a5834f021223ec636863718e61eec1ef83db11e6) (q (ReplayFast.packedGroup 6 0x377442f88490e861acc31a863b23b60ea43f88113171638b414582710cb2388c139826f0472371c47982a304c604d43fd42739c321d0c35987f10226061435e8751060a0c341838441087a34dc6f682a702061c8c139840b040e49e2139ce2515c626ac100820715d236bca2a945d02ea03ec11242719c3218dc1398271060e10f411c8ded17f2371c5b9929706ad2e2e70c87430d66377435d874f0d7a18d431b87b90e3a524438f8e25099213546f6832d1c4614fc2d38e27060e16442958b8aa3b720d46b8816d022e054c8ebc58f0c6e18e42c985971c4e5a7471151cb83a607d469b8103063251cc6c781d5219e36ba8b6c04f0516202a646c04f009a37741d68d70959709ac565810d07921d0c3a88c8c95970f2456548f591ea05ec0bf8daf2786389a47ac3c904d623d44474bdf809e2f7a47ad1db22da0114144804f00aa0474898808d239623d46d791d717bf371c5ef823924dd475e31a863b268a346401d91d71bf523d613587510e860f241df916d030223d28e5c26b0ea21d0c1e483bf22da060407491cb289e36ba8edc71f0e46116a8b6c3c9233a45b28e5c0ed01e634dc68c820d0632025407480dea34f19c4716519f895a2b3425a8dbd9b7a388a8cec7510e7633f41cc8b72a2db354c0bb82891b8e08e41bb826f102a21fc1e6512b82ee0f32890c4ad0796116a85ec2f528bd42de04a93d4a0f70f24135814d111d41b604a80be9ecb51b45608d5306da071c0ba81389bf733f41ab8e0b0596072c0584dd5811e18dc31c9485295e389429485312a22388a6b1d2491c453516144826e99ef03b407c8d3099c32754979898895572aac02b86b30d7a11248ce8aab8ea22aaa199c10106653316022863b0c72027408f8038998708340974caf9bf636a40e48cf727d2353a5e5cbcb1b6131be63784c1097e38e2637d24f1c8930a631a863918dd303e0c791069797368c32c8dba95a31b243b0950d25352b3625d84c11c4d2b0e31f8dcd0b063522555c8cb2b2d2a3e3f2843693db508c6a349158716506247cc63f1b99239e8cd8dba9197068c0d39130911b2ffc9d38c788f4744ac6f9421f840a433a089c1130ff2087a352c4d50795190e60d91b4899f2234217c1c7037a35121e5c2a90e510d5e31a863b19c10cde9ab8237030608c4042941e843f18d431b8c6d18ee0cdc217821f04ee044c09a86350c7631dc31b8c6d066e10bc10f882d18e61dfc3ad8b6313d227b43528c650f46133c5a48bc504964bcc4738dcb1b7e373447583cb01fa18ac25e89152cf63684182911f06ad133e35287a3022610bc63281350c6a18ec63b863718da0cdc10f882d0eb62d8c3668c7313de1d4439d8a8311961a4404384cf046e23e43f28397073a0f24939891511d6190c4878679181e0b3416993e91a21243e6d282cd1b5523e635d86ab0a3a509c06283ce91973194042823728b91e8e217863518ee18dc6368337285e087a352c63518ee18dc6368337085e1c7410fc63718e61dfc31a8c6d0eb6044c09a8b630d9a37e410f85b30f4624544758643059a1a9210fc21f1c89200e10e8b02885f18dc31a8c6d066e1c7c217810d022236ec401946b18c910be38f86370c6a31b419b842f1007044c54193c31b762b0c352ce470fca385a217c71f0c6e18d463683370e463194a358dbb046e4d5c0c191b4843f33046204113822610bc3dc821e885f31e431a8c6d0ec21b2431b8c7302260f2463b86a524e5087e63c842f0226087c31a8c6d16c6200c5609120900718dc639863518da10bc465811307921d4431d873b07b60f5c63b8263073a49cc2069276885f087c46586350e7631b44f5880326f610bc21290bd048e583a217c1131506087c4658d610d661aac5608bc5195e4cfc6dd8e471c2e071c0dd8d251b3e10bca9987249007232c08983c9043e1d4431a86370e7631b463988f907b631dc9398915121e23ac40195872422091c206839c91f32ffc10f960b0862385a465c8f90226232c10f838b1582374c31a8c6d178a092c5b1948b1b3e01149bd8b03195e22c46dd81d51af923e608991a71197087c35e87511c2e232c47c9447081231e4b058bfe91f3087c0898ac11ba6385c35e86ab11f1232e10f8e1702261af4355838d18f2374c46588f99a4a0c041698b62919727bc35e875127d210249d38bfe885f04241779657085e4c24af048a59a2a382c27c8e0e88e747ec4c843cf9a1636941678da08703098c1c482fe867707ec1e3411382261d444f489ed13d618d4636833b079e0e048d9821f0e861acc31c88f90782223c4528b0326f6507c2198f6505060a7c1658e092a8236ec6fc8e4702f6331428a8cb31c5a11cc60f48a591f2223c3a8874307822a0c089873b11960e6c4f5833b079e0e048d9821f03a622942198bff08ae3d940cc832527d2358c69481dd1afd23e608987510e7656a446548d3853e0a02465c9eb02260cec1e78381043e2f14218937b1606229445893ed1506087463248a58e861d4431b863b0782223c1fb844305020a7c6dd8d7d03aa367a2f6c8a5124242921c0c7510c6a1cec1cb8c6d070231e21e7c113236a0f3c2f646999b4236a41b98daa8bdb1cec3a883971162237c5e243cfa36a044c10f840d079e0bbc2f6842511621a645e2488da412351a34cc6bb0c6a1aac31c941d0e4222345688699151e) (ReplayFast.packedGroup 6 0x9c60668dfd01d203f407880f701f637b469b8d191b5e2b2c04a82011bba0c5c06f40698052389442b806901fa03c41398ded1a6e3774111c29b03e70c5c47d4069807a00a471280cf019a37f40bb9173009e377400480cd1bfa18d4034839f1b8e0ddc49d40cf895a12f42588dbd1c4d01a61b69370805301a46c78119019a37f4014836d019d00a606680691b1e04646fe8029019f033c9b841e3812203d4058402980d2363c0668dfd019e05dc098803d0e861d3c3a887490c6a18dc31d86390e760ddc1ba8dc71c16011c8ce8265284a00a4133839f05ea37b40448e2d0596377468c80f5009e191440d880f2376467c711943b248d01a60348daf021e0cda034c0cd1bfa05dc098806901f203cc0768ded1a3234dc8ce80432cae014c5ee88df1ae2475c0f08bcc80d303346fe80cf0c6a18ec034836d06ee0dd46e38e0b008e00a4133839f05ea0b2c6ee8d1903c602c40469131024a41ec6b841e39036207c43b8270819f0a5c149833a80d303346fe8177019e088c0f38e1903a618dc31d81e3103621cc0f98069062a377447a83052a76079469b4069819a04c43a8873b0736371c6fe81771bda1bb403495ad1a3101a601e82cf016233cc4c2801100d2202a376c6bd0d561bb417e41f3819a04c431a863b233a37b40f98267073e0b2ca088ddd06720c1418492791a6d07ce06681311bfa05dc01e87510c6a18ec39d8399079a4dc444281150012003c08b917311de35c48cf8d191c5a02c4165882c83c703340f18dfc819f03346fe884b109a21d40678dc704e20db40f94271819a37f4098919d1bda0a4c0bb803d0c6a18dc31d8639284a099c1cf82651c5a0b2c6ee808923760ce47118309094a14dc69b41f3819a37f409880cf1b8e46746f682931096078e441912a819f212c441817729b1033671481f31bda22546d780f9106a05d406780cd04e220ac8de86bd0d5654cc68c81e3016233cc007836d1eca371c17e8379151e382a44ac0cd10bf043c9ab4835819e03340e38d190ddb54cc714433f863251ca101c1350bf1033e13891bd1b1e033c68c81c1040607cc6f6420381ea078c32241f38e460332067cd8f023232340668271105607cc6d7945502ea04e41b68ac11b8e080c067828d05220cee6f687211c59080e06686370c7212b403282030dda38b48cf84b51ae2217c7118839094a209c294853728ee34da101c10b0086389c566830d096638b40c28e23055643620f9c0cd02164d5a067c0cd0216363c08c8271105636bca2a817502720db45608dc706f2382c0678ded054e0bbc1a893090859033e6d781751b1e00f407c880f104a033c69b953106120c2c6ee83a71c31033e01e8daf02ea03e4407884b1b1e515402180cd02621d3c3a8863b0c72014c04a8039025e06140ed82250c4e389c2688834819b09c44298131007a1d3c3a8863b0c7207cc0678ddd009e09cc0668ded050e080c6d781750676386419f8305061234dc0298901112a010c07f80950072330c06f48959202080c0678ddd019a37b4143804f03e600f468c81e3112924060668ded019e377401e804f04e2214c1398287040636bc0ba8e2503e60cec70c833f061234dc182820b28e649ac041807f0a52240471388358f76176219fc1f324c90cee143804f060e4992101d357019a37b40678ddd0406386418386b30d7a0cb4138885304e646f43a18751020e040468c8d3703c6023c05881c11b1e0cec69b8e250d661aec2a281f90a5e2b5a101c131040601dc0378107020244541184203831e033c6ee80cd1bda0a1c138885304e6013c0f9803d2c0608b46c78203040a35c469b816d258652020f1c6350c760b2c1678b6d1b8d03360668c0f1b5d033619f8d37106a3464047827110a6033c6ee8273009e07cc71291bd007a05d46fd81c71b8e53d4142880f1096209406681e315d23862066c0cd0a9a0892574d1cb075235c241ac33f1a6e0a9c1388853019e3774139804f03e600f431a863b268a04246e38285106a0bbcb2b83511b1e0c1404993571b5e05d40eb880f104a032a41ac63b0c6a4d146e3833f019e3774138885310561acc35e8e0b06f2094c16593d5012e363c08c81c3027205d40b68daf1ae231ec1d48334867f09c442980cf1bba09cc4158053106a371c19f8daf02ea2ba40218095226204548368e0b06f2072409c4ae9819e3774138885304e620d40f9833f1b5e05d435d86ab0a422ba409a85f91c512ba66e3828502060a9c1a8830517bd20d602982a704e246f431a863b008e2b04131934507120db41658d191c160734679864502da363c5ee8d70867f033c0c78581231509ce71286350c7603f407880f71bda34dc68c906d268a42dc7058dc70596094a067c1f31c4a0a7447d80cf01fa03c46f683171a6d07ce2568272819f033c1d68d71022e05b4646803d23ae4962067c29d11f60c141d38e19075a35c431a863b15d220ec41c8877104e0cfc6f683171a6e07ccb2e80cf1a3214a429693451c46371c86a82911c590cfe14e88fb060a18d431d828d1b8e098c165833e84e320d41388ae9875a0e9c6b88e1903ee18ba42fcd710c6e18e42568273061a1bb471684b51c46129425385370b1e34dc0fa89028ddb0aac3de86ec861b12b43a187510e9218dc39d8e2709664d0c6b142738c6a18dc71284bd08b6389c3de949084e3)))) (q (q (ReplayFast.packedGroup 6 0x1a5c00a81070a320312375c6350c72132c375452f818e005435986bb0c6e23bc2978ad7012e53842a29109112a1d0c56b8acb0e9e18dc00a86b30d76031c04b94e10a8a44242d88acd00922d9c31b80152212502c50a4b678d661aec06385450e8627ec6ae8e3b1af207d44818b0f107207fc46588270fe23874600954b087a044a56bc01515ae2c4e63a942095d3325c8e64ad7818e005435986bb0c6e30a42a29109112a0054a05863722121d3c3a185a70c82308c50aca150b22164c6b94a159c62165c6bb4641830652ca297c8ef0096031c00a87430d661aec3a786350c6e351c01e8a150a8a36cc88480f10a5e36c48078db7281636d4a2e85a702f2164464d8c9d159a342c0e68dab0fca327c36487612536248c47586410cea4792566c6350c72025c28c92b529892b2e02a8125067528566148db6920318d431b8cad195619d48d048f58fca17d2477c01511bb047c466d421010e051244ac52f0a6238ba43ac639002a18d4244483f8e861d3c02a80590b5920d602992d090530a241e8481f85fa10da3bac5150bf11bb626885d684e71344564424d823a44c2055c6350c6e51fa034c5152aa500a6a3d90d0802b38a400a8d53005202ac034949f04e501a601487430e9e1d4439d8697049a01a2186c10b0a2a031606281350bed09363a8873b0e861d3c34b8d8f015600a400a8d5301220c34268818d0ba217642c786ed1b5e076c12687bb1bfa05ec00a8d53183617d46b887f3107e17fc08946ed831a54d2186c0ab005200546a982739c4e189c6d781e3831254d2055c02903c6389c18680151aa61d0c3a787510e7602ac2ed86972a6634643118d3704e619160428cec8c47014c662430d8b1e16441248e2284e718dc31c82732a26326425585311c4509ce06380151aa6011435986bb0a5215242628249268646c46d781e51baa237431142498c6e18e43c340ab83c6389c01480151aa61d0c3a786350c76306c2fa82731ae20c342d581351a3201348eb8173019a28545578cd316ce233c0559173050609241318dc683c700a400a8d530e861d3c3a8873b031a527c34b81e32a6a36ba0f1c0151aa609cc68c818d09a217442c7949f1b1e093407991d903c509ce28a85f2849b06f4034c5f30a2a3462014c0291c4a00546a987430e9e1d4439d86290c4a36bc713949f049900a600a8d530e861acc35d874f0c6e18e40148daf031201a40e99163045e040469b854503de07d42528d8f1ae2047ca4f85a7277101a600a8d53005236bc3a1874f04e6363c08f949f1c4e01a432285ab1889191671280151aa6011435986bb00aa2f740fd8d370a8a14bc5894273802a354c3a1874f0ea21cec0cb824d8d2e0932138c2012971093635d86ab26da17d42f9802d026a148438d90d0805300546a9802902de078e60d8d70805338940148d8f03b603ec00a8d530452211c4258833119a078c71391f5002a354c08a811d1ae2475c5e341e39c4a00546a984bd019a475c034811d1ae103362e18cc10b8d01a600a8d53008a1acc35d86370c72163c8eb85911ae2388c02a958d0956455c898402981f600546a9811f293e389c0be80690452212c44180cd06da00a44aa8dfc819b00540a48d5280d300546a9804503c207946b88d3700aa2f72014c17d079a0a5c1498e2d0e3e37b200ac0cd1bfa05dc014801500d237b41268d1903c609c46d7945501f238a4a998e250c5209cc70c81e70663311c1144273805200541388daf0392382c0348ded01f203346fe9455049a34640bb827311de04540928d7103c2475ca66427380d237b41388daf01f203346fe8029002a51540bb81d3041208a46b88847022e475c419948e84e3093468c8107066d093601480150382071c6c78daf049a09460ff8230849b0334014801500d207046c781c71b5e324c3a18751049a513495b424d91f60cc41184069805200540348d19038e36bc067c10d066d01a60668dfd008604240348acb1bba015c14d91b5030630ec0454069805200546d794550392595c7054029819a37f40988293051e37b48ce8dc6802b00a471280cd1bfa05dc00a8d71022e033c68c81e3027201a407e91b51bd9078e0668dfd0c6a18ec1b6837706ea371c70582f504cd033e00a8d71022e00a471280cd1bfa05dc31a80f700d204e41b68377196a371a034c117009a38940668dfd02ee00f431b8639105220bc4199173095a12c471194d5094d00560148e25019a37f40bb8131007a1d4431b873b00aa033c0348885105e09c40f18d370096202c42982731b8e0e6c1bb93f70272363c08a8015049a094419d8d19059e37b453283d10e3e469a19dc63b0c72010c3ba427380523894138803d019e03346fe817703c634dc025880b237a01a4417805502621acc31a86ab0c7618e4023919d04e60db409c8115001e046401c8d8f012e346405882cb105a1c92139c0cd026246746f6804b1bfa05dc01e86350c760e7c1338ddd05964d7a0f1c0291c4a09c4034882f019e01540668dfd02ee00f431a863b04e637b419d8dc7008e2f746c7811902720db41ba839f284a099c7058ddd1c5a0b2c17a916d1a3246f40f1433b80d220bc1398ded0052389413880cf00aa03346fe8177007a0ddc9fb81391b1e002400a8bdd1016010c4298d19059e0932139c0cd1bfa04c48ce8dc727ee363c1038eb92a75) (q (ReplayFast.packedGroup 6 0x13d47188ced2376365c40d81bd01212ac63d08c609517355c6768d9292af23bc06280f300761d0c39d87bf16da005405f8c2918de071c5b38a8b0f42255c8ea4a8b9c620a5c06281c701e600ec00a80512376206c01d880b105618d431d86392842122404484f50166434c00782cb0272098c8ad48ef818a005405f8c2928b523365b38014817f0054a1c80be91730b6439446eb85562cf2048c0b329ea024469e86231b2d16b6a3684231b9216541d68d668a5b3434a368d12817f005431a86390d5602fc35d8c2e83e70a5c1488e0128da372a05fc0c5002a1bac05f80fb1c7502fe0f98e47119a18d400a874f017e4f7406281950dd607cc63794270e8639046ae8e33007a01442968d9b159616b44778ab08a5b18d400a80bf27ba38cc0288d5d007a39043758e3b119a2a2c27a80c5032a07cc6379427189214b469f88b92376550c1458e05075a3792296c1d70a592ac631a863715662f7c5584c499af223bc8ec48cd802a02fc0f986eb018a2334623cd9b037635725efc6750ce253ea466c6b30d5635740e48e132cae1c9205fcc4719da311c0a580bf018a0e2c46689df9b3606fc70948cd8d5602fca3680150dd607cc63780c5284e1acc3928c49119a306c5ef48cd8d661aac00a86eb0e4a0424153946d018a277c63a8423119a014ca2f90f7068e130c54848cd9a5a23346974c7584460eb49a58d269893367c6cb8d8302fa00fc14888cd1b0a088c694804b23a9233601f804f23a9093602a824c817f31240f980150dd61acc3a886350d5618ec39d8725268a0e5c05f802d119931260a58c47916e00522e1c4bd0aaa468c2e14c0181f203cc6884bdf82fa05bc6bb4bcd80a2013c6ef4b7391de38ca5b6c17d162705ec70149df8096031400a863703ae277c1128305108e213441093370a52442456b9173007e372ca418dc895af0a0c47d842293bf075cb139530909f03ec4ef452d8a5a213a54ec0c917912a4635986bb0a7e519244fcd9f1c7e35f4b008e4519d638da411c101046d031600a8823018907ce8728014823b046c8f940c5818a005431a86391a565324a1c8949152236cc02980490c7618e40f980f71a16025401c811d236a2a4402986390c7601246d981f301ee342c04a8039023a3594a058db50446040c3a1874f0c6e0a9c87b84c31b622f2c2d68595189107ce0f982231522368c0278dbb1b6612fc6d08291007e227c40688651b4636ec148863527ba2f2c944489fa81636d40b9889e952336ec6d984bf1a8e2a4468580f712922a740bb81791b5247046da4a9d83e636841118da30472013c6dd8291007e012431a8639101646f454e8d7f1536532a54ec2231b46040c029863b0c7202745ee80391aca04549ba4a9b89ea122254cc2230e861d441e34a91a95214646db41f39b7607cc6d48297287236cc25f86350c7618e4a058db502fe25248ce934519fa0d5c3118d0b1b560b2c24493dd1afe03dc27a8db1038a014486949498d661aac39241f39b7650e46d986350c760a8c560946d04c60db41c48d47281636d40bc8db703e61464a5441f3807a36ac16584bf0d7a1aac68582ff01ee0734679916d03e6368a480c2ab21ed23fe31d863900a6025401c886f8e9e1d4410081fd025d031600a8637018a14a4884942109962252411cc3b2841150e047886e8a5f14a43048ca2890b14a430491cc818f14c468d40c5818a005429780c70c6a4f746d840c7802a50e431a8639002a532435986ab018e06248838724818f031c08388b7046d031e5b38d551c6e18d431c84851a3600f441184bf0d761acc063854301e2012c31a863709ea53d4a058a9b1532206c718867502f2203a411c63527ba38ba297c0c5018e005402487430d661aec31a86ab0c6e1cec246852f10464394a1c85431c7e502c54d8a99129219c454e87bf0e4a30ec47f4823a87236ca297c48d018a031c35986bb0a96150c29780152816123431a86391202532441149019b6a12343a1874f1aca16b42ca8a92904718dc54d863515321d0c39d8dbb179619c454e83ad0f7d14be35d848d0d66031c2a58543018a00542978823281612343a1874f1c82169c2c88a92904718d431c8519090b30ec242452f802a031435d848d0d66031c2a585431046502c3a1874f0b4e19042974823802a123435d86b3018e152c2a187430e9e18d431c848928162a4427a85a71526208c2da8a969047365c68f81ef104523be72085951af114be50a8a92818b005429780c511de329c6db48ef9afe012c06387430d661aec31a86390e76342c01d84cf01d60714a058db71b5636d46148b67122a40446d985431b621224a648da90f7e14b427a8dbb02fe1e8448040c58a5e031c00a86b30d760314589940b18522d9c2a18b7311de306c50a8895184523be00a80c716262d9c56b8b730d7630a4359854311de2db25c5c071046d23be00a8c2928162e2c0e08d1f11de34725c5c0151852502c6ab8d5b11df14b44774b7396ce502c3a1874f0b4d2db668d81c11aa92d9e31a93dc95af00545898c291b26031c6c8852d1b221aec00a8c290d66150ca058d970e861d3c2d388ef8b22308a062c0c7002a1acc35d86370dd603142a29108818b14bc06248b7810e5082062c0150dd6041c06292290c6a18e424484f51c82366c0f78e331c76551445b9482818b1d4439d87430e9e) (ReplayFast.packedGroup 6 0x1d3c35e87510c6a18dc684801b008a06040f98d1508122fe41f38d17041a51042d387b503b60a8459c82258c7e34320f9c13901e602dc0768d030446343c4a987211a4a0e0468d8659000218d431b8cfd1a1a18fc633401b81e604e468480b701da340c1118d0f12a61c8469283811a36196402980e9000218d431b822519fa343431f801b147607cc8988d1703b2058459c401b827203cc05b80ed1a06088c6878d0d047200044a987211a4a341408c81bb0702346c32c845900ba0194020808d044e345c0ec801b0ffe22bc4218493092a183c0d0422780021c846928d0d0c7e34143a886350e7608341d48d130736076c1bb8ae0844b342468281bb0446343c3908d250d7a1d4439d8d15081208941138d17041a0ea48ce839711be076c52342278c6e0f9c0ec8bf91492196406c822b1a3508961118d0f0e423494029863703e6345c1f381d9127a2fe452491310cb2058c1248d1a827302dc07d806101d2000423586350c6e18ec39d8043268a0894427906d1b96014c04a82231c1e44c46f08115049e18fc71f842304a6364c154824d03e604e46ab8e1b10620de40ec8887044e0b6c700936528b5094e31d8635268a372c9f48d5704a60b2ca9e42a981f6089405b80010c7618d49a28dcb049e18fc71f884f0446014c0218095226203a43a1874f0ea204bc1e382a900861d0c3a786370c720c6454894c721b206342d5442381f6089431d80b70c6a4d146e5884f0446378411c805300860254898811520da018403180e910a2215c417813926d635d209cce0f008604e2127c0fb0c7602dc31a9345044a372c42782231bc208e40298043012a44c408a906d1c1e0184127885110ae20bc2118d7502732b2c1268a5d1aae0de409c442380c2018c074936a849f08e4031824f05964f5205fc06100ca02fa1c0c537045718dc31c9510844b1c8c05b41f3841a0c6406f40bf817e054209dc45909210316431814e817f20e44568490816f03e407d8cf7180237c404a847d1be902461418295052e0a441c08de880cf04640eb813a802b12d48b94001802a502c00a86350c72532431a86370c76000414180671c8a02dc14a828b1be6378c9a282250501019e00a80bf0c6a18e4a3c800104560a2c0f98091002a02fc61480c5084637843158066884707cc000822b0522024414182950702018c1d6842287031af431a86ab0c7636fc1c08ac0884718dc31d8281060a0e9c0628223044a35246868dc51ace34b40ef965d217218ba112c6350c76098c67e955480cf14b40338063050618d431d8d4b28c2343c2118d69038e2b04131836d059633cc40c88491b0a08940ee81df1a5e12246ed452d80ce018c14186350c760eb46a58d0f08462b04131836d0596071c296422b83e6000403380630506024400a80bf1852031431a863b28d635841158ac104c60db41c482cb1c2e07243218d250a5b33cca55448982060cfa115c063018a00542118ad71ba60e9c182828d075a38846fc8d7d03be088c3178d43107238344138d9f2cba2b3469241f38002024400a80bf1852031431a863928f251b40c593dd084633b41d680b703e651ac69288dd113d07cea368423075a018c14881f31a1a16b46b38d830c5606f48ec40b79c8a0a446e640018122005405f8c2918de031431a8639000238e405b94790316347c6768d9729ca306c6bb40b78002233471880b7018a005405f8c291c7203ec72286350c7206546ad803d2376212c24485190456347a05bc0150c6a4f7404883c90c8614b40008d1f018a005405f8c291c7203ec6378ab110ea13d4a1080b71b2e53945598d771036203c60d8194816f005405f8c2918de00043218d1f01220f242968ab110ea13d40628e3901f618d431d8087011233b40ca94591016071c8de882b016602dc00782cb0272098c1b68dcd05a62a3c33c400191de0002036c80b237a2aca000c0150c6a18e454d8015017e30a40628957017e00546148c6f012223340008ab1018a05f41e48b6716da14b459e880b00da46f445e8ab30ab635544aa8d908ab730a45ef818b0ab62a2a5efc52b1aad2cf655880c502fa0f24296806d117a2cf25b6cca700292d9e05f8015185231bc04888cd156203140be86350c7200f4036880f117a212c1159479167b00546148d1d293a346a115c0c5038e08aa000cab1018a05f41e480151852012431a86392842122403a80870a32254c296880b00da46f445e85551c5e34745598a8b1b26071c05994f5000234ec2ca8bdd1ae92ace0de94ba8a5b00f401f803b0a5a3412558cbcd075a4faa09fc1bb027d255e074884f12a60254a624643802a329c05f4091802a02fc31a86390c8602444ab94791a4904fe08c813e92af005405f864301221d0c39d87bf018a30a431a86390912146468f8d1d1a261e843158c608c871d0c35e87510c6a1aac31b863b0506190c14a829705220a2c6f48dc11bae098c67e919d1836337a321ce0905260a3c6fc8dd30c864672048c8ef018a2db400a80bf185231bc04888dd018a03cc01d80150c6a4f744ab8e3691bb031400a81c7037a358446e8d9e8123031400a80911562071c0de8d4f11ba3622558c015017e30a404888ef018a03cc01d8b6d18de2d9c6ff895780a24752048c8ef018a03cc01d87430e761efc5b680150c6a18e44ab8ab11ab6508424493dd010e))) (q (ReplayFast.packedGroup 6 0x16acb4287532c3908ce02e808b00860124af7823304a60abcaf5824f00860124af582a8855f27d430289f284a757bc4f88a2900860124af589f90c12285a127ca030c0628da119c1cf00ba022c011801d003e08cc127825309d659645bc4253845e13d42278023008e0124af79573055e28a44fc8a27143e1bbc8fd86d50c9e24144c696670ca6288c129899c855f008c251957309ea57bc1548a031482123c1178a45004601248fd84730daa193c48296670baa290c4d3873f0b6e1074b4d843520e1094e337865d2149093eaf7824f05b628a2127d5ef067e093c5174233839e017404595ef0466094c15782db067f18143088a2a85b7284c2ff8a16855f57bc02e808b039e08cc12987c30046129cb3c82db13f2286c50f84db08ee1b2c8fd898d055e584c472858b2132288c8fc899c855f0abc1599635135d0b6eaf7805d0116073c11982530553186c30289fe84a7008c2538043009228a45208a3f08ee093c51796791406123c7628473015e256a127c5fb146d08ce2278023235e1c04119827f2ae614ec06e9169044b1c8419541cf80ba022caf7801d003e08940e78981049e094c4b9860512f1094e4b782a904a625fa154d0ab214e13ac2f8822f0d3625a44be895d127206c4854909b084e257a129d0ab0fa2010c02495eb0bf1093e4b5860912f1073e112805d0116007400f81cf137908d63cd80d106b61a4a0e7c043009257bc11a81cf0c3e18342c48a1723f242ac4cf8253049e57ac4f9425389d617c4117869b13e6253c51890a9131d073eaf7823509d61c1c0898a370c0e28a485390ab039e17c4b55822f0d3627d44ad89a7147e42a44c841cf832e57bc51b8113148a093c4fa90dd132206c44ad930d08424bdc10e892501a221143f181ce849f13d42fc4235846a188430689fe846b280c3058a36845f1dccacc422781a20d6cb54422580ba022caf789c713d618644b1405dabde01744f740b580ae01543a98745078d017e02b80530d861adc19a405d80ba017c4dc861b1385017e02c805700aa1e6c2d887530aea0f1c227805f0c3218844fe405f92da18544bb405d80b2015c0298707219213aca9b8335089e01744bb85ff12f5017630c860d1459004e07a82cf2a9e216c42a8899103611ec00980b4803318fc00c847a80b7041429b856a8017130c96b400980b600340058009000e01741bc81cd00be4e7a101c0e3006200bc04f80a10cce58b425241f383460dacacb41b7970e054e21f8b7482734c94068838e818f07540b788a2817f1f243e7843080cb0b8494a40638bf246642fa4061803601846b2806501d2000423586bb0d5602fc6ba80f11a4e52a4a2f851d046e062403140bf803601846b28065017e14541019320817f35e4030c0e9066e018205bcdf501de34fa031c0710ea2010c3a78135017617d4898812f034a08c2030c01b01d201840318db301e203f46958da5067e2a62031c06500c2006ca998db680c3019400d806100c6022469580ef0e463692031c06100360194016847d1b6d018600d8d7f023601943a787510c6a18ec6d980f101fa34ac6d280950112517c9a2812f059602dc00d8da10446368c11c806100c603a41b6934926d6214205bd41923690226021863b0c7220d2032c06501ea022405b93430492031c6f78d6b01ea37cc2ca800108b203ac698801b1b4a03a43a186b30e9e1d4439d81530c4606246c3822f0236074c1028139017d054e07a80eb1a62006c6d280e9000211ac6a687a3154207040568d87115207f42949252818f1c8c05bc06501ea03ac07b801b01d236cc69d8df1236a088c3a18751043e0f1a044c065011203dc00d8db301ea4f0c6f8408981d248a403280f501d6006c6958da50702006c3908223179636ec6d880531aca1344074800108d61d0c3a786350c6e16c42cb8cd9143e466c0db82a1233a06343da4065816e019468d801b1a161d0c3a786370c7202242d580c7098e12940a98d0301de4f0c688415380b2006c685863b0c7221bc06c80dd007201ec0a940898e861acc35d87510e9218dc31c873b049212ac924854522d202240a9c8fb0b01031e00d8d0b031203a411b40b780ca346c00d8d0b01d21d0c3a780b7046a16aa05bc7430ea21d2431b873b22c64922032cd0700021d0c3a7848d08b202dc68281170b2e16c406381f300ca340c0fa8531017d01962cb800108b2018403280e924a614a424888af107a054a0f9c0c70b2e000422c87430e9e1d4439d8d090d2e07b405f8b270bfa2c92063c59700021164246801b1a161d0c359874f0ea21cec0e980bf018e340c10281fd02731fc434b8485022502de68385970002116468380b71a3a03c468186231a12046c29581ed017d02de05b8d0301de1c8c68840b78036342c0c4800108b2123468380e90e861acc3a787510e76188c684811b016e02fc2d88697090a08bc08982050fe102de31181ed1a11006e032800101e603b405b813912a6340c39082231a4a343c1c08d1b08b2196400d8d0703e6342408d81d5044a12542a38bc6844b0e042cb8d1a83e700041c08d1b08b2188c68281e10b2e534c481401b81e604e405b89530e4234940768d030446343c1c08d1b0cb207cc0298bdd003507ce00086350c6e011c1128a3a803704e407980b701da340c1118d0f12a61c8469283811a36196402980010e86) (q (ReplayFast.packedGroup 6 0x4ab23f1c0d1253d0e5e0688396873b03441ce439981a20e623bcc0d10ef112a606884a88fa31b6493147c581a2331a3e1c28d120d0df63b1837c8f7b1be4a8e479f81a242fa3c8c0d111151dae3b295588d431f14350400582e600123b4c04124f91d6e06893908e630e4ca8c472f85264f62396c72d1606182c618472d8c1a1c063048af08987130c210841f168d1bbe85896208d9b10643cf466798c219760648c36877f0f1c1df81292b2119563b593228c870074b3f917a8bab014c02c85410ba918f63b687e68bab175451c8a050c16260a318c4f9201917564dc86090baa28022f6c17d02f61e9a2eac62112f516de02c80550b5b15d4a97458b803a0b14a8f4589838621721cdc0d1073516062c08cc118c216d45954581963e2c742dd8b228ab70404867453b803a21048aa4531a47a0394070856b013e1beca91452d8a5214bc65185fd166501b601d806c8a5707540a8406781da019a261d32f14bd128e01d80f71019124629b80e0891b1e6c2d34485877a4bb41e0447b807a00ec72a4139831a04e21f5c3db01a20d8c92d839b084a43d2158c01d2cfe1a4a113c031006a06e2112c0d1084a0e5a00fc1bd003d036e3c7933880fb05cc0a8407b8586036c053407985f20bfc11e826480ef3bcc7ec83091fc5012636a86892a99011e1e083150785008e00e805523b900863b1925f2b49007e01d80f329310076010801f004627ac15889dd008e1cbc3bf801d13b210e49b040478042089c2068225008e1d8436487d5124223a415883c913ba0894023876100f201dc03d807d0a5500760108227081a11ec4d5801d13260ad4112804723060faa023c021008e0124242936313a9121636a89d488f7008c9e089ea88e73bfc1848fe080871b0c29040219332008c4f5807b00f20ac41f1801d00ee0084023804900fa08943b2899313ba1214337804313aa1b542398655137a0a044ec87370e7e1dfc23d83bf135610e49788cc11111010e242866f00f601f431e8691091a26ac38f8713008626242f68ce08087010c023920c891b1e442464485a78226ac3ca848513aa1236364801d132655a437b84390fe112160238049092111ee3ca844723d9089611289e48563008c3fb89ea844b1fd4112422f8ed24b82112c02313d5011606893968047008c4f28225094601e40228043008e01ec117840d059a0b4411387f91cae26641f183751d3508be11789d509460ac44cc824b091a011c0218e9d008a3d1403c8077128208dc0e38fd28563128c11789d50d9a1b5c26182b10de201e403b8043009201ec03e8227084e1f944a089ab087a1cc44de84d908f647fa112c4a3044a1034296822f044e1fe424282cb003a01e4022804700f647c44ea83e3049640941ba8f42890b089420684848a5b089420680230a5a089c4d2452d80460894251836d12b10896011822513c913de1aa8baa844b14b426184a305621bc43e186d7045e0b2c00e8043008e01248f8899913aa1b341258225204e3a6481484d90fca13dc8ff452d8986128c15886f100f201dc03d807d0a5a08bc113842713aa26ac21e87eb121a47e41ad89dd0e5a1df43ad83c90a571e9c66089bc8947008c29589e50dae14c425189888a63130c2958531044e26644ee83550efa2eac20889408a63008c3fc89e48a57008c29589e48a5b008c4f2452b8a5626243fc8429081a26ac4cc84c306aa2eac3be89dc8a5710ac4c444c3803a264a1f2c43d07c9128e5f482bb1355124e37a8b2c87cb0ad44b8402387ca008a239c6d509850f961f2801d27590f96249836307ca089c3968425081a0f243b1801d13ba264c4c4877d0de21b4492e928b1242110447489632b6e27344e043e593ba26641f2927f214a262425182bb17d2103497743e58efa00744c980470092248448d88e921220f944b189cd138211cc88986d52c99124e00e852b1236424424989928a570124327929b13a9124e8fc89990092193c29584738086012423989d5138257ac30889b3138e11dc249800111c22622295c01d139a14ac3c183e512c514ae00e89cd12c618343108a35230a27fa261c0470092555a251c6d90db6262a249c477092511ee021804908ee02bc23d44958d921d8c23b9304892742948ef909889231b54329448d80f201dc022804700f601f44de8941026e5a22242c227133111ee3f28ec6803b01ec03c807700fa0072239c9b70c362702211c04d24b10f9e125960e87031b5432a4379849655aa19fcf3d1d2607047d542db83da3b6a157cfd106f23fc2154cf3f2c7a3eb2129ce5d1e6a06f4790423382f63d520e7c7930cc501767d585831e3d008e03c807700f601f44de401f86b61cb200ed5ef00ba022c00e8a11003e00740e7805d011608cc0118a090c22281a112c6311012219c91a402381ba113c011961f2cf2129c8d7827f044908ce0e7801f01ba113c0b38237042d007e00e805d0116094c860805d0116008c0e7844f055e059c00f824f223a129431b91af055208ca157c253003a017404589f70c36281a129c01d00ba022caf78a10846708d4a51401f8f360f041de875304fe12942d8401d8466017404581cf02ce113c00e80dd2836085a00ec01f003a017404581cf0466093c0b3844f0046176415484a5223a094a154d1af04fe1ef41de42539376059c22781b92836084a127c79b02ce) (ReplayFast.packedGroup 6 0x21fc440883310a609b40a74a13a59600e24afc36312bd242e12981cb1215284699d8a5e9413070c0e28e5484a74804129400f8612003a16dc1db03e9067e5348a4b033e29da0fac1f503de0b6a0facee903ea3dc2503cadf177a087452f4a05a19648a2501c5ff15591e960dc87a5007127fe06886370f3234024fec85d225927e606896b293ef047c98c49f585ca1ed611e8260823b046c25e811d19821ed2480c17902fa05fc7994595807a521a2a3c0590992240200bc595002e151ca4749f3824a56424f8c127277127ae0c885d093d300cc01682c893cb3c8c7d181c71cfd07760a6921d03aa077477749e382ee05ec78b49e1955e184455c49dd93ba17fc3028b6493bb2dac2fd8b6893b707040de8f3693b3040c04549d58eae06e234ac9d5149e1a5457549d593aa29ac0cd8c0893ab06640cf8ab8938b26f44e28b3719ae184c67449d380aa015c1de4219a79a086410981010115273602b829f0115122e00596b109151cbe0bd872e9397272c2ff860517a1272e5eb861117a5271e5f18bd90bf62f524e2c9c519962cc24e2c6192d8d263e3088615152523164628e8f1ff2073479b48c5918a07244c749c385a6270631f8b5a937f0b3c75e49bd937a1834303860119a126f64de8b330bf62cba4dec6050bfe2c924ddc041007e00ec74f49b98c16181c65049b7936a2c6c59b8603165d26d69fa860d0c121814587465ba39e196a4d9c4771e7114be29785ff0c1a2c4232dcae90cb633a24d8c323247a1b124d7c82d072d26ae068835d084e3b524d4c6f927b513de20884f6918b23147ac49a796ba43d44ce49a5a1ea4baa4cfc35f04c521262ba884887df0ad421e83ee8fb713bc3ed499d86b60f6c1cd436b86d6068c2024997823e06ca4c7cf370396397a4c3c1cd1d150aae15282ab073526063278c6c92e72de422786c310ce09ecab043358c0a17fc667427f84fe0cd249fc38904c124de3cd87992281232608682e9274120de08582e5104b5224a7547d9809a55442599256819b05cc259859501991ed60b985c7119201f2250c57509b5068631b84a08197046c0f481a0818b0a5c882401186b60e5a007c287106e2094065800f002203123b0c18d29790cd637f8abb093a0374227833505860afc420803902c2587202dc4c500b51a1e00594372cd6169a336d18d2be119a6525819d0d9913f630085fd09fa19a437e967715e21bf4b3b86370c0217ec2508af48cd313f42fe860118564ecc57e44fd8bfe13f4639425b84b6450a14cc2992c5113f627e85ff0cd1191e3e486f50dae1b1227ec5ff0bf613f2281c757108113fe2b2942c84f309e4343968e89fb044c62784a18f321bfc336914509424bd413e84db0e9622bc27692930a92027c38544dba5ea451414f827d09421e6437f866d12e6169c85a8165030e219c3da854888f7138c2344385807600fc020803d1e92395c28c8f4684bf1eac09c423f93b613fc26d87d9137e261c2ed825f1362260411f864713a508fe49f87cd0f1a24dc4e58041000200ec3b7864f00921a4c23f8519047e25e44b08231043a3a3423d83852c49097e4c786cf13a6012434486d504be1f340208001007613f43b085030a9626d426c86f9214e1c942a282a105ba0c4c5cf953a930f27144c389ca89b7272c26d89c5130f1fdc2ff89e889b71f644df89cb09b613fe3fc89e289b742ac4da803b00825b044d8898f09b61b3c2a689d309fe097e459892304bd1f664e587f70c0a27a212fc6cf0fb224fc20f84190842265c4d4825f130d266634492cc9327025c0d84981927e103420f8419084224dc4e289971352261c1ae95d322ca06b43c789808c8f1b2432392109323306c1cd498f807e01045684647a3be191a3b0c03b00825792323c03f00821d84323498d83d605c43b394b521c109360b981791e39007600e824c8f6b00743da498b803a2aaa465c01d1195262600e911491ff007447f4983803a30724c0c01d16111f6e00e87da92ff0074610497d803a566a4bdc01d167d25e600e906487ff00741ff4973803a27824b8c01d2cdd25be00e8c6a92d7007490b4969803a5742420c01d1081258e00e90c692bf0074b27495d803a4dea24fc01d093d256e00e90ae92b3007473e4957803a4f2a48ec01d1239254e00e913e929f0074ac54941803a46c249ec01d2a4d24e600e9520923f0074849490d803a541a483c01d2791241600e93c491f700749fc48ef803a5002472c01d2275237600e8b6e919b00745bb48bd803a427a45cc01d260122be00e9242915b00748bf48a3803a491244fc01d212d226600e92469117007489a4889803a487a43ac01d244121be00e908c90cf00748a74863803a44f242ec01d2271216e00e891e90af007486c4039803a00e2045c01d011521563e787cd0369214617f82bd057606c2427c3f7086121263e596b88933007424c4843803a13448c4476782e2053a2acc4bd0ab113ee3b384fa818f046c06340198522006241acac300011b2e365963a85db1b6c176458b8146162a033c1bb00cd20c63a5813890571f3c95141538882054a269c4d3117119ee0c1867a8a5f1fa4297421f8202087a413c63b161920663b192a48b1304642c44491820a124209dc4af027508961ae822480f713b403d400985a60022406c28529d91b4e2bb86d290130d9cb2d47ff81a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52fc2d84aab8f9210a45554cc78a821664635c6bb0d661512555cc6b03712a6654c8aaa998b1f3c96c4cb58f9e0fe44658754995b32d45d0c5fd0c12316a5c6cba10c1217fc5c64ba1974217f45c84a95995a331454f85ff152933162fe86091579330e5418a710c1229e265ad2e5186132b65638a970c2a2ae255bd31b04825232065c0930195290652090d0955b0cd46774321864243ba4c7c2f521ae0204131460f8c1e263c54a861b1559183e55b8abd0c1e2a7a655cbb1159e52a4a2f84e10d35280e31c86370d761accb5149e18376367223cc9e1158e11e455b49e193c211e45014b7799562ddc79f81bf1e552dde65581c916ed32ae7b0900103763efa653ce15037e3672650d53d1621327e0ba8f568c6318c474a44ed89da540a64ec03d2425326e1ca8268992f3b5c72881c11ddd246601782411231324e64981db03c23dda649cfad03da3e2a646c10524f131d608f81b8972b2e549b64c73886610c417a839a97ef2f9c1084bd597ee3e3251dc9b1213928d651a8a3a961f2c3c7938bd51f512c3e5878bd5037a398a587cb0f1e752d4e20a841916c12d4646f8a5e969f064c2e8489d96b62d3c5a88b5316aa22745ac4b4396862d845a59569168d0da61b4803898df489c2e84c6b826a423a633c4610afd312656a8ae316021dac56f4a418dce0b9c3624a3581f228d251cca41147130be077800e985703bc5ef4c298632452a610cfcb037a3b3a60ec1bd1d95175e03a80710bad30263a3812e967f0bbcae142a9967e0aa2203c407086530067b58ecb03823f1a5fcc147292a00b48688a1295c355bc90d81b310ce2b825eecbf917ba39640e58f4e97f33f9474481cd1e612fde0f281e11dcd2fa6ac0913697bf05c40074bdd838e072475544cf8fe6133c2194bd98e9e018a021c6b100852f5ea05851c96cb2d9480c451f8a3e00c427392a69673139c0534b3396662ce475f81bd1f7d2ce60df8b38956745642194a479566291a5eac1bb038e3a0a586cb0d1dad147635586bb0a39284e35586bb0a490e561ca8398933f4f4c1b58a12872b267c1ca4bd187ee10ca5e3c98d20ad2e7e02a9463035221025c3c35b07312dee15c885a96ef070c7d64b75927a0e625b7ca6914b6297c3b58a8096db57bc9fe4b6b86be0e6a5b4c051009a3e120eec2db03ba3dda5b3c5e10be92d967b581bb1f8d2abe178920495572aac55790250522413a4fcc9f90c952cfe9128f2b037a399a504c6b3109e1fc2485cf3b039a3a42129c90b04a6282473d8f1e967b2b8c20c8b00956739a476081c71ec51e260e481cb1cc5133e26787510d661a5c1fb8788899f1f2c3aa8ab307f256bc3c4437786ee281a217c4cf1a1610bc68281bb1a112ce60e58e869667400474a81c51f592cc673c81c71e3907ae7c5900903d63eb2597c411083e2ff2180c6ab0d7a0c02596ce91038a3ea2595d15908610bce17082f30d892c9635586bd05fd2c8ea8080c0963f1abc95d4b1d8d525b4a588cb1d16223cfa58ed5e3039607247334b11abb23a52523d0031e82073474b4a1b948e286a587c1c11d212c360e38e5096130d6c1cd4aeb847a099a568c44726250bde17b94f086e757bc2298ad0855f0abc7968f3306e63cd209fc175027d2a6e01e804100763982325c6e10c962a6a527ca4f15d5286e50d8f1702e23cca555caaf1555293e07c8a4e95d7293c07e80f51d212ba601e803f0076395a1e7c8e7079e2d6a4e1c00105f234446f58df9138636fa570c09d0a890dd61ba828f052e40e2568c79509092b3614982871fb128c6af7879514624ecc5674a3181fe02545188bb0951701345454ac383ca3b6255dc54109d2129a547c04d151d290607c8a40947328e45204a4782ea291a559c7cb0fda0fd43aa4a3981fa28e2557c295051a0a4c54c903095572a645494a9b8c761d5254cc28327be287a549c28f052e40b2548c03f0c7e12eca0b4a8f80a2013c7c74a8b809e012c76e4375a05e0a4483142af855e0dd41bb8fd291570a5c4554233920208ca50dc17702ea05b47be4a179436285a4ecc05313b129ae11c8d44949f293c07980fb1d59293e74480f71fd128ee51d8ef101d63a22524ca49149e03dc0788e48949f3a440758ef8949303cc07d80ed1c99291e0bd816f1e312916131839a9487014c07f808a94834d0499a8f06947f0a84153839a947703cc0768e4a93c705c44f14339a5aa0ce251cc0ef1df128de1678b5a93830b3c4e04a3581de03d47244a318cfa038a011c3d7004528b631d86ab0ea24b4c1cd401580a20052455c4c1115502c6a6f8168800f46f400380b0931b046c4c649cb8db2592a450c76f217520be3e487cd145a272c2fa8db888f318142fd8abc801b05d49b3813f105e0034450847893971f343e485f51461271e4e589c6946318a471e474d8e9a1d041e04a2d946228b43e687cb0d7e1ad4312865b146e064451a4a378f9a1f242fa8e42946b2dec2e84a318462059c3a0874b0b564f0c3e586b50d5a1f243fd87b70e4928be3a58741030606442d54a2d8f9a1f242fa8e3c945718045fb4a298d561aec29040b381ee20044078821103652c42a680b2944f3a4c0e28faa94470a348174a1f943e288c14a82872085288e50f903b0516413a50fc289052e0a4c81f4a1b85160a5c7ec4a179fc20a247fb4881851e536a136c28f257e) (ReplayFast.packedGroup 6 0x157c53c8c1b15da2c42483cc65188a187c57c412d866a04b443781ad03561f34586890713ce190a261c4c315022d8420d8bc2825b04b44eb8417882e2d4c5a5842117f9105e5348a53082e2a0258dd077200218ac83a4b0d961a189c3149084961b40743129018961715a42b3808a955b021ca61412d866a04b443788e103561cb2096c9d7025a0cd44bd82b913ba2234548c6090c0a308a096c335025a588c396412d825a279e275872c825b56042f3812d13ce028c511c2b90071279e39689dd8f9a45ba4e3c2570ca10cd619a91c8935b318c5ac842114f10cd64eb89e7135a0cd432d89bd0f9e11e420f8421138e2774ae982bb0db6068c678825712d5279e4d687cf0cb65a64aca49d9848e01224d6d1c9135a0cd619a8ce30bf62ab24d6d1c9135a2fc45f9861117fd26b64d689d7a0ee189c80049ad88322a0c20c8a770832184453a48d997ea236463146438e1a190a4cac6db22a126060008a910ed23722061d45f0186554c04d854492f336e40de8d228dfb2cc47c54373acee059c37e837292bb219c27f4935961a3bf2380c167089e0ef2298c1050a611b2e0c991788cdb0a4c51146438e2e1b12005c00b24f644220f5c4d509a21c920ecc1eb03b2077c0ea8fc083b33ddc0ec8f9e8c331be42a445d58baa3fb407a8e948bab03e40798eb08b370634b43434b800212ec2578e3685ab19c4b0742b18d7623ec84a40218ff20d2c4e885cb004217343ce82b105aa00842ea87f702260d2c5d342b18b96008435986bd0ea21aac39d85cd0bea0ac42fc434b80421aec3a8863b0c721e342cd834b0c3245ec3218025004e06c41fb91c286ef08c41bb46438042166c30c85cb0b9a1e7416ac6430f6e1eec16a46198b3616dc2fc80210b36172c35986bd0ea21aac39d85cd05631edc15884330862140c39285150ad20bf412e808a8b3718643fb859a8c3300843dd91b30bab00842fa87bb0f6e17342e5879d12ba0b567238e05052e1acc35584330862140c165836d0e4a37d4a968db702f64b5416a459b80422cec08942b18f1a16dc15886f2869718642db897880431fe41a580210b9a1e342e5859b0aea1f8c2db84d9086d166e3fb85f506961f3c3c681390cda00842e685cb0f621c8c9e1859b0baa136421b835d147e27646638ceb0a59166e2cd93aa8cdb04cc1a5c7f70695185e0ce866c86971fe41a545b38bfe2fca1a5c0210b9a172c2068b0b08660d1c2d9434986920d2c04545b385d2136402489e7135a265490a89d68a071364219436186be0d84164896a89b30d341a7808a8783140c1e040218fee1fe42d984d90042185c61b878d0aea1f8c21b88e10e5916ce3fc85b28c3315d449a45b38b6613640108c6515f21b2cb5686188d9700842d98af918ca1f4430cc621184d16ce2d984d90042183430c96ad0e0116ce26c840d18f21d8c3658c1f2d5a16ca365c0210c331f44396461799f213622d9cc310d9e15343ea892311661b2c4c093c689b3008426c85b3163631422d9c02109b213ee2ff861889b3310420687f918b616cc2b884fb19fe2cdc3b1861719521f4426c44fb8c0213ea4c0c46b130113ee2b885b316821d8c9778921118616142fe84fa974f314430cc61915f12cee2ff8b1b8c1a2bda585c5b31a0913ee2358b1b0c9e1f4459d84fb16150086099802096fb1d945e440d38df6034c97347d18f6e1b2636c969489b3323c36787d51242230c2c2846b08ee193c67a40218ff2341c2068431086626640108c3f17de30e436483e516fa113c5d34021886208d4010449592522e0a010c4310866266420685f518aa318c53c8c5117ea31743b1819d0d92484424a8ccf0042248c60c86f909b223ac2af87d098ab3154683c5b30ff234162068431086631e44cc8c6d242208d449088c3188231e43b18c65150617d462d8571092a17f42c28c1f186211ac4e54c55881a17fc62c8bf313924bbc48d9091174230948c2849918aa2e0421e9148974f059c9c245438616150a448c891174d161e2c387330eed340e3648b5a902700bc40945238526474a18dc31b08ad083ea2f820e89c7138c2914cf9846a10c2271c4e32c0d1aa635b86a90bea148a67bc79b0b621d4c471821086230c4418d86c499d733acaea4cf383de3bda5c7cb8d171d2b0e0b3821885b731840648c8083eb0b6c0fa81e1158530363f285f897c318a41144a9f85220a5c50f839f204914ae08d852a912333fc6068be1112233e254bc5f5274617e2526ca4d153e183454b4ca3824a4c62563c84107812ae62978ac70c322ae2297c6010c1a2af2296c52d194614bc58d43bf8ea60efa4c4c20513111566315855892e325c48534b959dc2576a119c17504650b6e0cb82da910305dc44049b98c1a26e227fc6f909fd14ae0b7852a95a30a149444321813e0c82293c16d0a4d2a4e0838b9492b31e54568493f85262a4a323c6370c8d0d6637c835890630a8c49f46d38e8a20c2274c4e90da51ce637c8738827b00f409e444388862562036c0f300d9247e3e7891e93c3357c4f08db899df57540f381e11f3d33ae0f081e51dc928ae0de8d208877079477741b7994614bc5154153836e054c21d8bfe86ef38146db8d5d06ee373a520d489148133a67828fe699c304049ab4215842a0ea41084cd987b6213a668d45f05ce14d2667cc65184e18546284ccba522)) (q (ReplayFast.packedGroup 6 0x2f140218c79189e4b2449088c30caa31024abc95718f12d5e7f68fb5037a3ac251bceb32aba3fc24e8d4491621269615483f72455030e37c945f2446030a4c5c61118b125ce01b84a692af107c5e24573805a56822b7c41516ad13760ce85730ade137212cc2592b11243637c8aed295228da46bc1ff03f64eea245c96310b5117e22f848a8fab4494987469d86aa1a723c2d0710b263e5a34ec1370d3911263f9866687df57ac8a083588087010c3fb866683e710f41f7404394f231948e4804303e606ac27285ef0e9e1f3c4e88cb7120a54920f9c043238e18f40d5929d282a311202fc98b03e61124b5d93d300be21723afc1ab11c21d3c5c9472b884e4e7205ac0b512191a8e222868583564f344ab40438c7a010a13fc27f12e515be1aa875f0f8e1a8a26ec57309b9125636c922311ae0d62021cbf50086318a16fc6f50f321a14aa084c529fd010e6328043089e125461b40438086199a069d211232e1f52021c72b00860b7c9c28b5d2c8201540ad868913061c7c069843313490b7e395920705be2ef462f8c45186e0d54319856e8e57199c39580430f0a4e145ae9641188608ec60d899c8f0b2e8c61b86330f091cae02186670d062e0cb2084190e5630dc3c2c92917321e14494856f06aa2dc25d7cbaf026e300a2b7c7c10ec615bc96295fe96fb1d8c5be478b80c617a2340c78b0ede1a02021c0430b9d2e7e218825293cb1214140911906b60f1a489c2c11225276e28386428fa3406460e8fc68f07311c6db42f394ba36aa16fc7850f06335212fc2a90fca094a021c7f7239229e48658beb04be281402182f30ff20b7a189c9e513b63a3c0dd8e5e85e717a48bd86d30fa10b7e2fc80630e9e1b4c38784e50f9a436c48282df08664a5412942df85be0bcc12940438ff2527c64d81ab21962fac3e6825f140a1eec387804312f60c445888ca1179e0bca188c43108660d7c12b839a8087097c38c870f0e461ec43d58c9b26ba432c3e68a050bc617e418886c506a20b8416e804300924f7429f8cb6862306a40d587cd0bc2178cb2883110626085c0c38c6f173d097e12f91c88fa345ec663425f94f21f345f587b11992097c65490cb140a331c3fc87d10bf133263a78743191d331e1548bcf0bd532a68e48a790ff228145f590cb293e32a43e8c7d1196f3114a0a8c64995306ac2fc8be712f62c4421984310db60ae4b2943efad2242841f74c9b82264fcc47d43c1ab460f025d1ccbf19f624a45d14c8f8ea223ec34b4c8b86c64eea5c1cbf518ca10f45c14c878d6a28de35f8544945328dc828493f927e28a4818828d209d2f3e3e686af0d6e1394ae341ed9f4207b47bf4a9f8b2616447c2481d96f63e8c0fb8f708b133bd40f78fa081d700f49558588819700ec14982d1179d024e04980f101d6032c2a6881c94530a5454f4383800211ac514426999360e0c1344c7f854609822dfc75106ae0e722dac5b518fe16fc6454c75989a2fc42098bb8979f03f48e24b158e761d0c3df4abb8d920d645e795ea946f2c548198a371d6d150655d85412a91315635786b70e492aee37c85452a921a0c55d4c53812a2b3c13d803891b34f5c46c4c51a50a43cc8864c438d06234a61fc78f119530e61888456982f124401894e297fb2c74aa04bef8d621ae43924b7b83da07c47c045b58b7616d46434a918f5a1ecc0c294ac81d703ac06593bd28ed145e3e684eb16f6265212aca910a2e313a122c25504892f7e4a98398966f025c63a45418992150230ec9b519ae2cdc30e8ca89793095c0084ab58b7e16d455a4aa195422aa25d3c173174d2a862dd8aa096a7042c5a99552974f05fc7be40ef81de3fac77d8ff31f122f7c7ee49bf82f605bc7c948ab915640d44df905496c30bcca2f4b53a52a0f12375c9cb0dd61b223dad3d70f6a55825a5cecd0c4e3a525a3c7372a152b9e3d787a90ea926f60858be691b31ed419748cb81a23402455c8ab1d5e0b4c81548ab85a20b3475040ef81de03e40768f0881df3fac0778efa90df05fc45546e382e23e22121d3bf0592090c1cb43358da2340a096c3350dc604b439d87510d561f9c35e8e1311b2102446589c48dc7504c0964335825a1aec3a785e6825b0cd4096863d8ff2199a207cc1b120d0cd619a840f0c7a231c19a840f0c7a1a8630290048c7b06ac437440f937a103c6278b031506087462085b52039103e19a886f025a181457a8c3314ea087480e85bf189618f437286e32b262d549058c14866b04b420783350b662ffa19ac3350dc61f9c31e80d1113a313c62d8c4118ee2f143c086a1150522763028770866b0cd4434d005189d0cd644e877127c61fe43c2927110d217ec3e38c5317760cd461a48698bfe305a207c40f189e2ffc4348b6313ae1054541486995ce1cf443485178c0630c2207c517081d2d069388c330b7e312a59dd33b267a2d1a207c40f113b0344b50440f967622745f88b551772103c4eb489d967622745d6933b13ad227659d93e30ff25a8439e927110d2227483b840f0c062ed259dcae70e7a21a45484b31859e3f4a483c35b07b64bac3c78f66918f313c3b8c5ff188515663b88cb70b7616d4664433586aa15bc463412d866a156443781ab025a241a4f3c41f1779156609683350f9a311463288d920ee400448381d30c36164c61385591f3a13ac37c84ff20ea) (q (ReplayFast.packedGroup 6 0x579c36484f50fca1f7412f92e300be05240a59419264a137401a8033010a05ac50f8fb31676129437084c1151e26ec933801281db0f94af386c903a2159c076952d07d903b60e885670a1e14542b4870d07ca579c364858f03a65a2c246820b151628d4422879d0f1a1fe49168159109e17d43d887bb1536291c3e68575035616dc6478a1f143623ec7ad80ed001e12ec8e948458ace1c3436c837307ca1fec3e485dd0fba1e6c09996852bfa4b0493a941e891b0f9424685ad8ff22a5a246c1d10ace14541f295e70d920dcc3fd825f02924c9401a8579091907461f295e70d920dcc0e885ad0d531b6439286c9179e44242d4835303221fe44cd45ad98764c2c1f6c79b2d0907461f295e70ae61b6439286c906e607445e791090b520d4c3fc949b24ea5a2c1058cf686a71fec2d686a883a30f942b986d90e4a1b24054946503a217743ee81330d661ad463c41d1842e10e451c81970d661ad41f295e706e6074c3fd85f5109e1e342ba81ab113a16ac2d888fb0f6216643dd8a9d06a6286c007862911222df43eb891b124a431442283ed175e07422b9c6d90e4a1b241f293a3042251942b9825f0d5115ce0a485730295266e36c8725179e1bd456c4307860e266a56cd68715b133c6822905106123c32009cffb0026400a260c4c1097241ba3b8c7712665338e3148625067d1236252848c99af016422e896299ab3a947a581c71fb5333e3cd81332bf9004e7ed8fd300263a32663d00b238a369c6d28642979f1b6462a8520850b3f347eb82851f9d2ade55b87a1146d2ee65dc848095b71aec5e74869807222bcb5a403d95b63d8482b8f1320ee41d401e817901fa012c3128868996f16a402c88bc919b126c06c853d05722332656c7370e7a16aa34ecebf0d3a3efa654cb1128922cca506d009037a3b0a505cc610192282c50688688b3316742cc4aab8fbe2aac2164ca19ed206ec7e24c9b82ce1e6c1e04c75ab46059c3cd8c7498f358243cd908e988f18947f545c79202171c84384bb20f930ce7bd89031e5d30266048e65037a3ca2604c1c703763a12480c4bd186508ce1198901188d233645788cd181200e263ac75702c531be01e803f1e892e9e0be8ba696773ffc59d8fbc96e32dc47bf4c5f8f3657f262cc79b1715311e7f9817702f63cf2619c4b7097e420a2e3c4b9098241fa2aac4bd0aaa468c2e34b5596aa415255bcab71ffd058eb3988bd02c606e2615d5fd09ba51d46d54bb9977218a43128e93039a3cf2601c5cd0b96022a5faccad199d2f0e7fc8fb903763d625ddc7e5026610c23c4c1670f12084a5dcc4f70c564cca5d2cbbd08222fd25c5c1672372449a561cc3b27ca063c5614b839f7a3af40e08f5e9217013c0258f008f13059c2279682890312043c4890a96ff268c6d54a9da0ba3e648298a9d1e1d261e4c38f3296e33c6c0e38e7296ab417c7cd8f111856412259dc1bd1d792cc67468b311fc9266e1858f0089033d744cd8480965b2cec59681bf03963a0a59dcebb1f7606f42404b2fa36e1d5402b88af123308ec48c471b826a1c6a115c22b07052ade7af81c71d792a766159046801f3bd47bf8fdb001e3f924cdc1c71d7503b65458a1b1fe23d4c7858a371f22410401e80ed2a661464032890320ba416c8268839096e0a1c8b9498b812e1d7a45bca9d18c1227645893250b5521a625e88108f8f3b4c0dd8eea82b3052c0a4932502b1171e25e85c68ee3189c3128ffc8ebf59cc0dc8e13004e423c3d888bc86e70f949d9845302ce59a41b9875f2d150dce22993612766059c3c9808301025a141b987bb22311d7e22993612766059c9f2837315ba1eecad593568e370aec3728b1d163e1b1236fd03d1e05019608480650a351a760e08f608cab22dc28e45bb831249a22acc6ab0d76000419b846b0e3501e6373807889ef12042a58b0d0fca18947ff4481a0321f947fe441b955a54d21f8c06f17150fbe0e08f6c827b266c09e43e5a1860f9412a804287cb4ecc02183e510d21dc402183e50c0a21a21f2c3ef07ca010c06184810b9e2d041f885f12b290fc620d8605182a2ee41f88b5489bb4cec59d8bac88372d8c5e28c1f07e3106c0578ecd0fca3af21f7c3ef0086227402183e507de1204ae284eb0d3618141f8448187ca1fea1f8cc4b07e22ee21f7cb7107ca010c5e28c4f2b8a2ffc2088481183e0fbc8024481978a0f94ae28bff0822313c63b87810902137462d448187ca57145ff87c7189e010c63b85bb13de2f1408989dd057a173c62085170d3a04dc6ac43ef8abe2e9408989dd1352173c2ac82bd0a2e2e0c0fe83ef05ce4cca1f8c77d07e10f960218c0307ca13dc24087710ff219542ff8bba8cab262c96489210bfe230c32a8c3489031b642af8ba509c21f344d483590906036431a876f09021b7c344848b29262ada27bc3e51806010c44e855f2c3e1d7c3028c3316fe2fc449487f918990f96601804309ee0f943b844f789ee300a47dcb2f175a10645e144f78c0a010a1f2c7f907c90fc65f884f716fd0f9630284eb17321f3494e8197035623ec6268bb9182a2fc463a87650d9e0d541f283f116fe0accaba8b54983b16442cb8f9a98071fe45b84ba383763b5a563c22713a606e40b08ac69733014c02c861897071b9c0d481a509d61f3437f90e7057225ec4b185e1093a1e94287853e96e3) (ReplayFast.packedGroup 6 0x9e4420897f04fa1ec488c88e280170f94099879b02ce003c2c78163013203040529369292e063c2d48cad0b561d2c3a9874f0b76455414e83e30ff223ec2188c3b26ae2b0c3af905720f2043c080851f052a00f4aa4800a814b0f94007816301320304099879b02ce074c5c589d3224e06443a9836506ce050c9f28c3b245216c44ae82190202089c56380a50146129432388fb08621232060c79b020e4c2c9ab8b8a8133058c1f2813302ce003c1b981ff0132030456e809b0ff210c2060c3e506e6058c04c844f040a07fc09980c1085a10c43fc966d0db61e6c0b385a90b561d4c8db8337196e150ca8184ed057a2ce420d8c54866f0904b2f40c187ca0dcc0b1809903fe04cc0b3800f0137026c36b87f90a19026e47d87fb08021a7204cc10726ae041c227820502661e6c0b38099085a10c417392290b560fc49f28c3b0ea646dc060802f0136191c14040c18b521e6c45e80c1244623c204cc107089e1e6c0b3930b27ca0cdc11b85a9195a16ac5178753236e2cbc017809b0132150c14086430f7e1bd49ad416387ca04cc0b383c102c6568c1098757044e31d429d87bb07db064caeb416387820f94099879b02ce003c28c96730416058c4e880bf085a10c455586db0ff21f7c09a8025005a028ca29945107da25ac477968482c704cc113879b02ce582404b80270af2058c2d887bb2232131ca298279094a488c5f3451987ca1e6c00785190a9f0564154451987ca059c10880530782003c06a8789295203fc5bb818b0dd50f061f281330f36059c28c8213044e0f0228cc3e502661e6c00783730a3202fc21684310db604d43ef80d502b20aa466786f917e903560998431085a04d405f879b05ce121c06a8097155503560b387890422549406a890c8a33003c28c8ca88a8719944694519889e0f94099879b02ce003c1b985190dae1fe49f187e702b21cfc6568b0516ee46dca4d93dd11fa2f9c39c8bf48a330f94099879b02ce003c1b988fb0ff638544c58518890f1b5c3e484868a331e741f28133086223ec3cd8167001e163c5bb8e151f7e400482b8f9d1c2605bc29594951076062c443906105260f4a286c7e72cda32b2260c14b029201fca67448d891a2b9224fcb8f171a2e7430a8ba8891b418482b8f131d7e0a4c2a1417782ee05ec64f41779fea05dc79f44878e1a11ee085882488031e340ac40eda0c23edc0e28eb480271e84a5b400f87ca004c07681670f3604cc2fc87c90dae1fe43f287dd0be615d40d281a90bc6244488e889d162e209c6479651093e21a4263873519964b04a4d966d17ce15ac1078a1b149e1204007821713ca0ef437d928e801f2a6c5ee83e50266059c0e9820b07622a2c200800f1eb618a425b872e88030a4c26e8ba5059647142a8854f18210fb631b86f5199d0d4e15885af12e1083e51b8e5b041d03b61f280ed0f9a15d484a86bb09de13c43cd8a97162e1f744bf41d18aea16a42d58797100903b600985f280f34f9461d81070e522bb2009c3e502ce0f945dd80130e3a07441c180ed0e121b641b983e506a601e21c0c3e50db20e0c1a9c7c90bba1f74667420f930e3fc203cc7fb0d1e1a0c3db868d0d1201e4241922c83a303b4009837307ca1c2436c81670f3604cc0e887c90bba1fe43ee95fd041e04d4a84420f8a321b64041808100de1ca428d83530f2e1004afe41d18ff61e343db86630be903b61f2816701da30ec1f28013152e1fe4a6b936903a21e6c2d48b8b0cca0814911968483a34da41f2879b23720f0a076c0130e3a03b41c183e5152e1f243ee887904bd03b600983e501da059c28c850d0e121b6454b87c90fba0744971844f041d07463cd8057223e1b14a4496250482202446988af0072199423d40ed87ca059c07687dd0ff21f2428680130e121b641f2879b03a21b14a449625101208443c4805328be0ae4434435393ea0e0434841d19692223a076ca9707c9004e1b983e5002603b41f681ff03a20d4c2b4952d26ae31621a9c1fb18aa2fbc354864706a50746985891103a10fb636483e527460dcc5fa41d1a7ca1b6408385150e4a1bec37a85f505021f9448c40ed87ca059c1f28373002603b40e880570db2121c3fc83530e1a143c45085f5073e1f342ba81ab0562436c21883ed05f20c821a9c6d90e4a2f3c1568352890f0f941b9801301da074436c87fb0f9217743f287dd2892121c386850f24aa0e7c17c879b026630aa200c4011145121e2ee86d918aa2fbc3928bcf17fa191c37d93d7225204cc11396732c5a121a0e8c6c90db214545f787250d6a1acc37d86f528ca07443fd85f50aea059c1f6c78d0b6216ac10b83b10f6216620e8c5190bba1f9492a839f2942020414081332ce503b607683e503a222c412f8a9683a303b400983e503a22a5a156c6c90db2143ca7e910883a3015c3e487dd04be4c940a48035005a15e49a1897e81db0f940b385150db21c9437d857280270f940b3801280bf097c5cf40138db20f9407686fb0e4a15a400993570e01004e36c80ed0df61c942b3850f0ad20f94af386c903a2004c3fc88a10bea48b42db82b121b65a343dd8c0315d60ab2009c6d90df61c94283850f0a2a13d41b983e50ff61f242ee87e50fba4954971805f289259cc26e8bdd04ce004ca3a8c5e83a30f9454b86d901da1bec39285670a0e143c28a830507ca)))) (q (q (ReplayFast.packedGroup 6 0x31ac86a4291a8ba1d0c35986bb0e9e18dc31c85ab298e14fc50a8bb103ea2c9a032c7510e761d3c3a1869705560c343dc8573021a51b43ce945d05224bac03242918d7a1d44204873b0e9e1d0c34b8001008218d434a8d7f1b2e360c6cf801b0caa0a4431f8b351466339430996468ae724540864561854a0e5c871446f87b6437a158c5991b690aae086891504c7277c6db410d8ea20ac4131810d11ae08c2086c2b10d661aac9ab810f021a1ee4392426384c60ac4000846b0e861aec3a787510d561cec34b846f162a08c400582ab09a614842f9857288df1d4439d874f0e861a5c13182b10d6618dc31c9357010601bc080810f18d612942d382310cb60cee4c487f084c70ac43a886350c76041c9ab8b150462002c155839b04c60e62158c0010e861d3c37182b106e6390456585ab1aba36dc6bc85830c4e164c65842b18dc61d0c3a787510e760cec1bc846f0fca17d42fc871d0f7e1cbc41f93430b4e544c15883a9075a13142b088748e5f0cec1bc87430e761b8c23787e50bea1c743df85f90d661c0466c87f08e031cec08987230d9226d40218cc90dd7181430489fa88df0cec1bc800108d61aec355852118190cee37187430e9e18dc31c86e1159651742d58043002e531c2558c6b159e517c35986ab255d005e3a78743159616aca2e800108d61acc35d863528de14fc50a8bb119a628646588c9908de0cec44a81151a7634e469380171a791b8e3a1874f0ea21cec34b82f311ea1e0a370c775026a01a2131c2f504c51b7e0bf817d1b511b2e1108de88d531aec31d8639035e24e2331c89f086d006642988930031196629d93e88cab05f46cb81bf1c21191e71c94851a79171e027804d1ad116ee17a88308b5b0a5414688f31ba5166668f81cb1c210bce1798a5d1afe070c6a3457793462dfc68581c51afd121e2438db68ae7366c69081c11ab91546005822c8a9f04944c94473a7e2318203bc0771fde21bc7f14077943e4994239886f00ed14ee01380710289149e085851515d9147e6538db88a3343e400883bd0f324fea286ced1039a3922276c659144112369f2826280e701d40398728890f28ac6cd441b883636a40b88d64883705bc0bd8d6c83370d6c87c841b077906660cd819917e5121657f8cc115e5120611a85f2885b4c74293441b8f3258a41cd43ef852e0a24147902287cb06f475443e3a77e2dac164434185260d0488183cc8783143c2fc43819d9a0fbc7e44379a8ea342c6d581cd1a8d0dcea068db686cf00bc012802d057a25aa0cec19d15ed0d465cd8486867f1c3c55743378f8e3bd2007c00f20390c1e28a93fe85c312bc25c8e3083d33c347ca81e91f7109f62c188a884f32e9c4df86e31fe5089e59d8a27039606fc74242198f360f0a0e8d0ed0949058e4cf81a70071057618386de811352a45fb406587ca019404b81670f3604cc488815c80cb01941f281670f361e2440482110b5216ac044805328be52a43a586e711990576b398cb681331e3404c406587ca22c40328ccc81e3036427640d5851205c421140c19d023c940e38fa6817f302419f409b90c221ca032c73d0e961d143a79624801f06f4766400b8016003c60783e50016003c0b380a50e321c3c04d800b001e0f9403280d4814b1eec365409b8f3632b448885ab0e961d3c667409996ce16aa032c2a702ce1c6438f821504264cc42d6917928a2062c3cd934d2232014c2d485ab2d0a1d2c3a788cc801f002c1f28065001e4f0c0ff8c58801f019400587190e1e0f9400781670f3604cc8da809913a202fc21895290fbe2aac2ba9581162e25fa04cc3e5001e01940058373021254f45f38347069a5b04078820b24462fd2007c3e502ce003c032800b0e321c7c391870f07ca02643c687f90bea17e43e685750bc60e0c2d585b10a421b142e587b119ae117411e94f28133003c032800b0e321c7c391870f06e60f942c781d30ff61f243f287dd01324c9450d820f0902291c25f82970f3646d4052911d0d260e0484795290bc60164a5f836529364b043628a9b10d21b8472982171492113c1d8835115160b2c405917310a6213441c815517c230cc7bc954f1f0502661b987fb0fca003c005871f0e460f940b18bb9148e318455b81331749003e032800b0e321c7c387837307ca0424a9e8be705c20d3400785f50ff6436c2db8c031629003e3e48135001d01960ae83e502ce0744005810d0f36056438f93c3195a1efc62c8205089e16ac3a991b700ca5a04165857702661c8c1b9858f03a630ec11b809b02d62324a7985c70181019600583e502ce0dcc08687190e461c3c11b8a2f0ff6143404c806483a305741f280d58f36153c1f2879b220203540ac8b7682bb002c1f28219187604349e193e507e2022c0ae81d10b521e6c62c85ab040a113c3a98351236e17cca53922311e222f210cc00b0e321c3c1f281630266017c0b391b50f12003c85387c90be9003e084800e82c70f943cd8158828730645de8b5906f23172078c1670f3604cc64d848511b6128411340c195d2325c600921906ea012c0789173101e20e440d815528d239e2052d1b5199d026632a87d280cb1f2408495c3026a2bb201ec03d039606fc735403d9cda07147b8400f80ca571a005c3e5001e1e6c00587cd0aea244488e90ab232a4404ac08b17098e129435d84f112f6) (q (ReplayFast.packedGroup 6 0x4235851d099d00763a886350fca2afc4a885f5158a1e7c1a2400d827e0b640068065000211ac170400d801a065400e813f0ea22c5426982a5072e0a7c458888e803b04fc58a871f003904f609a80cb800211ac35d86ab222d031e1bb82231799007e1cb88b1236900761b986bd0ea20654006813f08362c5431a86ab0c7615cc8bb801d05fe166441683970442007c6d98da90d3236844878da5130a032a00fc373172e007c458813c803b06542b99177027e1af43a88409162a019431a863b003a20b41cb8a10803b15cc09f8195090e003458a80650d7a1aac17d9425054a0db400e80c71b520a4c6d240c7972e306c063813c809f0a241438de8803b0b2c2438373027e106c58a80650f3a0004020801d1b5236941ea8339110a0c148b9911f009e368a00ec373000201045cb9499027a00740c080950172215c25283772db104f66ba862b1aed003609f819505b204fc58a87510732509446f800108d61aec31a86ab0caa11bc1b9813f162a1d441cc942511be1af4355848705f6088409e800d134210ba09ecdb51a8e35fc131813c801b121c09f8065001a51645cb84f5023219dc98b81d7094906563a8873b0e9e1d0c3f286970be90036110837300ca1e740009459172e065400685831c064fdc9b788808b5b3684473890f16b50b8628e8283a852133a0cacdcd0c56372a09fccbb050636dc1418065000211ac35d86ab027e14942e5413f850606542e0813f05c256b447986bd0d561c8c17d42e18f720b842d64389800211ac3a1874f0e9218d439d82a30712192a2d6c00108d61aec3558525079f01942e542e18036019431a86370c76042c56596570b7656b45f39343059613d41248ab105c2391c1e78981154e19d455243cf8002010423587a30b5a202c00c8dce850704fc2e0800108d618d4a9985cd0f7219541418135079d195639185c085071ee42e6813f0b8254cc000846b0d7a18d4355828305fe0f3e24683ce8b9b1fe42e64645800218d468a8dc31382385a2e6c5c10e46170409f82832a661af435582ff0f7212340328751073a173426186271c21173631a8aa3157e26b441a8e1685071c8ca998282827f17342e087231b6e17343dc801b00ca00047208d5d1b3637d425c85830b5a252c09f46138036369407a8d0a8b9b1fe45ec45cb800218d4a2145c98d7a1aac560881e8b8351742b9459999b6342a2b9c06514f1133e0008635150e2a8a252cd2b1a7618ac69e448d800211ac355863b05464b4a243c01b1b6603f46d242e185c20002237c5211765110646f87510732297a217c19500ca1e74000804122e647544678db504c61722110c6cb04420a346e0441b8dbe2c4c6da437780a2012c69c4373800212dc25c8e38832b065444b428387ba0f6c3314263800211ac4f640bd8882292a032c283017a01943a886350c761eec9e18373072e098c592848c86e702f4148c00b04610a0e0328021140a02f2131c0bd2616019205ec06505060a442438291050602f403286e1293e098a148c0650506063405e84d100421742141c0bd05060de417995331c2636dc0e48d5c8507019405e84d100420a0c5a7837302161d443c1924d0736002c1bb42838fca17d403280210e760a0c5f58cc8850701943dd8283085e18dc01080bd0e861d3c3a8863b0e76518c148839b083611bc267441b80ca1edc01087010bf10a4631b863900ca0084b4e86b30d760a4408989b50a92014c1a2c6a908610a463a18a0885071b8405ec06505060d14010949f04c601941a280210506527c2bb818d0296172c148800108d61d44355863b0f760e5ca9f808125a604d405e85f8868b0a0c03283450836121ea4f8576883701941418345000211ac35d86ab0a423034a4f8486868b0a0c14880650e861d3c3a8873b293e1a5c1a287bb04c6000423587510d5618ec99285f526ba0e5c09a92d2868b019414186ab0d660a44392818d02120c36177802885070194141800b068a0a0c032800108d61aec355873b061a0de41b985210f761f942fb91b319910c36141800b00ca1d4431a863b0836025c186441b80ca280c14187430d661d3c3a8873b0d2e0bcc32d87bb22ba1fcc63943458042496a186c7bb0732263c1cd4283800211ac148845b00ca1e7402087430e9e1af435586370c720c340108b170b9617341bc82f3159601842d884a518d62b3c07f945f14860d1414190152942171c151841b221e32ba186c0650e861acc3a886370c76280c186837906e610bca3189b502261fc43dd87e5109e2f441cd846f84ba2db2186c06514061eec1868acb136a044c9ae87510e8618dc31d8b6c861b1d0c3a787510e761a5c3fb89c485231edc032410d85ea20b2032c10d00ca078c03287430e760c3414887be861b0194086800108d61d0c35d874f0d561ee4118800b08de148460d85ab061a010a155c7510c6a18ec155430d861a39043128e3a88df01942e0810c861b1d4431a863b0bf20aae09a87e5135d0a4611883db0015019608680650522188c1558b15061a1914269430d800211ac3a186bb0e9e1aaca2e852118d643542d380432b1a28545938c991912225489781e11a550aae086846f052301943a784870aee1f940314065821a19640868065162a1c743a1874f28ba0a4402185a70b56435400e80d918d50a463a1874f05220074ac680950b4e) (ReplayFast.packedGroup 6 0x281c4734019800e18d431d934500121d441ce86e10e3e0d1c00b88df15ae18dc35e892b001a0004235912105960104179800b195e2d7c5658a0713c613d403085c71b76368400c880a802f0034052945d0ccd002600381090c6a18ec9a2800d0e861d4417787e50ff610dc219839b25be5782003c00100821af431a86ab002e04340ca82ff06f2184c166830d138619140638b5b001212ec048863f1a1a35241a1817510e2001c6594009818e00046e98d611a4a4cfc146800902ea165423a8cdc844318d45ad800d0c6e294452c8a570ce24cfa0cac0170d661aac3708724821b1f9400687430e9e1fecb57810d17a2018a086c221002e04341c48247059609740ca87e50d561acc39286e10e7617e42fa86c90ad22c2c6649253045605ac13183770c261aac35987250002010423586bb0d7a0a9480d8cc6854b003433386350c6e47f410e8af315fe2bf48c78afa821b1f9435586b3002e1c9437086bd05fa00343a1874f0ff610ccb5783f700c5005e086871d0c6a1af43a886ab0c76005c17f8379070620b41ce85f905aa2d4200bc00d0e3a1d0c3a786350c6e18ec1b8882d054a04d434884d5099251742d380630086005a1b8c10d04ee1d0c3a786bd0ea21aac39d82fb2942030c34b82f30bea1fd454a410d8fca1c7408680ca84ef003413b410d86e218d431d810c86e31f9400687fb0e3a1d441b8839b04410dc6006800108d61d3c31a86370e764d94a4884c900c6430c00b4221801a1f943fd86b3165503ae70b8dbb1c12374c6b08d9f0036088414780ea85a7374c1698d2486974d1406542d1800211ac35e8751086e101c51f82d1145901de20d86130002010423585770562188c657886f00ee2f9470b4029826a003431a863709820aac0c59491010600a21a2c4d515910ce600686350c6e4d5c041949085c30034170430d8d7a1aac17d800108d618d42d64307aa5a1c92166c7510c6a18ec166826685ab04d416a40679b5619e403342e198764f9439442d999da17ba16ac00d0ea218d431d882d073a2d22168c2a70e861d3c3a887490e760ea49988898859b12341cc4067800236ac7088d511b1634d42c18066853f00042358dab1c1e345445295391a690a2e59e8a4a8513042431a863b268a18dc38f874f0e8616ac000846b0d7a1d4431c88d509ae12ac4958c6b078e0dc4a544263801a18d431b8a7d150229ec16a8a7e844718dc38f862318d60604000846b0e861d3c31c873b2b1a12ac65a84d70a0505de20d8373000201040bb82631022088c6da4263801a000431a804b1a7a34cc51e8d2c84470dcc000804110022044410864682ef00040208e451a86012c408413d854e4ce2032c38b0b910036032800d0f7646ca032c00d107e016402a8065142a2532006c00d02ee54b409e417782ee0b6409e4177801a217c09e413f8ea20e5c000846b0c6a384c7028e471b9e31f448b413d84c61fe400685590e760034036c231199217da00ec6b30e49003600e91b3001901460008dc30c7e385a006c13f003a1d440288223072e00340bb818d0542210c31a863b268a04f43db806519da0004235845b0d761aac2928db71c8e381471d8d211b3605ec14b84f9128e01b2111c1771162088a09ec00d02ee007409f805102790a0e14182970516375a141ce090512379a111c13f003a46d209ec18d0ea218d431d9325072e4d141508357108604f20bbc01d027e0144032919d088104fe028800d000211ac3a883cf027e147450984d1021600740bb8399072e0634a9f41778c6a18ec0bb82230aa6099a111c13f000211ac1e78a1302ee00340c6851d0216014435587430d7a1d2417d8bf882ef04fc6db813f001a000423586350c7605dc13382cb003a1cec3db8a9900ca088400080410c6a250c53d8a7308ea50d20bbc06500a200745a8413f879e014400686bd0ea21aac09f851505fe00740bb83992c0a13440c685d1280647d20bbc3cf027e145402886bd0d560bfc00687b70c7618d413389c30c8a1fe426140c7859a0b446864051801a000423586bb0d56088c02880c7031a05dc50993cf061905de006805119fa088c0328b3f0f6e1c8c00086351c76373c7238d210c7e13e454440c780a2088c00680c70e462f5a063c2230c6e18e400680212d3a014406380650f761edc391834b0ff233f459f87510736000421b82cb1b6e38ec0bb8d2106ea006c45d4051844618dc31c800d00425a743ce8001008236dc7198df50036014425787bb0a463812131c065000211ac28e85ca8447088c006949f0329088e1118723001a088c13187f700421f941418065022611e4000846b0e762fac2fc8cc92bd626d2141c2f500d1098e111801d0ea20e6c3f2800d0042134435986bd0d5618dc21b82fd0a2a11f418394a92115088e00e8751027e46741cd87e5000211ac35d86ab086e0bbc88b422182ea088209fc6ab0d6604fc392422182f6353a09fc7b7001900763dd800d80ca0004235813f162a003400e822304c6134c11082e084c71d4404285608443007400687f90441088e00e800d027e2c54032800108d61aec355822319da14ec04293e909a614841414223827e0b643f2801d001a0886000846b0d761aac32c9116803b007409f8b150e3a517200ec13f162a01943a8801d0732509446f8a60803b003409f8b150cde019400e82d900ca))) (q (ReplayFast.packedGroup 6 0x31e60d814b0292512403f802d0afa2e4c07081f4816f57740f281e11dc502ce61e8137178102ae0f28336814b13acb1b409183da076c0f08f72803b007440e81e11ee902360f381f900f3143477a407783ce2072039c07303e2079c0fc8ee880e701cc6798fa280e7076c0f28eec80db13ac078885a80d300041d9406780024bda032c0012755018647289530861015e194845680a300042f08cc4809f2c0420f8ade809710f45344029abd2314200fc05318a500360b7800c800f1d14003401d83b62dea00dc171105100663a283be802f012c059400d83be09b2004c1730fb1001e2be84428003005c00086b30d56001c9e18306800f000400b8277245100060038017000211ac004851d001a078c0038e47000211ac509851d09ea390400b86bb0d5618dc31c8d5d0b0605e44e581d11c661c8c01480b711fe0254b5e400d800211ac003801c8013001c00b80010036391c0048a931a42006427c81e31c7500260038e470002390425c8017001a01046ae858302f2002400f8d2109f238ec087872326ae37d4048943301ea283c55485c50382163c6cd82490cf6285200fc0071c8e39040008d5d0b0605e400686370c6a11cc25c80170082041c46094a922f634fc025801f0e464d5c6fa80b728660a5465c85fb0b89007e00b8107000e1acc31a86ab0c761c949ab9345167e04fa00dc007002e09dc00d8bb71ab9006e003801b1a42000400f84f90e3a38ea00fc0071c8200042c1801b1a4209dc00b800d0e861d3c6408a850b6a07046cd867b0b55006e0068749002e1acc03c4019800e005cab18d9b190a0034000846b0c6a007c0e28e13122a0e4ca198c7d1921005e00c807100ea00342ec80168033001c6db801b003200342e7949b2582163c028808b09a2003431b8635000e4b040278e47285611ca028c001000e013c72384bb008205ac0c68193030e35747028d79022e0a5c211404f801a21f2014c00700021da439182951be9007e055800d15190066003800d0c6e18d400c941308e5006600c80071c8d0066003800108d6006400ec71d0a39006638e800d000e50a416d86370c6a18e46db8e411c76006c0be8019298e132447e858f079652446f2804f141500660068c610192001c0008635197a11b46db8e4102fa4f847194017907e0034039805900ae015400386371c8e37947198b7309d9002600686350c6e320a003c009000e01bc9ab91b28013001c006807300b2015c02a87430e9e18d431b8b170bae28545128a19143a28843388c071795001e004800717b600243918009003204d41ab801d000e1d4400f8009003204d4003818b002e58441c185f280330024391801d003201440048007001a5174630802900c226b48568e1680c3002400e8051000e00a403086350c760d341a58743003a001c3a886370c760e5c4588b6c80c300343fd4029a8ba0034000846b22421d0c35982a70ff61fc422883a9005226b4af0933102120a7a014d46d05120c0200ec009000e2f6c0048723001a1acc3f287fb156600340048007027a006431d86370e861acc028945d18c21f943fd87f1062a0a0c0648cfd0d761d3c31c82ef0bea17bc08f8623236a00e45248223011a163c0bb40198e3e0026003800903c61aac00e82e1001300a40048135000e000423586350d5618ec028806500d21f943fa8113003251b4969826721ea02141b6801700ce055c030800080cf000453c89cf056212e403b406580522522028c007001a1d0c3a785cf1592131c60d85b08053001c0068345000e002401480510e3a0e0c3a187f5026a09dc35986bb0e9e517403282ab0316151c00b85a70a7e196a032c63b0c6a20b40a18a7880a31f940044017800e1aec3a782d88013001c00b81e3002e002439d838300d9006635e86ab05fe18d418689c30c8a031c5ad8b590002301c31388f8802f002435e86ab00320bfc00b8007001a000435986350c761fec392827300a2091ca36826721ea0db413180618aee0ac431184b928ce01da028c6bd0d560bfc31a89c30c8a567420b4019801a001c004863500ca1fec00c83932221006635980090d561af417e8ab2802f0184004c0070e9e4fa40314007800e033c0038635002e014409a800900320b344e18645018e1d4409a80a480131aac09a86b300d20022028c017000e1af431a86ab00a20bfc03382cd138619140638751014b0b341ce82910441019e02880618e3a032a028c6b30d561b843928007020e005c3a786bd0ea20ce41cc94252942018a00bc007001a1d0c3598017258e0cec118401985c2001a00bc6b30d561b84004c2e10e49001e00380090032005c1bc8061026a0d5c2df806711be003431a863714c629945338a5100a219c41694067826a16fc1ab800d0c6a18dc39180a528ba11cc5df88b680c3001c00487230195005e003801700121f9400c800d0e861acc1688bd10fe21fea00cc00d000211ac3a186b30d761d3c31b86a50e420f2ca2e8383099231840648cbf05b6169c29f914d1962123c64a4017800e1c8c09a80cb0013001c31a863b268a002438f8751073a0034000846b0c6e005ca9e806928be0bcc890801911be298c5328a67127619c4075401985e61af43a88409001a0a9c88c8a1100cd005e00386350c764d14004871f0ea20e74006800108d604d437087fb002e237c00c8a632186) (q (ReplayFast.packedGroup 6 0x1a6a217c5d90ced054e0a991e316050ebe1ad80d12b1a0ebc21746ef87ae097400846778f3611e220fc105083d19963128efa8b1b45942bd858d0ced168e25584c90f5e19942d192488dd71ae435881050339061e2be8b92816300840c380b08dc71b949748cab065d0da6b21925a804b00941b4412b804a04aa2e4c0250b910d9e01283668c77009431d4455804a115228ec0250a3901860128060826b009409a406d804a01b2078c02501e11b860128bde86a700941a9448b804a122a096c02502591b7e0128b0a86c300941b04349804a0d2226cc02509b11b4e0128b74879f00941e746cb804a1e9213fc02504fd162e012858a8d8b00944c146bd804a1f6a2c6c0250b190dce01283728d7700944be46b3804a25ea1ffc02507fd126601284988d5700944b74345804a0d12354c02512d11a9601288408d3300944b14697804a257a349c02512b5001e012800685e70094179468b804a254a33dc025129d19e6012893c8cef009449c4675804a5112338c0251209190e01288dc8c33009445c45d9804a22ba2dbc02511591696012888a8a93009444443f1804a219a1e2c02510c50c3e012885c8373009442d408b804a43da01cc025007101d6012808a80e300941ff82d880df18a482c40598c4e0c3a02acb41016d014e06883c50be9009e3218fe8804b0fc40378053004a17fc4e4402580e2014c0128027037206ca029c05500b2014c37c84eb0a91015602a806f00ea1bac323405580de01c4029805519d6178c5cc860d0c4228020dcc043128a002c0138025026608d40dc406f80de27ba038c05300aa08442db406f80e201bc11b8bed0b4a016402980550bb208440fa861915f2180c4b6886d0bf625da2ecc5d92186259a323c04315f11766013802503a6191c0d845b780a601540fa896680eb01c402c805500ea16dc2ec85a88cc71bdc0ba46598852102230cc05300aa186232ac77d0d1519462d4857e8c8f1e5422383632385186610881f512e914d6367951726fd0da685381af035a13ac3e686f90daa05d41d9858b058a126c29a8c8d0c3104ae0958369036100ae0158031006a00dc164863a8c8b275410946438c52311a2e4c0d1127a058a152c8fb054a2a02269c6f705b10d9e36d87cd06ce134a152c8fb0b920a9231fd1ad2bd50a9647d8a5e80f70a9403d463b8f921b5c1a246398bc206ca23dd2e908f655020a5c41506aa052a124c24922a518de25e87148c6b526c01090ca8b37166c01087608c47164c0aa4203820a016c29b86d90405184e3028a828baf143c2f945cd8bc617da2e5c16f268d150e26485430cca25ca08ec5930c4a0472138c18304e1005614b801488c700c42318b228b93104c534452d8db60d9a0dbc1b70a59171e61885ff184917160058a5e8b831b5c19c45bf846a002a2ddc00b150516d60ee83f72b7d16be0b183a50b5516b6540841314bd012e0258a6d0b4f10f4541442d80425a4a20ec42d120508be20e822e8b4b0154918459982720e622cac299133915de3c683708ae7002c53c45698f6a4f5c15088b48ac307fcae940a1a53202840734559802208ec28c455383122e1a2a3c70f02e914f6005804306b6595222ac2bd144507960f28eef03b63bf20f2c1e503de3eb2071c21104261154071453b8eb24ed203bd2791729007603b801c82ef1b6c0bb453590ce31a401c4531887a2e02050c0a102e9149e04e952a8a4b07d45254523983a1e1228ed5ed0269146e489826287a70a4c95883d28a2f479c19483ca8a2b17844ff4117822e2312240c10524a50006000848086a300041a8436780020d9a286c0010a4d11ee000847a8a0700044ed433f80020cfa276c001199d135e000926889a7000428b4269800209a2267c001187113060008a908977000461f44b9800216ba1f9c00107e512ae0008ae6894b00044e3448f80022d4a246c0010c85121e00089dc88fb00044ca44798002232a23ac001257111ce0008b6088df000458c436180020d82236c0012471116e0008cd088870004520444180023312217c0012959108600095c6883f000451d441b800259f217bc00105ed0f5600089f8879f00044fe40b1800202c21e5c00113610f1e00089f0878b000442443bf800220da1d9c00110550e3e00096ba85bb000416e4389800214c21c1c00119cd0de600086ee86ef00043694235800208d209cc00102710dd6000951a86e700044bf437180021a4a1abc0010ca10d3600094dc86970004b284345800225aa19dc0012c490ce6000916a866f0004b46430d800254a2183c0010e090c0600095fa85e7000448e42e180024dda16dc0012be50b6600090da85ab0004aba42d380022382168c0012afd0b360008dd885630004a9242ab80021ef2153c0010fc50a960009488853f000429a42898002423a141c001071d09de000853c84e70004a52426d8002407a131c0010e21092600085a4824f0004093422b80024de2111c00126f908860009350808b000402241ed80021c2a0efc0010a35074600083c4833b000484e4199800243fa0cac001221505de00090e882eb0004362416380021d520a5c24b0eed050e0b28cb6827f1bec96d4135806200dc277885a822f07dc5b8408d811a2312089c12521f64ec40b4410d833204260ce8ae281e34f4c0b140eb8daa1c92067cad308422c02065c033008d) (ReplayFast.packedGroup 6 0xddc09c859b01aa1fb42f48fc31f8a2e8422c8597095e4332002c00f02463eb400d800300162ccc1c58fb702f60e4c7d7828f1d0e03cc1b681d3079a220c42582291f5a3674313862904263f247e381810b4204e2001c01b0666003c00d8c1b1eee3a1c7d68b3300260db41c9838b1f5e3edc00a8003000a2d5c167800d1f820c948f38fc7051e03cc0b7804d007636749aa84bd1f9200a409c4005862e452a001c015001e006c599801307163edc1c98faf051e0db47d68d9d18363ddc74380031f8e00147e4813900523ed4081829b062e1e648d44029851e03cc0b7804d00760b3c9aa800d096212fc7e08fc51f960c942ce854280070054007801b1666004c1c58fb707263ebc1478c1b1eee14dc7e28597020a14a47438fad01e605bc00280031f9212d40c681791f950056007801b1666004c1c58fb707263ebc1b68e871f5a367460d8f7702de01347d880151f9204e401480411f8e14dc6498fc50b2e053c0aa4041808212b425884b71f8a3f0c2ce845d2926036a020c28f01e600ec9aa402984723ddc1478fad01e605bc02680411f8e00a425884b71f8a3f0c2ce9284808336742688388802b3ddc7d8828f1d0e3eb4079816f009a00ec00280411f8e479c182880d102a20042568014808308e414784bd005309bc3e1830522963ed2002ce871f5a03cc7bb816f009a00ec29480051f8a14dc7e38c93027a188a00acd9d0711004e00d8149003604540078e871f5a03cc60d8013264a006a009cc931eee3eb40b78fc90c4e164c8df807c801f006c0548b33122a016c05495c90082003c0bf801b0026306c0c7811b1666324c07b859302a21f4441c80cd0c8e00a400a81728053131401440cd983616a426285370b1e003c0bf89790712074c005820d0726063c2d496850382046c0a88657107621940908ad10406080202dc0a90082003c4bc80130e6e1d1403480f700b61f4406685a90f2e14dc8848533221903360548745002625e439b80690082003c02d80f70fa217a43f6855f0cb5016e0548745002625e439b8069031e046cae48041001e05fc64980f70b2605443e88839107a016c4688173019a00560bf8b4b0c4e1c8c38e803b2042175400a40f7831e324c08e4041815225e400d818d02721ce402040d589a21674014c02900b5010600d80a912f204e40c6804102e6167418140418152006c1bb801312f204e439b8069031e57242cb87d11666166c0e684b7008205c408d804d01f63a5431880f701aa08040a3943c81f712dc02081710236013459980fb0a56035441c8201028e53a20b9d013037a3b220a7d56710750486182832514d60802070c53907961bac14f40db831a543a054c013003604040c482050459004e00d8c1b0152038400d812312f207640c7811b0242003c0b980db2b92053c3b38e951066211c0098c21169608a42ea80fb0e421f4206dc18b07160a7406d839109ad048607080a9024625e400d81390f5604841c583ec824303840548123003625e40c78a0d02422d5cae4898d06da4c92090c317194a0bc4090834c829f006c07080a9024657240a3818f023607643b3883302e2013431b87d10e4603840548123003625e40c7804d2b9205c408d81d90ece051c0de88330c6e1f440a7883b10ee2d5c2ea865f0685053e1c993d700160b8c0a6d23d0919051e147829303821cc45ab413d897a20e441991730c6e03ec74a41238246006a076c7410e9616aa054c01b166604040c48c1b0aa20db407680e101520c5c2ac40ed99c22cca054c0ed015205f40e28bc720d1038600d80e1024706244114121829a084a070c01b01c22ccc1c595c907260704147836d183607640a7818e81c3006c45880e103160ef2070c01b116209344bc81470246048407083bd08ea514a070c01b0242048c016824d12f22ccc458800b01c2037c38383bd08ea04f498490eb0659093600d818902021542100c3e51fbd073680681bd1d8d07067ea81bd1d45063e73c81bd1f1502a60548e7882f313544e6414f823605c484040a9838a3e7200dc2a904620aa41388101003602a49148381049a3c7408d81d3029e20ec443800b06da4d5c08e95b3180243843918f5081530aa4138801b0202070491483811cf202a40e9820500160db49ab811d18021c8c0be40a984620aa200dc2a902023a1c79580a9045a08047bb801b24520e02098c58309f2304a054cf2b1d0e0aa40c181911eee0e04118801b82f204c405482a90202073434e81c103a6002c317836d1076164c443841d0aaa063cad98cc121c20f4400d8fb5051e3ec47d782e91949155609880a9046e0aa20bece791d623a1c761898d1d6903260be80fb0b8603242aa4303898e17420eac11b009a075407d8302861f0c3cb1f4511847a0b8c41644cb89961444a3e94e08e73134460285d08e6b0c5ca9d472f988a187c63241c3838606fc0e48f228ddb279c63145a18b421e3c376437f86fe2af2349c57d007103c61b580f0825f04bc01c44a3868e0adcb66437f95063194005860116050b5e16b8c9d06fd09be13788650945069e0d386930f891ca61028b0c81d71a240754725a14e42ac3ee87e1083509d64d281f91269091613a82448e2b115c97d41a183422712388c667156a2a820e1cfa303863cda385c28913251c160c790cf23160404a3890b28e030ae4aef43f187e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc01480952d5903ce02787f70e5a2be2027c02915de2be404a8b0115fe4af449188b315e61b3c0bd8af10a02249440384850a9a18b4079814b08ee2bec238846b124223a443d88c30ec625944b086d502fe47443d385ed0cde0a5cb67865322ea0344123804f038e161c56f417f82fe025457c802915de2bcc0bd8af115fe180c57a87932d5e10e42fe8af70aea052c23b8afb0efe2bf433f91af008a4f04624417b80522bbc579814b08ee2bec57f817b15ea06043bf969f15f905ee0bf8af90bf605ec57b418195fe2be404a802915de2c0495e892111d22bcc8e8866f02fe052c23b8afb08d612143e092f515fa05ecb67863315ee03442b8836f15bd05fe04a87fa829700a45778af9012a2c0457f92bd1242230c2428af30ec614d4499858515e22bd42b896ad15ed025657c809515ea1fd40cf40958f36052c0148aef02fe15d45c986d70f921be418684db15fa2bcc3fc8aff16422bec3b9809482fb0a9c28e85c882971fd40c78b028053060457c872d02fa052c01484e5071e00945c2402982fa13940a587cf0df2157c0bb838f24462e14014849483034f040a5417d82964f040ce414b95f2052c0be8af50fee06042fd8af683032be457a817b0c062bc20bec14b0fea052c37b8ae315e62c043b1819b09ca42540c096a5032e10e40be419b829657bc0a58af715e62b8c56a82b516021d8c37b9089087219a20a5caf3160606840dd819b16022c0c5718a4b051624a4aff8ad512420cdc43d823515a62b7c3fd835502961ddc4ec8afa83772c0c2ee819a83432be457a819f8c0a2c0a0cecb0303372be40c7c5ff15ed060615982b515a60c1c56a417f95e21fd4581860915f105ee3fa84eb0f9a2bfc580875915e605ec57a85810f0205fc2f783670e7a2b4c57c86d1259e14ec490866f118624cc23596cf15f64a8457782ab0d9105fe37b908915e613ac37b817f0cf605dc2db83f714962bbc56980c3019e1b540578afb08be2ca20bfc439032e2c043ac8ae308a22b5415a817d8d9a292a0bdcaf3160213ac37b87cd214e46542ba96a5032e10e43558ae30d4e2b4c16a80451891036606e80d9059105e68f4933106321b6c1a64173898605bc47d4171876a428a0b7c2bb2d9103be13c80ef16aa072c7578e771c9e30bc75341558bf204b20a8c35b0739053eb308ffe828f1b642904143a7a6204a09ec7cb0cc502360e986b10d72048c1ff83fb0119048e4f480f880b3016458390068243040c84d9278823b00b4019879b0285046e0688273170d039607286f9033904562bd8468819318ac064410d8ea61632084c1a1036d03fe0e18bc281f7269458840f990aa11b207bc10d033d038e24c824e80f70c3403d404f8016013a06dc7cf0e35035615c8244819b081cb5340a985f228a200bc03b002d025642a837881170efc247407d893209fa02dc73d0ea61d1430c84050bc24c0a020c0d10f9a088c37040298daa0dd493d400f8efa10f43ea9690800b000c6ce8d41046236e40eb80288007000c007822b000a387c6ce81f100531f343e78108801f000c014945f001e002c28490bd183628c44ce87fa8053006c06e80050426000ca54958528be003c00592970a12025407f930b046e4d5c0c48c7306221d1c33e8cb70cb5006e00282130006002c07f823726ae4f940c4819a802b19e42e484a50bb1004e22e8462801f003c1388c1b16ed003e002800328be003c1158acf29de147c382874c801f000c00280ff0426002c11b93570aa50016001945f29521b9c07f800f002a002c102820d00360104a3280131f1600a43778b77000a016c2ae8539077e022c008405b8dde0d6c27086e7181645c449b90ed01160f0a014c11b29521384a2f86e701fe42f417382ef0886116c7ea82771fda570480c803f051a404c07e8597001212c480e8423099a05ac0b88a4307ae3fd2009c003001e005400594a901fe517c284820d2ba601041ad946509c2006cac280d10dce06ec00982e70886116c13b95c100b601f401483b702c6066409c84610ca101f663983a71e99016e001804128ca517ca5486e70036004c22d84e101fe110cae082e704ee0bbc85e800f03760054102820d04d600a41c295b519422d9478e8287096205bc0ea402980160d6c106838b0a7a0f0c10c87290f1e036a009c00f037e000ca5480ff012a0054102945f001608340098041003656141b681d305962ddc01485cb10762164002904b269240dc1c682eb20c2003482b4005a8be1bbca3280d129521b9c07f83b7074e001448c80110502066417286428083000c007844f002900a67ce81bf1f15006e00194a901fe02540078015040a517c005820d002656141b681d30a3e27846dc8d7b05de0e2c6fb800d1c0d005611587cf0f9a0432009d3b301c5003e0018d9d045608347bb94a92b0a08147d6800b01a2074ca2f809501fe28c42279465001e3edc13983a707b20f5c1d5957d00ea17642ae8043059a18a45b2400f86da0f240068fb505d60bbc008400d82de03e414983cd10fe220c419884b02aa1a841144005a95208ac227946509c21be4239400380060014007801b02463eb40058b3307163edc0bd83931f5e0a3c74380f306da074c1984005801e006c6ce800518363ddc026800302463eb40058b3307163edc0bd83931f5e0a3c74380f30076189c3148fc91f8e) (ReplayFast.packedGroup 6 0x17143fa82350cce09063098a7480d702cc2e2823500d61be427584ff0dae1f240ba826b04de069404a80b30b8a1fd4120936d26ae4b1c5c34241812a01ac37c84eb09fe1b5c3e4817504d609bc2f080b30b8a0904138d61f0ac6037606e8479089e085c1dd815b069222d2120c5cf0dae1f2437c830d0cce00ac9df82c906c20904138839d07c610340a5856309ed09c660d8ced12aa0ef4043820b094e54da137c0950166171427587c9212a2e4c09a868b0e8a2de4137809f0a0a422c262854484d713ac36b87c90df205d40358095018613fc05985c50be201ec4f4826b17261a2c3a2877b04e200bc04f827727ca4db49ab8a4484ef084460d825e84e31f24137d3bf0fca0d5a135c7c90a2a0252035c0b3012a17143fa85f109d61f24372842b23561be4296848706ce122c2f081a504b2117c035849d0d95096695492cd0e3a30b2035c6f90dca1f2427f84210a5a10ac8d5866703a6117c27486cb0b9e125c1ad86ef02960e5c1cc90f10d220b749b68c1b26b601ac5a080ee812b1fd485584eb0bd609640d582390129096627585e70afa1d143a985eb215602cc3e4826b0b8a1acc02181a90a121b5c37c84ff0ff212e40ba85cf04b2090458688e30ac6052a135d0ab047200a212cd36d26ae0f8a127c20108a908a63e48228849b02cc0148bc5087e2eb2123d2dd0ff508b63c789a7113609b2059c22d06da02cc3fc8c6118ee29fc005820c848b18043068c5a84731cbc303860d189d02ce3f980b3045a0db46308c5714fe002c063c601005102ce116836d048a1fcc53f8bfb001600a4630821d0462104405980c7047109163f9824700520934116836d18c229fc10e82310166031c1228f3e849b11241238029045a18043f98c56848f08b41b6800b0fe629fa116c7f5045a0db40058a79049a091c0ab424d86da16ec1164247849a0db4116800b1506093c2ee8a6f0aea1f2488e8a730c1229c485384a1093606a453e83731642091a127c36d045a002c541824d0c0a29d2126c36d0ae608b63ce822d0ccd091e3b98a7a845b1fd411642458fca5672116c24d045a0834123880304621e741b6824518b631040638cc1026e3cfc79e85f10b9e307c033879b0ee61a1c4d98c6c849b18041164247841a2a0a122c20d17fe0834116837b048a10445414245841a2a0c116820d1ede08c41b68c41018e04dc11cd6191e6908b61068b0284531e6c392420d8c1a00a2103c25907e1053e0a78ff0840300cc0168289037106fe31481be83b3178425d41d78f360dc20aec15d19e1075667481f903ce3bc20e8c35d132107360e889bc838f000c21d8fac83831bec15181c12a822362035c4c500d5071686187fa83870ddc03141c18f72528a0dfc6271e29058692d816102b6051202ac1bf00aa01643f786fb08ad01563e48b0d0fca06fc02a81bd045610e40398028837f1ae458687e5038201640df957083831ae458687e511d901560df805903821fcc02a41c18df6054a02ac1bf0d722c343f290a3102601545dc8c1b2892255437d851880ab1ae43f290a30f9208ac4c9854f023a01520dfc7ef037e1be437d926b08ae06dc58687dd0f92019c2f0806900a906fe58687dd0f921e3c14481bf1326025c31c846e837f1f2458687e10fca1f743f787711772306c08f83010f1e448c0df83c306b60ff426e831b10a106fe1d883270cc2058c46985e12add06f61138625165906ee3d581a18f761662078c231001603c4a8281ff135503c6118800b06ba0684118939d22ce457c22285d329824f4c1b580f10f8a17cc23f830e80f71bfc27584b92cf201ec24e848a834f4f6c3c3886c8347306c370417f89e200e20a0c60526a50446384871302e9036e118812c8117069c38b871d27820504088817f01161ffc06d958d033a00a476f80b717aa1e8463b861f189506763e7923d020a0ce407240dba78205fc0d3814101b604b42af939d0be5036eadd808b0ffe069c2e98527088a573a045c35d0116062c3e78ced06021012045d3c102fe069c0a0812d02221fec38b871d0e461c341ae87cf073a0a8c04580db03764e740de85f303464f040bf81a7028204b438e87cf033a140a0ded3730bae4b4a0ddc7170e1a0d741ce87cf01164f0408887fb034e06ec202825f083e0ea429241bba78205fc0d3814102221fec4f981bb00aa199a0ddd23d0b82323202ac0550129069e1ae81a1821e078c9ab8398833f0d743c88408833b0b1415d81a68337027424885a8831f1f3c1a282c7007105061ae80d10f9e04cc34b867700ce55e420485a5091904460bf80d102220f843fb81410e3a5a4a0a0c17f02220f843ff81890ff2063c0a0419381a21c74891418f8abe05520a0c11107c21ffc0a0835d072e05fc0c782570e1a0f3c556418f8e3a062404287cf0e2e2ab409685030a1e0b14969411182fe0444347964083031a8446341118222496c3c687cf04d9044636f87f902fe0d743e787f703020444489851b21fa102412885cd025906061ed87f70dbe1fe40bf87ff0302043c085812d02de063c9ce85f6831f1fe4ac689070782193a0c0c17f0d8a59020bfc17f24b60d740bf8399032631c20bfc18d18e21e3c3e7813882f70634096414b87ae0f6403a40f38b7e010a027c363036900a657c804f00522bd43fb819e8053013c57c802915ee17fc3fb8b028053)) (q (ReplayFast.packedGroup 6 0xbc052879d012a199c304802325ca1be40c0800b01a21b5c3e484ed0112025400580d10dae1f9c00a802f014a1e74333860900464b94061818100021f2412f8677011202540058001002a008c3e487530e8a0ddc1ab85f3183606f410882130116140c191809f277d025631e8023048a00a2017c095015e0224005802f012a0004052801500461f245b18c5b026619dc0b38bff188215b42bc82b3082a33043ae86450872185cb0685c72c2e22fc061863f183d02be01180c718b500be017809589be0292000c0a50002137c011818101120254011800118b600545b18415014a310466080af0cae13f2057c231187602943ce86d7002a059c3cd966d015e5a1204ac0890462002c04a800117fd02be37c80c3011208c400580d100461f2408e84ed26da2e0c3f283808003029400080890462002c04a879d0cce008c2d94001814a02cc052879d2cda029432e8023030208c461d80e3014a02241188015004602dc990800b01722d145c48001015e30d46608ecc8173022400a80230ade4c843be8231001607cc0cb8001023a30d49b68cc1070102de052877d011230ec118879d002a008c05b856f0cba59b461a8609005e038c29880b92d222eac49787332732120c61240b9811208c4005809501a2005401187c9093e488c1ac82b106b608141908248816f0294059c79d0bfe199a04ac0950111029605287f90fea31da052c7f918c2008c2ff8c56812b109c078406f9496180453c4027804e189c037408d8d02450a044c7f51506008c53b85ff14f101ee0708516802b1fe400a404f8a8e0bfa020c5a5132e046a017c0230301005600a866700461fd40c0402b842600a200ac01500f60054020802f0046013c00a802f0e7e00ac11887470112094c0148cab005e1cfc11887530f9201cc03481f481131f2419d402b885200543f2802b0462008c07b8fac805f1fd4017407daade06cc0928cb6805f00540178579011201f402040898f92022203ec015001600bc2bc802d006600d401187c90f3604740b2837302b24b0493a94f71ade2d1c10c81b52266042418a402f802a00bc03dc0b30b8900be00a802f00fa01ec04680230be600ac118824d20110236011802f00fa115c3fc8667036e1f2437d8347056e005401582310dca081c1f8916101aa09ec19786e301c21034aa0943109ed01ee017807d002a01ea044c76d0f1a058a03ec2bb0cb101ee3e4807d05c201ea03ec023036d01ee01582310046054c07b8714805f1b9401187c9036a06cc1868429012e1c3c42840158dca1f2400a802f02ea0af415c842e805f10ac28487c9000219dc3cd807b0bb202ec3878b1c802b1e6c2848023005e1f2421580150bb211e2017c4e70be5005601b802f002901ee1af84a48047008c03d80f314f1008e03e80b30046297c53882350c0629d203ec7f5004601ec005823504a901ee3fc8667005202cc01186070c16308c11a8bb480db182c526406b9372187202ac20102ea03e416182bf037101060598a5e805702cc5034023812a1f9404a802309d600ac020944919da047c03f87e10df203e41d9808b24f255ea020c6a9008200ac60d802304621fd40c3814503162e4c345874500aa016e00e802880ab115c1e1831f04f618ea020c02b030e0522015c7f90056025401185cf0fba1be4033822880571fe40208095004608c401580550df21f24286805b04a613ac36b817500d60b040ce808d005101ae3fa8095004608c401580410e3a1f7402a86f90f92143402d82530bc202cc5e08a0709ba09340a782731189016e01182310fea13ac169869b049a115c462405589d61be43e486d702ea15942b18095004608c42f8808b0a3a0d4412f80a302961b4a020c6670046292c020860714e90106059823514bd00ae04a84eb0f9200ac2ba90a70fc21f7437c9171061a126c1b9402b80461fd405980411956016c035805515f200ac5f1861f17a500ae04a8023046232ac129809d0bc21f240be8747005501ae02d80b324b6297a02dc0950166008c0208cab0cce015452f8b8704621fd427587c90fc21be48b8835b02ea0dd41ce823d013e4d6c0dc84c90bc2052c08d80d700b2296c05e8a8280ab008c1188bb88083008c11884eb0082199c02a8041004608c405987c914be292c3888b8707b20ebc05b405580aa1512020c0a500461fd404a80b324b6297c020845708de178435440418f1e1db411887c90082054c07f870b1189010602d846e805711d41cc4023804602cc04a85c50f9212ec2be857b00fa00ac3f283db0f1e0d6c06887c925d605842cc890707861b74340825a8057025405985c50f92008c25d85e10af60f6c3c785f109d61b9421591ab00da0584020848b01720222011c0950fca09ac035821b012a199c05985c501a2074c2f884eb0f9200ac3f086f909fe05d4210823506b6173c5a082270bc206a40d2834b13fe09c401182590dde115422f90f1022a125c0a58075272a056c16e83bd041603ba015c26b00d6086c05980950b8a13ac3e487e10df20d6c0ba82410046587c1a9807b0ac62de42bd80dc804709ac05985c513d2008c017823d04864e3c1ce402384d600ac27584ff0df202cc2e280d90d32151410885630046068a120c0950fc21fd437c80b30b8a199c2f891ab06ce096434c845f09d20902135c0b30e561712035c06b0166) (q (ReplayFast.packedGroup 6 0x6000824681ff00040e140fd8002071207cc00102e503de0008a9681e7000437640538002014a078c0010b5903be00082a480c3000403040cf8002033a071c00112ad038600083c08133000404c40dd800223ea06dc00125390366000831081af00043c540d5800226b2065c0010985031e0008b428187000463940bd8002101a05dc00116dd02e60008bd080c7000403140a98002223204fc0010d55024e00086f2811f0004219408980022a02036c0010be901460008434803f00042fb401780021de2003c7b30f5a1f3403a8017003e0fd41b88475075200a4118800107ee10dc0fa80070bf20b443f782d300d5001e2f5962309e2001c073401f80021f3403a80170f661eb435d84410aea13041fd83f905e60144ac085e5051210dc01480190476007c20682310111007e00f806c80eb0004218801680e70004218406d867e5b32018cb770e162c4200bc7cd0f6601d41ef80170e1e1c6403680730af60e0c13980650f9a13bc0ba8037006202a488382171ca6125c8b840738f7601b448880170e321c3c1ef87f70f9a01cc3528475011e05d42ef91070259023e3fb801700da01cc3e686a508ea15f401c8455057e31ecaf0809302060852039c7190e1e1f3401684f1005e05d422a82c3013e31ec10a406d800201b400b87190e1e01d43fb87b30f762d340398af9011e0a943b840a989b20d24164406d8002005c38c870f0fee1ecc3dd81d3169a01cc04782a500da1fdc387871903a62d343e6802f01260e9435280a909de0dd2054c1d3169a2e52049c7cd0f661eec23a81d70bc204b2047c36300ca428c202857b0b1501ce5a687cd074209cc0eb812d0bbe17840ba8671099d005e00080750fee1ecc3dd87b917de02ec15280a9002e023c03983a70742115c0eb86fb07e60cbc10f80b880e71eec3d987f701761eb4039855b00d901ce3e680732322054c0f483c7074a15da047c029002f000405487bb0f661fdc03a87b917de02ec15283df0f9a176c3d681d30016244405e804309ae29d49ab8c3b01d2041c08080930b7216f400b83a907424d349248522802f2fbc8c88a5b00964144833906b1d6e3c3414a808f002d024e7af90731d7a3ef478881190126205c7cd88ab07520eb40e0815d14b502f600087bb0f661fdc03a87b917de02ec15287bb12221dc402140a980021eec3d987f700ea1ee45f780bb054a02a4005891114f21dc453a8a7903fa15040a040a98f761ecc3fb80750f722fbc05d87ad00021f3414482a524da06c41188993013a2ff40548b110ee226a42f085af0c3902ee1b1806500ce58d420485e101b502a60008a7909861dc203ac00100ea1c8c3fb87cd0f5a1ecc3dd87b907ba152408581050aca02ec2bb8911276215d403383a307420a94907832b2212054c327864b015102ee03a8549021e0f7c1ee86df0fee1eec05cc12d010700042fc40758f5a1fdc3dd84c527621eec04180870ace000411b815480db01b40f381f11f4101b67fc81db1f71011e0e9806c807f002400ac0010ff500361d4958d170d002616583db0012095c01f8b87084a0b8c17a82e9008e05ac03a84bb001a00543fb80b8802b12ec1ed878f01a24e140ca80150f7e044405b94d08173115c16a80b713890036004804706b6056c44d844f0fee003203ac00107b61e743e685f51c0e37dc69180f507a5011e00483db007e2e1c17482f505c6109412b89990f1e1b6c06880470f7e1b1400083db0f1e03443df868d0fee064c03a87cd0bea138c6af8d231c8638f42ab81311c5501d6000868d07b6034425d8111016e17d42718074816f119c2be817e80eb119c3c7857f09e606542328540808f000400483db007e2e1c17482f504ae09743c786db06b6034431a85d10d8a08dc26684d105be07ac3fb8bcf18aa011c35a86fb0df217e400a828111c60aa42f5860e808f1e3c9dd83c3008e0a6419381ea807f000400483930fee095c12e83db0f1e1b6c1ad80d118360f0c03a8283007e1b043e68083069e432c17f85f50cea04b203ac001031a004c3df85f90bea0cdc621403f86b61e3c1ed8c1b078600241c9825704ba1b6c06882830d8a01d435a86c1224602dc0f5849319bd004e0c4817a801300041ed878f06b603441cd80b903261efc38f86830d1a0024a639249006a1b043e696cd028a17d403f8012801302e41ed878f01a21efc384868f0d061c7c0c9822506b60e6c36d8c1b078643c4b668009097609b40cc817500fe2b6ca6840098002306c3e685f5166e38d46fb8dd11c7a19b46ce8e431af600fc07e800881730f6c1ad839b0f1e063418184930172051460d80ca81730f6c1ad839b031a1e3c09c86b50db607ac2e8400d86b61e3c1ed83c313321b6c068836d04ba02bc14c8c430dea124c89180b7170e0fac17182e908ae55040e9952d27ba00341ea817504061694108400d80021f342fa8df71b72381c0068d7a816f131c9c040b38002105a057c3652c55029647b926b003902560008436811316d467740239dfa02240da802319de16d40e481cb1dae27dc72840239836008a044cefd03ba3bbc60d8ba2800b2154002402f8e1e1c641864023994624d200dc00117e210646264015824e569a000c7f50112025400580d1005e0004052879d0dae008c3e486670c124b940c086f9002a059c24c84ed04221f9400d40158112) (ReplayFast.packedGroup 6 0x48a04dc48901ba3f9474680f518fe0e9c5988fd319aa0a1404d87f728a6114493c409b88ae0c1419e809b1019015e02f800101ba01cc04281b5015a00a40518b9509122dc40f08fe51d1a03d479a816d01562c442f1881310aa083c05f845700ae0c140ba86d504ce0abc1a040bf887204f436386d504ce114459880c68147017c04281b5000201cc0568b11019a494405180bf0182134c04140c1876a446c22b40bf80be021442a802e8157017c04281b5000201cc0568b110bc657b442a80ab024a115405f86db027a133a05fc08500be57b422a80732d9102ae02f8085036a000403980ad1622178c06e95ed102621540148b9509120be4aaa80ab08ae12a43ca80c4815b512402f4079843a1834305807906122e42055c6db045601ec5fe4031836a215439e87450bc200c202fc073017e03bc042802900be36340ed8dac80bf02fc042802901de0244458805f000202b411580aa80bf02fc000805f010a02fc45880ef005201cc04840bf8522000205dc02904560aa400c8252815b0004042802901221624458822b04a50266014808b984e188463240018092022c00084392bde02ea045ca6914be021404484130eca01241aa8029150629fc21f8654810b430c00a800b009100968558025170a020a038c7950261018e0d586f90d0a01c406d405d87ee008a02cc059061606fc3328ef880b755bc1324055884a0472029c3db032501362e28a06807700ec7fc81f91de900f638181a68077079c91f4027925a0fa440c401980c61d2c0e9822b010613d4036857d01ee009c00e958d2b4e0c4c00c80bf03e2079c78f803b0202182c303850f182e3e9413e80c08077563478f806d0afa569c05f8169030a1d143a9874b0e7a30dc333805d026e1efc7d285a30c9a03041cd859117a5009e0e9808300c61d2c03684e5026a15f43a2873d0076009c01e81750fde115a01ec455011d00ee04186e7011d006e11580910036094a013c32900a9006e60d8333004e016c00d8103063205e406f808528f5006e115840d004e0ccc01e80ff044e00ec07c804d01662c7c58e82f901060e1c11084570b26014c00d404d8d5201b2013c03d081a08ac04e811f132e06c42f185e1004e323424880e1058211a409584030912022c07c4027813a047c0d8949f066600ec206822b004e013402c809902de07dc0674099813a047c20681210361013604e811f03621034026953b2b1e03ca026c09d023e103404c81b0804f027408f802725f2037a013c33304561224527840d013a047c0d8816f07fa00f44cb85e1293e00ec0268c1b060a56c419280cf01aa087401380150f3a25542558279159a405c11f9264807b0ccc206822b16662fa404e811f007206c40a1848902de00f4a4f8b0d01a900f6199840d04562ccc04e811f17d200e40d882c5029900ee199840d183608ac01e809d023e06c401d8e6d293e39dc3138af903ce39d4244809982de035201dc22b183600f44aa81cb183608ac01e8f8b293e3e2404e811f0366178c01d81b104f202646468481092203840cd82c105b614a45b48f85153e3e0c28984b3182a04ec0f680ad114e04fc4004099807a072c7c5949f1f123e1c3128667293e3e243128af9013a047c0d880992aca49e4ad88238827f08ac01e840d028a1cd409f8a1707de072c7384145a036072c73782931ce104fe04e81b3036245f4244953b054213ac0a1831d2b1e04fc13041418bc6007c0db850b2bd501ae03589b681e306440788236827f0b7417b816e822b1dbc344811482631e3c00a4127811e0a9c04a405180a2275a08ec2bb0f9e19dc0cf82570bb1046ea9d816e823311141b440a9815229d2078c7bb2935008e0e9823101e201b408c8023260e14ba011c1d30462008a08cc06d03a629e4011c003004607bc0e340f181261aec2238238815302a453c90c30c0e292a069c6db0e2e02d2062c6db0f96093c09e40a9802a01263c78a690fee02a4059808f0092296c08d85a71212461c493811901110126054808f01661fdc3ce8a69240e02240788a5f018a012453c8a53150629f415986d10c1a1ba43938a4b087215a466140c58eca29a41aa80b3066a034c491892111d621ac43d894314a629ec53e82b307ce08bc12580c50ce60b5a08dca5f01e3496c207925b07b6193c0878761027208d409840a9811229e43fb8a69023603c4054803f046a055a08dc7f7023601cc01f823500da29e403983db0042064c068842d0d062c341ed835b01a208c4b0d96550532267441782228237049c53c87f714d2046c3d7871d0e121edc38f811d007e496c11a806d163604c4111411d8db629e452f811d14b60adcaaa869f05f6292c118839f0c1a0dec58d82ed1b5a077a08dc6db0fee29a409f8a5f02361f3408e8a5b0df60d1c15b847a823729a43fb813f024e297c3b28a7906fe1f5c306891b1496046c34f8a5a827f00fcb20835b046a0684098c06d1c29049e4cc80730d12193c093813f09965552093ca5f0fee29a452d811d8b4e1daa08dc2b5087a1bc43f5408d8ede023208cd0a525de2952083c10724d6102a08ac0070f7d043e3b786892245042eb2082908213158494b40ffa93e03fa083c2c12531011e0238a78820b324c323410199c62c3a05ac08f01661dc203ac7cd0d261722003c3db00ea001c08084450169040603a87b300c9)))) (q (q (ReplayFast.packedGroup 6 0x1f3425d8018800f00b400285e10f9a001c0118018800f001c00b802d000a178401587cd003212ec00c8005005e00a43e680950196009401d80a5045654ec55d40258f9a0ffc158806a800f00b400285e1005600cc0338019000a06bc3e6878d02fa5124003802524d5001e02087cd000a06bc3c6817d000e06b401784e509ea152cae593b10466247c0a3950927aa020407480650f5e1dbc09380cb12022fbc13481710ee231bc49f890b234900ce272838f00cd00b6007800b0056005c3e6854b002a001c0198685006e010c01680ff006900de2df800e8067003c0058235002e0054003800f001600ac27287cd0a9600cc07f86a3006b076436c84e50d1604d437080c3011e14844cc94088067010c00a8007001e002c3e6802d07fe06ac088938701ad00b601f80b48057003c27280170f9a00ac1188c3b001627ac0168015000e00cc0ff868b01ae1b841cd8745270e04542888110806700540038c3b13d6003c118800b27ca1a14019808f07320e543a38114806708c4007803f001500b611884e526da00b401a8033091500ae2a5802b122208c2015c02b0c6a48a2015c0f10aea003c2728231212a06a400581fb01fe1b4cb36930b006e1e342d88cd7028d009e0fb86fc801f022453c800f041a00aa007c00f14ea00ac013800f0152018c015861b14e1009e3088a76801f00ac3f48015001e29dc53c802b009224c4106400f801e04cc037400f805613ec015804914fe1df43f48a6914e61854538849914b6012cb62800f004e0df2015ca83002e29dc53c86f70c0259dc014402389760002006c00d015e0e5a00fc1b50009006600a8017802e430c00240178dee422412880170fee199c00f86f7013e1f2c3ca90c30002034c00c401f84a2560400f87f70cce005c37b87cb161a1fb438b830d00461134359800106be03442e485e5091a031411e80b906ad008e5868717005201ec675401f803e1fdc33380170dee1f2c10481250c8256341d492fd010e01fcaf79159076a49e40119581161a1c7438b866b061a00ac2b584d308aa0f8c077805080471bdc1dc87cb0bc211e401e401f8dee08d401e401981a2106a00bc7f70b9e15d437b8793002e1af401e40178f961fdc2e787930dee5a9400c82d9003e008c01c92b3005215d4960949b0bce04f404f949f0daa1b6c00b826902a203bcaf7806900ed00e62e785750072020c2f3403987ee015c2e740238fee024c2e7401f8dee006416c87f70b9e5a94226808300bd006637b87f70b9e5a941ff8066800b0064036801f000a006c1188c1b00520aa411581e4803f006453c80290c0229da00ec023005100163e58019036e00743e5801900522ae42af8004803b1f2c35f86b50f9e006c00c882f14f21a546ca89c5036e163c2948c870a7e167c6cc804f1b02032427a8005803e001200dc019005208c40368c92803301542f7857d0aea00640b495a70036006402a85ef0afa15d40b481850f9a306c1188753026a00040548b87161202ec04780d901860b8c0538038803706142f787cd0ce2016404d401980321aa4118802900ba007200cc055046200a40fa85ef0aea17ac3e680a90032006a02cc111270d015602d80590aea0154ae581cf0029016602a823100b6016427586b70d5e04d43e68029003a07d41158c2901420c94039806100fa112c00a8c550956177c586810480fb13c436186af0002023c17e957d072602dc097407381221aa497480b280cf08d4000405b846213ac02a8093005207d4865923a80b313ac91e805a80ab016460d84e500ce000411a816901524ee403f8adb00a9019e27884eb09ca4c2407382310052020c0f2405b89ca00a455691e103ea024c0b480598252035a02ac0830551013e0c194b8808f08749f740418f62019a017c23101361fdc01482bb0f9e00bc21283f70082013c39182ef067e1c3c0a08047090e2b840928cee809f00bc1fb80412326026c3fb802903aa0154027870d0df201ac01080990c1a182c02c8b90809f0aec3e781cd009d01560178041084a026c3fb86db05761f3c02a870d091a0c340a08047090e2714010878d00f9011e014804700d6100413a405581361fdc02786b70e121be40db806b232a00843c6808327620ab40a3404f87f21b6c04d87cf061a05dcaa087af0f5212ac14485e5036501061fb83f9084a1b6c04d82bb0f9e067411580730d6e0104072953b24d6020407596cd090e016a020c3470946451c075839e805f1f3c017822b2aaa046a017c09b0fee1b6c01482bb00820494017803b07fa013c243806b0aee05c40af87b1241e044c04280372a220152042c02901361fdc020802f00760ff436d8125009e0aec243806b0aee1ec43e783c5091a01563b88098809f44dcabc818f036d01060148b95005f026c3fb86db00520aec3e7808500aa1c040b7804f078a00bc0204055812e026c02a8008810b021430680e31505026e9e08014810b03cc53c407385761f3c23e82d5020d010615d842521fa574c3e7956f0081017e3c9919500af15d435e8000807b4564000402bab0200f200ec01d00550006042823100be0214000807300ae037442a802900765a5c066822b023e045a02bc073010a017c42a80010052037402b854f04562e5202bc0ab00e60004042805f015a0374409802901462dc45ca81e10136015c35886b90646) (q (ReplayFast.packedGroup 4 0x2600180050012005e04d8003003206d2005c00300090026001800b000a00bc00480008017002c008c001000600bc002400b8006109411a801e80070044005835b01a2000c00b808f004a00ac229844f00e2005401f83db004210b4b2a80ed0d06088c2ca402b804a4e1407e402582ce430c01f401780064f9461d801100160d6c084844501360f6c6458b5d1136235c4a09107017a58c43fe8c4317dd000e00184450d0a04cc00587cf01a2005c07e878f07b60194327819518cd005e00190c30022002c00a8445084a1f3c1ad822c80070044005835b01a2023c07e83db001208d40b3842d2c365954621806d2ce6000c00b40118016004492d80fc8023002c861801102320052008c00b0022430c00a92eb07b603440128011218600ac07f818d19da147a015c0150022002c068878f07b64bac09c8025a246014c087802507b60d6c0048bc92c36310cb2a4025816a43d429e401180160d6c00886ad230200540dd8713021500460c481e3004a306c008402580160f6c0c480d100e200543e582828023002c0089107004a01c40574025801600441ad802508a6113c00a807107860a6462194fc804b01c487c4023800200a4002801f10aa047cb4b8c1b09761784675401b80da147a00bc2110035001e01680050bc21394003838f0002) (ReplayFast.packedGroup 3 0x56004800d012a0e2c047839303a2256400a400d8006001400b800304621e3c00681390f9a215400d400d8026306c006401386c60d6c000400d80161e3c00182310012215408f801302920b341b484bb120e08d4006810d0045004e08f88550f1e06d4ab7909b02920b343e2875b2c820f0c324808c8023000c0148013002209d458840138012000c014809d28be06cc07d8125004d00466518cea8013004400980030016215400484ba8027006400a40098006002c0178003046200640058009036a00c411a85e1002633b200cc0030016002401487952abe0004af68813036a011403a85e1013a08c46758c1b0061))) (q (ReplayFast.packedGroup 2 0x8c401480071eba3ff4023804c80230014006801324b600043fb800b0012032c001823100520044588959328be5b045ca94630259001600180048027003400180090026001600b80048027023c3e7809507b6007405c9385134e02c4087400d802600240018029001a025404783930716074400a805d2775) (q (ReplayFast.packedGroup 1 0xc11880290fee004404180072b5a32342af850700762e540db83ff02e2098c66a8bdd00f2022a003c01100da00140418009001a004c92d80cb0006) (ReplayFast.packedGroup 0 0x7800b00260034002925b0002426c3e780090196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36359 : (runProg 6 (evenMask 217) (s36359,get4 s36359 0) p36359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z7449 u46 46),(R u1 Z4 1)⟩,⟨Z736,(R Z4528 u112 112),Z736,Z736⟩,⟨Z1490,Z5533,Z1490,Z1490⟩,⟨(R u47 Z2405 47),Z6510,(R u47 Z2405 47),(R u47 Z2405 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3582,(R Z7808 u46 46),(R u68 Z169 68)⟩,⟨Z966,(R (R (R Z4836 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1750,(R (R Z5665 u106 106) u112 112),Z1750,Z1750⟩,⟨Z2694,Z6772,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z365 68),Z3830,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1127,(R (R Z4989 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1948 u46 46),Z5866,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),Z6961,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4118,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1314,(R (R Z5239 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2138,Z6236,Z2138,Z2138⟩,⟨(R u57 Z3002 57),Z7193,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3382,(R Z7484 u46 46),(R u65 Z22 65)⟩,⟨Z773,Z4604,Z773,Z773⟩,⟨Z1520,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1520,Z1520⟩,⟨(R u47 Z2421 47),Z6594,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨(R u53 Z2731 53),Z6801,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1167,(R Z5016 u106 106),Z1167,Z1167⟩,⟨Z1973,(R Z6014 u46 46),Z1973,Z1973⟩,⟨(R u120 Z2904 120),Z7058,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z621,(R Z4287 u112 112),Z621,Z621⟩,⟨(R u91 Z1368 91),Z5291,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2225,Z6294,Z2225,Z2225⟩,⟨Z3072,Z7297,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3445,Z7578,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1573,Z1573⟩,⟨Z2581,(R Z6674 u46 46),Z2581,Z2581⟩⟩,⟨⟨(R Z276 u78 78),Z3708,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1064 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R (R Z5771 u106 106) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6846,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z469,(R (R (R Z3998 u32 32) u78 78) u96 96),Z469,Z469⟩,⟨(R (R Z1207 u32 32) u56 56),Z5056,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2025 u111 111),(R Z6088 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2935 121),Z7080,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,(R (R Z4434 u32 32) u96 96),Z657,Z657⟩,⟨(R u91 Z1390 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2261,Z6358,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,(R Z7693 u46 46),(R u4 Z152 4)⟩,⟨Z911,(R (R Z4792 u78 78) u112 112),Z911,Z911⟩,⟨(R u65 Z1694 65),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩⟩,⟨⟨Z329,Z3762,Z329,Z329⟩,⟨Z1105,Z4946,Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5815,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),Z6907,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4069 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1271 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,Z6162,Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z7133 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4460 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1436,(R Z5401 u112 112),Z1436,Z1436⟩,⟨Z2328,Z6426,Z2328,Z2328⟩,⟨(R u128 Z3198 128),Z7421,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7457 u46 46),(R u1 Z9 1)⟩,⟨Z743,(R Z4558 u106 106),Z743,Z743⟩,⟨Z1498,(R Z5559 u112 112),Z1498,Z1498⟩,⟨(R u47 Z2409 47),Z6526,(R u47 Z2409 47),(R u47 Z2409 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3589,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z978 4),(R Z4843 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),(R Z5673 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2703 120),Z6781,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1135,Z5000,Z1135,Z1135⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6977,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4138 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1325,Z5250,Z1325,Z1325⟩,⟨Z2160,Z6250,Z2160,Z2160⟩,⟨(R u121 Z3026 121),Z7197,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z7504,(R u65 Z26 65)⟩,⟨(R Z783 u32 32),Z4618,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,(R (R Z5602 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u47 Z2463 47),(R Z6614 u46 46),(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨Z228,Z3644,Z228,Z228⟩,⟨(R u68 Z1015 68),(R (R Z4865 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R Z5737 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6814 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1175,Z5023,Z1175,Z1175⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z7063,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,(R (R Z4369 u32 32) u96 96),Z640,Z640⟩,⟨(R u91 Z1373 91),(R Z5297 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2237 u111 111),Z6306,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 Z3083 128),Z7301,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3470,Z7592,(R u68 (R u65 Z65 65) 68)⟩,⟨Z877,(R Z4737 u78 78),Z877,Z877⟩,⟨Z1593,(R (R Z5620 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2599,Z6716,Z2599,Z2599⟩⟩,⟨⟨Z301,Z3725,Z301,Z301⟩,⟨Z1070,(R Z4889 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R Z5787 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z6865 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4008 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u120 Z1215 120),Z5087,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2029 u111 111),Z6114,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7091 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z664,(R (R Z4440 u32 32) u96 96),Z664,Z664⟩,⟨Z1394,(R (R Z5375 u106 106) u112 112),Z1394,Z1394⟩,⟨Z2268,Z6374,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7388 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,(R Z7737 u46 46),(R u4 Z156 4)⟩,⟨Z916,(R (R (R Z4813 u32 32) u78 78) u96 96),Z916,Z916⟩,⟨Z1706,(R (R Z5640 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2660,Z6746,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1113,Z4970,Z1113,Z1113⟩,⟨(R u117 Z1909 117),(R Z5822 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6917,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,⟨(R u121 Z1279 121),Z5164,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),Z6182,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2955 57),(R Z7154 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,(R (R Z4465 u32 32) u96 96),Z716,Z716⟩,⟨Z1453,Z5416,Z1453,Z1453⟩,⟨(R Z2344 u111 111),Z6450,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z7468,(R u1 Z13 1)⟩,⟨(R Z753 u111 111),(R Z4586 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1506,(R (R Z5587 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u47 Z2413 47),Z6550,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3596,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),(R (R Z4849 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z5695,Z1787,Z1787⟩,⟨Z2716,Z6787,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1157,Z5004,Z1157,Z1157⟩,⟨Z1963,Z5982,Z1963,Z1963⟩,⟨(R u120 Z2895 120),Z6996,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4186,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1330,Z5267,Z1330,Z1330⟩,⟨(R u47 Z2194 47),Z6266,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3036 121),Z7238,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z7520,(R u65 Z30 65)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4650 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6634,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z249,Z3674,Z249,Z249⟩,⟨(R u53 Z1027 53),(R Z4870 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R (R Z5754 u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z6825 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1179,(R Z5029 u112 112),Z1179,Z1179⟩,⟨(R u47 Z1995 47),Z6054,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4421 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1378 91),Z5335,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2241 u111 111),Z6322,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u128 Z3090 128),(R Z7328 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,Z7643,(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,(R Z4752 u78 78),Z888,Z888⟩,⟨(R u91 Z1597 91),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2608,(R Z6727 u46 46),Z2608,Z2608⟩⟩,⟨⟨Z310,Z3732,Z310,Z310⟩,⟨Z1090,(R Z4903 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5795,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z6886,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,(R (R Z4024 u78 78) u112 112),Z515,Z515⟩,⟨(R Z1229 u96 96),(R (R Z5116 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨(R u121 Z2943 121),(R Z7114 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1418 u27 27),Z5382,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6388 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3158,Z7400,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3546,Z7749,(R u68 Z161 68)⟩,⟨(R Z941 u27 27),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1723,(R (R Z5645 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2668,Z6753,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1117,(R (R Z4980 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u117 Z1917 117),(R Z5838 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4084 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1294,(R Z5201 u112 112),Z1294,Z1294⟩,⟨(R u57 Z2089 57),Z6202,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2976 121),Z7173,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4478,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1472,(R (R Z5512 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨(R Z3263 u111 111),Z7434,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R Z7475 u46 46),(R u1 Z17 1)⟩,⟨(R Z757 u111 111),(R Z4596 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1510,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1510,Z1510⟩,⟨(R u47 Z2417 47),Z6570,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3613,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R Z4853 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5718 u112 112),Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6794,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1163,Z5010,Z1163,Z1163⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u128 (R u120 Z2900 120) 128),Z7042,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z602,(R (R Z4262 u32 32) u96 96),Z602,Z602⟩,⟨Z1337,(R Z5278 u112 112),Z1337,Z1337⟩,⟨Z2217,Z6276,Z2217,Z2217⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7251,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3427,(R Z7562 u46 46),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4672 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z257,Z3691,Z257,Z257⟩,⟨(R u117 Z1056 117),(R (R Z4876 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z5765 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6840,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z461,(R Z3974 u78 78),Z461,Z461⟩,⟨(R Z1203 u32 32),Z5042,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2013,Z6074,Z2013,Z2013⟩,⟨(R u121 Z2931 121),Z7074,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4428 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1386 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2247,(R Z6336 u46 46),Z2247,Z2247⟩,⟨(R u128 Z3096 128),Z7353,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3495,Z7673,(R u68 (R u65 Z118 65) 68)⟩,⟨Z897,(R Z4765 u78 78),Z897,Z897⟩,⟨(R u1 Z1663 1),(R (R Z5630 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6736,Z2623,Z2623⟩⟩,⟨⟨Z322,Z3739,Z322,Z322⟩,⟨Z1101,(R Z4927 u106 106),Z1101,Z1101⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6901,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z523,(R Z4042 u78 78),Z523,Z523⟩,⟨(R u57 Z1254 57),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u56 56),Z6149,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),Z7128,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z708,(R (R Z4450 u32 32) u96 96),Z708,Z708⟩,⟨(R u91 Z1423 91),Z5396,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6410,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7412,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3563,(R Z7764 u46 46),(R u68 Z165 68)⟩,⟨(R u91 Z952 91),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1734,(R (R Z5652 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2681,(R Z6760 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3800,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1123,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1123,Z1123⟩,⟨Z1937,(R Z5845 u112 112),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6940,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4094 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1305,(R (R Z5235 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2125 121),(R Z6218 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2998 u106 106),Z7188,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u47 Z725 47),Z4518,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1479,(R (R Z5516 u32 32) u96 96),Z1479,Z1479⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6486,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z7444,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7451,(R u1 Z5 1)⟩,⟨Z737,Z4550,Z737,Z737⟩,⟨Z1495,(R (R Z5544 u106 106) u112 112),Z1495,Z1495⟩,⟨(R u47 Z2406 47),Z6514,(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3583,Z7810,(R u68 Z170 68)⟩,⟨Z970,(R (R (R Z4837 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨(R Z1760 u106 106),(R Z5666 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2697 120),Z6773,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1128,(R (R Z4990 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1949 u46 46),Z5954,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),Z6972,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4120,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1316,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2151,Z6238,Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z7194,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3384,Z7499,(R u65 Z23 65)⟩,⟨(R Z779 u32 32),Z4610,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1526 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2423 47),Z6602,(R u47 Z2423 47),(R u47 Z2423 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3639,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,(R Z5725 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2732 53),(R Z6802 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1169,(R Z5018 u106 106),Z1169,Z1169⟩,⟨Z1974,(R Z6016 u46 46),Z1974,Z1974⟩,⟨(R u128 (R u120 Z2905 120) 128),Z7059,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z637,Z4291,Z637,Z637⟩,⟨(R u91 Z1369 91),(R Z5293 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2230,Z6298,Z2230,Z2230⟩,⟨(R Z3073 u64 64),Z7298,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3446,Z7586,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),Z4726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u91 Z1590 91),(R (R Z5617 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z6676 u46 46),Z2582,Z2582⟩⟩,⟨⟨(R Z279 u78 78),Z3710,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z4886 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R (R Z5773 u106 106) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z6852 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5060 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2026,Z6094,Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z7083,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z658,(R (R Z4436 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1391 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2264,Z6362,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7373 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,(R Z7728 u46 46),(R u4 Z153 4)⟩,⟨Z913,(R Z4793 u78 78),Z913,Z913⟩,⟨(R u65 Z1698 65),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6742,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3763,Z330,Z330⟩,⟨Z1107,(R (R Z4966 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z6912,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z532,(R (R Z4070 u32 32) u96 96),Z532,Z532⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5126 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2062 120),Z6170,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2952 57),Z7135,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,(R (R Z4461 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1446 u96 96),(R Z5402 u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2330,Z6430,Z2330,Z2330⟩,⟨(R u128 Z3199 128),Z7423,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7461,(R u1 Z10 1)⟩,⟨Z745,(R (R Z4561 u106 106) u112 112),Z745,Z745⟩,⟨Z1499,(R Z5569 u112 112),Z1499,Z1499⟩,⟨(R u47 Z2410 47),Z6538,(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3591,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z980 4),(R Z4844 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1764 u106 106),Z5677,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2704 120),Z6782,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1137,Z5001,Z1137,Z1137⟩,⟨Z1955,Z5970,Z1955,Z1955⟩,⟨(R u120 Z2891 120),Z6982,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4142,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1326,Z5259,Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z6254,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3027 121),(R Z7198 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z7507,(R u65 Z27 65)⟩,⟨(R Z784 u32 32),(R Z4622 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1544,(R (R Z5603 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2472,(R Z6616 u46 46),Z2472,Z2472⟩⟩,⟨⟨Z242,Z3645,Z242,Z242⟩,⟨(R u68 Z1016 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,Z5740,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6819,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1176,Z5026,Z1176,Z1176⟩,⟨(R u47 Z1982 47),Z6042,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2920 57),(R Z7064 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z641,(R (R Z4370 u32 32) u96 96),Z641,Z641⟩,⟨(R u91 Z1374 91),Z5311,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2238 u111 111),Z6310,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 Z3084 128),Z7302,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,(R Z7593 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z882,(R (R (R Z4738 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1594,(R (R Z5622 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2601,Z6719,Z2601,Z2601⟩⟩,⟨⟨Z302,Z3726,Z302,Z302⟩,⟨Z1076,(R Z4891 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R Z5789 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z6870 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4011 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u120 Z1218 120),(R (R Z5102 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z7097,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,(R (R (R Z4441 u32 32) u96 96) u112 112),Z666,Z666⟩,⟨Z1410,(R Z5376 u106 106),Z1410,Z1410⟩,⟨Z2276,Z6378,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7393 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,Z7739,(R u4 Z157 4)⟩,⟨Z917,(R (R Z4819 u78 78) u112 112),Z917,Z917⟩,⟨Z1712,(R (R Z5641 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2661,Z6748,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z335 4),Z3780,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1114,(R Z4972 u112 112),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z5825,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z6922,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,⟨(R u121 Z1280 121),Z5171,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),Z6186,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2956 57),(R Z7159 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z717,(R (R Z4466 u32 32) u96 96),Z717,Z717⟩,⟨Z1469,(R (R Z5509 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2345 u111 111),Z6454,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3233 u64 64),Z7429,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R Z7470 u46 46),(R u1 Z14 1)⟩,⟨(R Z754 u111 111),Z4590,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1507,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨(R u47 Z2414 47),(R Z6554 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3599,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z987 4),(R Z4850 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R Z5708 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6788,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨Z1158,(R Z5005 u112 112),Z1158,Z1158⟩,⟨Z1964,Z5986,Z1964,Z1964⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6997 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4202 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1331,(R (R Z5270 u106 106) u112 112),Z1331,Z1331⟩,⟨(R u47 Z2196 47),Z6270,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3037 121),Z7243,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,Z7522,(R u65 Z31 65)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4651 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z250,Z3675,Z250,Z250⟩,⟨(R u53 Z1032 53),(R Z4871 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z5755 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6829,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z446,Z3885,Z446,Z446⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨Z2004,Z6058,Z2004,Z2004⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4422 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1379 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R u128 Z3091 128),Z7333,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z7646,(R u68 (R u65 Z115 65) 68)⟩,⟨Z890,(R (R (R Z4755 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨(R u91 Z1598 91),(R (R Z5626 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2609,Z6732,Z2609,Z2609⟩⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,⟨Z1093,(R (R Z4908 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1863 68),(R Z5796 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z6891,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4027 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1235,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2045,Z6138,Z2045,Z2045⟩,⟨(R u121 Z2944 121),Z7118,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,(R (R Z4445 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5383 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6394,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7401,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3547,Z7754,(R u68 Z162 68)⟩,⟨(R Z942 u27 27),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1724,(R (R Z5646 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2669,Z6754,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1118,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1118,Z1118⟩,⟨Z1919,(R Z5840 u112 112),Z1919,Z1919⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4086,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1299,Z5207,Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z7178,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z722,(R Z4486 u112 112),Z722,Z722⟩,⟨Z1473,(R (R Z5513 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6474,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u128 Z3291 128),Z7439,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7477,(R u1 Z18 1)⟩,⟨Z758,Z4598,Z758,Z758⟩,⟨Z1517,(R (R Z5595 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u47 Z2418 47),Z6578,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3620,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R Z4854 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,Z5719,Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z6795,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1164,Z5011,Z1164,Z1164⟩,⟨Z1970,Z6002,Z1970,Z1970⟩,⟨(R u120 Z2901 120),Z7043,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z603,(R Z4275 u106 106),Z603,Z603⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨Z2219,(R Z6278 u46 46),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7252,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3428,Z7567,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1567,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z264,Z3692,Z264,Z264⟩,⟨(R u117 Z1058 117),(R Z4877 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z5767 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6842,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z462,(R Z3987 u78 78),Z462,Z462⟩,⟨(R (R Z1204 u32 32) u56 56),Z5046,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2016,Z6078,Z2016,Z2016⟩,⟨(R u121 Z2932 121),Z7076,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z653,(R (R (R Z4430 u32 32) u96 96) u106 106),Z653,Z653⟩,⟨(R u91 Z1387 91),(R (R Z5344 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R u128 Z3097 128),Z7356,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3496,Z7689,(R u4 Z143 4)⟩,⟨Z899,(R (R (R Z4771 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R u1 Z1668 1),(R (R Z5631 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2634,Z6737,Z2634,Z2634⟩⟩,⟨⟨Z323,Z3741,Z323,Z323⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨(R u53 Z1874 53),Z5804,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6902,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4046 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5121 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2056 u56 56),Z6150,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2948 57),Z7129,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4457 u32 32) u96 96),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u91 Z1424 91),(R Z5397 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨(R Z3183 u46 46),Z7413,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,Z7782,(R u68 Z166 68)⟩,⟨(R u91 Z954 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R Z2691 u56 56),Z6764,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z352 4),Z3801,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1124,(R (R Z4985 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1945 u46 46),(R Z5846 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6941,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4096 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,(R (R Z5236 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2126 121),(R Z6220 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,Z7189,Z2999,Z2999⟩⟩,⟨⟨Z732,Z4520,Z732,Z732⟩,⟨Z1481,(R (R Z5518 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u47 Z2402 47),Z6494,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7445,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,Z7455,(R u1 Z7 1)⟩,⟨Z739,Z4552,Z739,Z739⟩,⟨Z1496,Z5553,Z1496,Z1496⟩,⟨(R u47 Z2407 47),(R Z6518 u46 46),(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3585,(R Z7833 u46 46),(R u68 Z171 68)⟩,⟨(R u4 Z973 4),(R (R Z4839 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,(R Z5667 u106 106),Z1761,Z1761⟩,⟨(R u120 Z2698 120),Z6774,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3835,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1129,Z4996,Z1129,Z1129⟩,⟨(R Z1950 u46 46),Z5958,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),Z6973,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4127,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1319,(R (R Z5241 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2157 u46 46),Z6242,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3011 57),Z7195,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3385,Z7501,(R u65 Z24 65)⟩,⟨Z780,Z4612,Z780,Z780⟩,⟨Z1531,(R (R Z5600 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u47 Z2459 47),Z6606,(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3641,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z5731,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6808,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1172,Z5021,Z1172,Z1172⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨(R u120 Z2908 120),Z7061,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z638,Z4306,Z638,Z638⟩,⟨(R u91 Z1370 91),(R Z5295 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2235,Z6302,Z2235,Z2235⟩,⟨(R Z3074 u64 64),Z7299,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3456,Z7588,(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,Z4730,Z859,Z859⟩,⟨(R u91 Z1591 91),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z6682,Z2584,Z2584⟩⟩,⟨⟨(R Z280 u78 78),Z3712,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1067 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R Z5776 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z6856,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1209,Z5065,Z1209,Z1209⟩,⟨(R Z2027 u111 111),Z6106,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),Z7085,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,(R (R Z4437 u32 32) u96 96),Z660,Z660⟩,⟨(R u91 Z1392 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2266,Z6366,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7379 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,Z7733,(R u4 Z154 4)⟩,⟨Z914,(R Z4794 u78 78),Z914,Z914⟩,⟨(R u65 Z1700 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6743,Z2649,Z2649⟩⟩,⟨⟨Z332,Z3775,Z332,Z332⟩,⟨Z1108,Z4968,Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R Z5817 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),(R Z6913 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4071 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5157,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2066 120),Z6174,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2953 57),(R Z7141 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4462 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2339,(R Z6434 u46 46),Z2339,Z2339⟩,⟨(R u128 Z3200 128),Z7424,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R Z7464 u46 46),(R u1 Z11 1)⟩,⟨Z748,(R (R Z4563 u106 106) u112 112),Z748,Z748⟩,⟨Z1500,(R Z5570 u112 112),Z1500,Z1500⟩,⟨(R u47 Z2411 47),Z6542,(R u47 Z2411 47),(R u47 Z2411 47)⟩⟩,⟨⟨Z175,Z3593,Z175,Z175⟩,⟨(R u4 Z982 4),(R Z4846 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R u120 Z2709 120),Z6783,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1146,(R Z5002 u106 106),Z1146,Z1146⟩,⟨Z1959,Z5974,Z1959,Z1959⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6992,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4154,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1328,Z5260,Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z6256,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3028 121),Z7200,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7510,(R u65 Z28 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4624 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6622,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z243,Z3647,Z243,Z243⟩,⟨Z1018,(R Z4868 u78 78),Z1018,Z1018⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6823,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z5027,Z1177,Z1177⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z7068,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,(R (R Z4372 u32 32) u96 96),Z644,Z644⟩,⟨(R u91 Z1375 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,Z6312,Z2239,Z2239⟩,⟨(R u128 Z3085 128),(R Z7303 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7633,(R u4 (R u1 Z90 1) 4)⟩,⟨Z885,(R Z4740 u78 78),Z885,Z885⟩,⟨Z1595,(R (R Z5623 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2602,Z6725,Z2602,Z2602⟩⟩,⟨⟨Z303,Z3727,Z303,Z303⟩,⟨Z1087,(R Z4893 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1859 68),Z5790,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z6874 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z493,(R Z4016 u78 78),Z493,Z493⟩,⟨(R u120 Z1221 120),Z5114,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2032,Z6122,Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z7103 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,(R (R (R Z4442 u32 32) u96 96) u112 112),Z669,Z669⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5379 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2278,Z6382,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7398,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,(R Z7744 u46 46),(R u4 Z158 4)⟩,⟨Z924,(R Z4825 u78 78),Z924,Z924⟩,⟨Z1718,(R (R Z5642 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2665,Z6749,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3782,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1115,Z4974,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z5829,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z6923,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4080,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1288,Z5184,Z1288,Z1288⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u121 Z2973 121),(R Z7163 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4467 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1470,(R (R Z5510 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2346,Z6462,Z2346,Z2346⟩,⟨(R u128 Z3244 128),(R Z7430 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7472,(R u1 Z15 1)⟩,⟨(R Z755 u111 111),(R Z4593 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1508,(R (R Z5589 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u47 Z2415 47),(R Z6556 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3601,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R Z4851 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R (R Z5710 u106 106) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6789 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨Z1160,Z5006,Z1160,Z1160⟩,⟨Z1965,Z5990,Z1965,Z1965⟩,⟨(R u120 Z2897 120),Z7022,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z595,(R (R Z4204 u32 32) u96 96),Z595,Z595⟩,⟨Z1335,(R Z5271 u106 106),Z1335,Z1335⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7248,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,Z7526,(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4654 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6640 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3677,Z251,Z251⟩,⟨(R u53 Z1038 53),(R Z4873 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z5756 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z6835 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z447,Z3886,Z447,Z447⟩,⟨Z1181,(R Z5036 u112 112),Z1181,Z1181⟩,⟨Z2007,Z6062,Z2007,Z2007⟩,⟨(R u57 Z2929 57),Z7072,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4425 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1384 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,Z6330,Z2243,Z2243⟩,⟨Z3094,(R Z7339 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,Z7647,(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R (R Z4758 u78 78) u106 106),Z891,Z891⟩,⟨Z1599,(R (R Z5627 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2611,Z6733,Z2611,Z2611⟩⟩,⟨⟨Z316,Z3735,Z316,Z316⟩,⟨Z1097,(R (R Z4924 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u68 Z1864 68),(R Z5797 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6892,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4031 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u57 Z1242 57),(R (R Z5118 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6142,Z2052,Z2052⟩,⟨(R u121 Z2945 121),Z7123,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,(R (R Z4446 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1420 u32 32),Z5389,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),Z6402,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3180 u64 64),(R Z7407 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3548,(R Z7755 u46 46),(R u68 Z163 68)⟩,⟨(R u91 Z945 91),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1726,(R (R Z5650 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2670,Z6755,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1119,(R (R Z4982 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1924,(R Z5842 u112 112),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6936,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4088,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1300,(R (R Z5222 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2121 121),Z6210,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),Z7179,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z723 47),Z4510,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1474,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1474,Z1474⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6478 u46 46),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7440 u46 46),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z7479 u46 46),(R u65 Z20 65)⟩,⟨Z762,Z4600,Z762,Z762⟩,⟨Z1518,(R (R Z5596 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u47 Z2419 47),(R Z6586 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),(R Z4856 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z5720,Z1803,Z1803⟩,⟨(R u53 Z2727 53),Z6796,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1165,(R Z5012 u106 106),Z1165,Z1165⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7049 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z609,Z4278,Z609,Z609⟩,⟨Z1339,(R Z5285 u112 112),Z1339,Z1339⟩,⟨Z2223,(R Z6280 u46 46),Z2223,Z2223⟩,⟨Z3052,(R Z7253 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3430,Z7568,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨Z2560,(R Z6660 u46 46),Z2560,Z2560⟩⟩,⟨⟨Z270,Z3696,Z270,Z270⟩,⟨(R u117 Z1059 117),(R Z4882 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R (R Z5768 u106 106) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6843,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z464,(R Z3994 u78 78),Z464,Z464⟩,⟨(R Z1205 u56 56),Z5048,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2022,Z6082,Z2022,Z2022⟩,⟨(R u121 Z2933 121),Z7077,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,(R (R (R Z4432 u32 32) u96 96) u106 106),Z654,Z654⟩,⟨(R u91 Z1388 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3098,Z7357,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3498,Z7691,(R u4 Z144 4)⟩,⟨Z901,(R Z4772 u78 78),Z901,Z901⟩,⟨(R u65 Z1689 65),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6738,Z2635,Z2635⟩⟩,⟨⟨Z327,Z3754,Z327,Z327⟩,⟨Z1103,Z4932,Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5806,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),Z6904,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z526,Z4050,Z526,Z526⟩,⟨(R u121 Z1268 121),(R (R Z5122 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,(R Z6154 u46 46),Z2057,Z2057⟩,⟨(R u57 Z2949 57),Z7131,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z710,(R (R Z4458 u32 32) u96 96),Z710,Z710⟩,⟨(R u91 Z1429 91),(R Z5398 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2320 u46 46),Z6418,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3196 128),Z7418,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,Z7803,(R u68 Z167 68)⟩,⟨(R u91 Z958 91),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨(R Z2692 u56 56),Z6769,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1125,(R (R Z4986 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1946 u46 46),(R Z5851 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6942 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4098,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1311,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1311,Z1311⟩,⟨(R u121 Z2128 121),Z6226,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),Z7191,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z733,Z4524,Z733,Z733⟩,⟨Z1485,(R (R Z5519 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u47 Z2403 47),Z6502,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3321,Z7447,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7456,(R u1 Z8 1)⟩,⟨Z742,(R Z4554 u106 106),Z742,Z742⟩,⟨Z1497,Z5558,Z1497,Z1497⟩,⟨(R u47 Z2408 47),(R Z6520 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3586,Z7835,(R u68 Z172 68)⟩,⟨(R u4 Z976 4),(R (R Z4842 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R Z5669 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2699 120),(R Z6775 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1134,Z4997,Z1134,Z1134⟩,⟨Z1952,Z5962,Z1952,Z1952⟩,⟨(R u117 Z2848 117),Z6976,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4137 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1322,(R (R Z5246 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2159 u46 46),Z6246,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3013 57),Z7196,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3386,Z7502,(R u65 Z25 65)⟩,⟨(R Z781 u32 32),Z4614,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1533,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1533,Z1533⟩,⟨(R u47 Z2461 47),Z6610,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨Z225,Z3642,Z225,Z225⟩,⟨(R u68 Z1013 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R Z5733 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6813,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1173,(R Z5022 u112 112),Z1173,Z1173⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨(R u57 Z2914 57),Z7062,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z639,Z4310,Z639,Z639⟩,⟨(R u91 Z1372 91),(R Z5296 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2236 u111 111),Z6304,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3075 u64 64),Z7300,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3469,Z7591,(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R Z4735 u78 78),Z864,Z864⟩,⟨(R u91 Z1592 91),(R (R Z5619 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6694 u46 46),Z2585,Z2585⟩⟩,⟨⟨Z281,Z3713,Z281,Z281⟩,⟨(R u117 Z1069 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5780 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z6859 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z490 u106 106),(R Z4003 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u120 Z1212 120),(R (R Z5075 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2028 u111 111),Z6110,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),Z7087,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z663,(R (R Z4438 u32 32) u96 96),Z663,Z663⟩,⟨(R u91 Z1393 91),(R Z5373 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7384 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7735,(R u4 Z155 4)⟩,⟨Z915,(R Z4796 u78 78),Z915,Z915⟩,⟨(R u65 Z1703 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6744 u46 46),Z2658,Z2658⟩⟩,⟨⟨Z333,Z3776,Z333,Z333⟩,⟨Z1110,(R Z4969 u106 106),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R Z5820 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6915,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4072 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5158 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u120 Z2068 120),Z6178,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2954 57),(R Z7148 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4464 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1450,Z5409,Z1450,Z1450⟩,⟨(R Z2342 u111 111),Z6442,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3209,Z7425,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7466,(R u1 Z12 1)⟩,⟨Z752,(R Z4579 u106 106),Z752,Z752⟩,⟨Z1505,Z5574,Z1505,Z1505⟩,⟨(R u47 Z2412 47),Z6546,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3594,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z4848 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R Z5692 u112 112),Z1782,Z1782⟩,⟨(R u120 Z2710 120),Z6784,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1151,Z5003,Z1151,Z1151⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6995,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4162 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1329,(R Z5261 u112 112),Z1329,Z1329⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7220,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7518 u46 46),(R u65 Z29 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z4646,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1548 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2507,Z6630,Z2507,Z2507⟩⟩,⟨⟨Z248,Z3651,Z248,Z248⟩,⟨Z1023,(R (R Z4869 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z5745,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6824,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1178,Z5028,Z1178,Z1178⟩,⟨(R u47 Z1986 47),Z6050,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2922 57),Z7069,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,Z4386,Z645,Z645⟩,⟨(R u91 Z1377 91),(R Z5333 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2240 u111 111),Z6318,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 Z3089 128),(R Z7316 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3475,Z7641,(R u4 (R u1 Z91 1) 4)⟩,⟨Z887,(R (R Z4744 u78 78) u112 112),Z887,Z887⟩,⟨(R u91 Z1596 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2607,Z6726,Z2607,Z2607⟩⟩,⟨⟨Z306,Z3729,Z306,Z306⟩,⟨Z1088,(R Z4895 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5794,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z6879 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4022 u78 78) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u120 Z1224 120),(R (R Z5115 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2035,Z6126,Z2035,Z2035⟩,⟨(R u121 Z2942 121),Z7108,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5381 u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6386 u46 46),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7399,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3545,Z7746,(R u68 Z160 68)⟩,⟨(R Z938 u27 27),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1720,(R (R Z5644 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2666,Z6752,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1116,(R (R Z4979 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z6928 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4082 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨(R u57 Z2086 57),Z6194,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2974 121),(R Z7168 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4468 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1471,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1471,Z1471⟩,⟨(R Z2347 u111 111),Z6466,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u128 Z3246 128),Z7432,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7474,(R u1 Z16 1)⟩,⟨(R Z756 u111 111),(R Z4594 u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1509,(R (R Z5590 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u47 Z2416 47),Z6562,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u65 Z206 65),Z3602,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R (R Z4852 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1792,Z5717,Z1792,Z1792⟩,⟨(R u53 Z2724 53),Z6791,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1161,Z5007,Z1161,Z1161⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u128 (R u120 Z2899 120) 128),Z7038,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z599,(R (R Z4261 u32 32) u96 96),Z599,Z599⟩,⟨Z1336,Z5277,Z1336,Z1336⟩,⟨(R u47 Z2207 47),Z6274,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3039 121),Z7250,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R Z7527 u46 46),(R u65 Z33 65)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4670 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6646,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z254,Z3689,Z254,Z254⟩,⟨(R u117 Z1053 117),(R Z4875 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R Z5760 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6839,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z459,(R (R Z3922 u32 32) u96 96),Z459,Z459⟩,⟨Z1182,(R Z5041 u112 112),Z1182,Z1182⟩,⟨Z2010,Z6070,Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z7073,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4426 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1385 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2245,(R Z6334 u46 46),Z2245,Z2245⟩,⟨(R u128 Z3095 128),(R Z7349 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3493,(R Z7648 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z895,(R Z4763 u78 78),Z895,Z895⟩,⟨(R Z1603 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z6734,Z2613,Z2613⟩⟩,⟨⟨Z317,Z3737,Z317,Z317⟩,⟨Z1098,Z4926,Z1098,Z1098⟩,⟨Z1865,(R Z5801 u112 112),Z1865,Z1865⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6897 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4039 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u57 Z1245 57),(R (R Z5119 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u56 56),Z6146,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2946,(R Z7124 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z707,(R (R Z4448 u32 32) u96 96),Z707,Z707⟩,⟨(R u91 Z1422 91),(R Z5390 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2293 u112 112),Z6406,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7411,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3550,(R Z7759 u46 46),(R u68 Z164 68)⟩,⟨(R u91 Z948 91),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1729,(R (R Z5651 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2675,Z6759,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z347 4),Z3799,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1121,(R (R Z4983 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1931,(R Z5844 u112 112),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6937,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4092,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7184 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4514 u106 106),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1476,(R (R Z5515 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6480 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z7442,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7481,(R u65 Z21 65)⟩,⟨Z771,Z4602,Z771,Z771⟩,⟨Z1519,(R (R Z5597 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u47 Z2420 47),(R Z6588 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3635,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R Z4858 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1166,(R (R Z5014 u106 106) u112 112),Z1166,Z1166⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R u128 (R u120 Z2903 120) 128),Z7053,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z615,(R Z4286 u112 112),Z615,Z615⟩,⟨Z1340,Z5289,Z1340,Z1340⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨Z3062,(R Z7261 u46 46),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3441,Z7576,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),Z4690,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1569,Z1569⟩,⟨Z2576,Z6666,Z2576,Z2576⟩⟩,⟨⟨(R Z275 u78 78),Z3707,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R (R Z5769 u106 106) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z6844 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z466,(R (R (R Z3997 u32 32) u78 78) u96 96),Z466,Z466⟩,⟨(R (R Z1206 u32 32) u56 56),Z5049,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2024 u111 111),(R Z6086 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7078 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z655,(R (R Z4433 u32 32) u96 96),Z655,Z655⟩,⟨(R u91 Z1389 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2254,Z6354,Z2254,Z2254⟩,⟨Z3102,(R Z7358 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3500,Z7692,(R u4 Z145 4)⟩,⟨Z908,(R (R (R Z4786 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u65 Z1692 65),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6739,Z2639,Z2639⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨Z1104,(R (R Z4939 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z5808,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z6906,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4058,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 Z1270 121),(R (R Z5124 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2059 120),(R Z6156 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2950 57),Z7132,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z711,(R (R Z4459 u32 32) u96 96),Z711,Z711⟩,⟨(R u91 Z1430 91),(R Z5400 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2326,Z6422,Z2326,Z2326⟩,⟨(R u128 Z3197 128),(R Z7419 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3581,Z7806,(R u68 Z168 68)⟩,⟨(R u91 Z961 91),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1744,(R Z5663 u106 106),Z1744,Z1744⟩,⟨(R u120 Z2693 120),Z6770,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1126,(R (R Z4988 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1947,(R Z5852 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2844 117),Z6944,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4114,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1313,(R (R Z5238 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2131 u106 106),Z6234,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),Z7192,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z734,(R Z4526 u112 112),Z734,Z734⟩,⟨Z1487,(R (R Z5520 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u47 Z2404 47),Z6506,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3323,Z7448,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36359 ok36359)
