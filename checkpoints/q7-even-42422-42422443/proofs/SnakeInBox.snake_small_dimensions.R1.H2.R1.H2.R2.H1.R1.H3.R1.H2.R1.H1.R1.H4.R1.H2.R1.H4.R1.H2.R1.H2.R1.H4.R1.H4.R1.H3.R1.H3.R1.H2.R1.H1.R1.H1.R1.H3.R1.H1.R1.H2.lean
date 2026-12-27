import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 95665028595758) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 140754333892628) (lf 14295802051) (lf 14295802051)) (node (lf 892971) (lf 6789194540624220913696) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 9372080996614564446262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 140749837197368) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 107763951239216) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 786439) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 126458467762266) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 8559955861018387841038) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2089087) (lf 127557845188696) (lf 2089087) (lf 2089087))) (node (node (lf 10805797005) (lf 100067101294636) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857240) (lf 1135023662652391508) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956382669815962) (lf 1153035863748902932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 139650057355316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 828747000475746330) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 108862389141536) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 11678048302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 102262098214970) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 999913473130086480) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007253) (lf 7674701319752812838968) (lf 2007253) (lf 2007253))) (node (node (lf 10256632912558071889926) (lf 17046757502) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 17046683760) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 7674638246268285353998) (lf 135804653084887) (lf 135804653084887)) (lf 9445881521099734106302)) (node (node (lf 10805797007) (lf 918828888426643500) (lf 10805797007) (lf 10805797007)) (node (lf 9224227824150620029098) (lf 1144034160576168026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943790294) (lf 1153009475603660822) (lf 139652943790294) (lf 139652943790294)) (lf 3457325))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 112162400469046) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 792723701014855716) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1153035864822644772) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 837769595174993974) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 119860458373196) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 7674512144379207122956) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 1153035866433257532) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959257) (lf 139647037456462) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 1144026463994642508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1153049057485979662) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 14966513807) (lf 100067235512366) (lf 14966513807) (lf 14966513807)) (node (lf 16980091067) (lf 138001460781118) (lf 16980091067) (lf 16980091067)) (node (lf 15906414757) (lf 104463671476246) (lf 15906414757) (lf 15906414757)) (lf 3359035))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 1035927976699084854) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 140754334040102) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 8560181054193896308774) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 13690830855) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 117661971955796) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308436063486623812) (lf 7674593209172499939340) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089211) (lf 1153043563551637572) (lf 2089211) (lf 2089211))) (node (node (lf 1270064574753816586) (lf 1144031962157006934) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651925158) (lf 126450683084878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374647448) (lf 8560036929110215540756) (lf 119311374647448) (lf 119311374647448)) (lf 3260687)) (node (node (lf 1319065) (lf 954858784151945262) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 1044912086344032268) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365787996326) (lf 1153018271965249562) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 792716004433461270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811083) (lf 1153018272367902752) (lf 811083) (lf 811083))) (node (node (lf 5033385995) (lf 9060614149) (lf 5033385995) (lf 5033385995)) (node (lf 103915728511141) (lf 117660227125306) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 936853182742134846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1728691) (lf 114361021104176) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 1089648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1153003977508569102) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544365527102) (lf 17181687902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684845197) (lf 112161729380396) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 981902374564741206) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 17181081620) (lf 69825498701915) (lf 69825498701915)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 918833287546896436) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1044919782925426714) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 114359947362336) (lf 7584194637) (lf 7584194637))) (node (node (lf 11610988683) (lf 981880385204600878) (lf 11610988683) (lf 11610988683)) (node (lf 26941189316623) (lf 954865383637680186) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027423944) (lf 999917871176597592) (lf 14027423944) (lf 14027423944)) (node (lf 8523817079) (lf 8191246182614638837816) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429659287) (lf 116553870327813) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 981896874993238092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 8560117990604973473806) (lf 135804250415255) (lf 135804250415255)) (lf 17249059068)) (node (node (lf 12819112087) (lf 94564443078700) (lf 12819112087) (lf 12819112087)) (node (lf 9224227823600260169882) (lf 139646433362016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1153012774138593302) (lf 53332287299617) (lf 53332287299617)) (lf 3211569))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 119858981978166) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 936838889090973732) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 7674638259462424887334) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 1135007170581987382) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 13691191372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698586323) (lf 7674521151578461880332) (lf 14698586323) (lf 14698586323)) (node (lf 66528306077753) (lf 1153043563014766652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393367) (lf 116555749425157) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 116555749425230) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 8559964871516177481748) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 999887088542466190) (lf 116559910174766) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1135011022429913260) (lf 675616916563476492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134155989450916) (lf 1153030366324899862) (lf 134155989450916) (lf 134155989450916)) (lf 3522875))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 9298113876334496874550) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 936845486160740400) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 1153035864956862502) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 638983) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 14227996756) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 7674674273965792755724) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065756268) (lf 17181491270) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269899) (lf 8926396512) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 1135033558256894030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1153018271562596372) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 11208532131) (lf 1035923578652573742) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298414) (lf 720654012348891150) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642343) (lf 1153030366593335322) (lf 66528037642343) (lf 66528037642343)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 116560312827956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 972859989528608790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 103364830920736) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 11543085063) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 12483166266) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 972885278296047684) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 118759067680816) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147925139) (lf 1106040) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 16912449632) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 87970459942926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358953151)) (node (node (lf 12684796045) (lf 119858310889516) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665754) (lf 1144031961552781398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 8559982887014198624278) (lf 52232909938767) (lf 52232909938767)) (lf 3260709))) (node (node (node (lf 106501) (lf 3309929) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 954862084565925940) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 828750299010629664) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 122056528871456) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758505101) (lf 12080021509) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 981886981401952314) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027391120) (lf 15570108515) (lf 14027391120) (lf 14027391120)) (node (lf 8523800679) (lf 1153040264211398712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 119855693643854) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 1144026463994495052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8560145012202737745934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105596)) (node (node (lf 14966841505) (lf 963864885774172204) (lf 14966841505) (lf 14966841505)) (node (lf 68723570860077) (lf 1144052852273938544) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738332016672) (lf 1153018271696814102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424565))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 12214796342) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 140754334023716) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 101166210285606) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 14362001486) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1153003977374351372) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466033208) (lf 1153035866567475262) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 981902375437156438) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 1035945568885194830) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 6493974571253223391252) (lf 66526963769417) (lf 66526963769417)) (lf 3195149)) (node (node (lf 999903581216882830) (lf 126455514972206) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 69823216705583) (lf 747674510601535500) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 1153035863883120662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 8486484158687564480566) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1044931877553332272) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 101166881374256) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 14362001413) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 119861129461846) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1153025967607234572) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347516) (lf 8191327260602071187536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 8043744303011894837332) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844702937114) (lf 8560145015501272629268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211543)) (node (node (lf 12013854883) (lf 8486457132691753697326) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 936826794463068174) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757367775272) (lf 1153049058291286042) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (node (lf 963880284776317062) (lf 720660609418657818) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 7674728328156437577760) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 1135001673023848492) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 918836583800078394) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 972886377807675462) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852433461) (lf 17181311024) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295441557) (lf 16912539772) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 7674593210272011567118) (lf 122610110882003) (lf 122610110882003)) (lf 140204310388959)) (node (node (lf 103364831690892) (lf 11543707692) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 1135024762164019286) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699612375) (lf 7305631311597431685142) (lf 140202699612375) (lf 140202699612375)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 98963563479092) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 10738229280) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 7674638258362913259556) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593089371192508422) (lf 918833288956182580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 9372080998813587701818) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 5903597691702104670220) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1153049060304551992) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 126452897726542) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 981896875395989580) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1153035863346249742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 12819062927) (lf 1144008871808729132) (lf 12819062927) (lf 12819062927)) (node (lf 103916399665325) (lf 137999447515168) (lf 103916399665325) (lf 103916399665325)) (node (lf 811043) (lf 1153022669743390742) (lf 811043) (lf 811043)) (lf 3522871))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 3959791659) (lf 918834387595395126) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 936839988602601510) (lf 14698504387) (lf 14698504387)) (node (lf 139654017630382) (lf 104464745218086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10805715087) (lf 102263507779642) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672337) (lf 917582) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 8560009903114404757516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040507) (lf 8560289153779092930622) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 117656804786262) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1144031961552699470) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764553) (lf 1153009475469443092) (lf 119311441764553) (lf 119311441764553)) (lf 3326221)) (node (node (lf 158336117121048) (lf 139649654702126) (lf 158336117121048) (lf 158336117121048)) (node (lf 140200551866551) (lf 882782499422896140) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777063) (lf 1153049058022850582) (lf 131407277777063) (lf 131407277777063)) (lf 3260743))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350187) (lf 1035927977907241014) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697804) (lf 936849884207251512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 103365904662576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 14630469639) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 14362280022) (lf 12282405043) (lf 12282405043)) (node (lf 972894631594852500) (lf 122055186694156) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445872513900345131196) (lf 17181573200) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 95669054717996) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 1135023662652194900) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331868874) (lf 1153030366190682132) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326231)) (node (node (lf 29140078338083) (lf 9298122879135705120814) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 140754333843470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 1153011675298037792) (lf 909421) (lf 909421)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 155655) (lf 155655)) (node (lf 12148056227) (lf 1035923579323858990) (lf 12148056227) (lf 12148056227)) (node (lf 13758963909) (lf 693636812631130134) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 7674638256163890004000) (lf 909411) (lf 909411))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238057828838834188) (lf 112162668904506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 140754334187576) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 7674737344151785357360) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1106016) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 14630649946) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1153002877996924942) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 17181638744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684894363) (lf 102266124582956) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 9372081013107238862932) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826911) (lf 1153040261795479572) (lf 1826911) (lf 1826911)) (lf 3178785))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 918833285265195060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 855768598240018458) (lf 1646665) (lf 1646665)) (node (lf 1126030764565676202) (lf 8560181050895361425440) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 9887797105876965343236) (lf 95666571952174) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994347) (lf 102262635085882) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192777) (lf 140751447810128) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 104465953177656) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 963882479369502796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 16912449656) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 96766553096206) (lf 122610110881943) (lf 122610110881943)) (lf 9445881521099733975230)) (node (node (lf 12819112091) (lf 918828889500385324) (lf 12819112091) (lf 12819112091)) (node (lf 9224227824150620029082) (lf 1135026961187274842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 7674593214670058078230) (lf 53332690018385) (lf 53332690018385)) (lf 3522861))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 12214452278) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 828752498033885220) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 122056797306916) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 12214902838) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 13690994764) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 8559955859918876213260) (lf 6107586627) (lf 6107586627)) (node (lf 16577781975) (lf 118759872987196) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 963886874261880837) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 1144026463994773580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 5903633724897170210836) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 14966841495) (lf 102266258800686) (lf 14966841495) (lf 14966841495)) (node (lf 12685058221) (lf 138003205611608) (lf 12685058221) (lf 12685058221)) (node (lf 134156258181316) (lf 8560145016600784257046) (lf 134156258181316) (lf 134156258181316)) (lf 3391803))) (node (node (node (lf 1646727) (lf 3473785) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 100063074959414) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 828759095103651888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 1153030367398641702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 13691314252) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 119860995244116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 7674638245168773726220) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056411) (lf 7969930297422576746566) (lf 2056411) (lf 2056411))) (node (node (lf 1270064576834265106) (lf 119855693693018) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653869361651925142) (lf 7516979278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 977398781112287384) (lf 1153012774004375572) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293455)) (node (node (lf 1319057) (lf 963865983540903982) (lf 1319057) (lf 1319057)) (node (lf 140200551833775) (lf 140754333827084) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108013067185733798) (lf 8560117997202043240474) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359055)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 837768494254080052) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 828744801452490774) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 7674674284960909033504) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 783720902088310828) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 119859250413626) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 972881979761164350) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1126035163149123762) (lf 8191291214212866113584) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 83418980840614172431630340) (lf 917511) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6863008549520194945170) (lf 15435874400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 7674539167076483022862) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 17181769832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805747853) (lf 11543363628) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399003) (lf 9371927891819419615318) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001999) (lf 1153043560330412052) (lf 53332690001999) (lf 53332690001999)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3178857) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 918833288083767348) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 738678306463055904) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 8560226086891635212320) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758472331) (lf 1035923580867362862) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994319) (lf 963872582355566650) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912656949392) (lf 1044953867785887832) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147495) (lf 114361557975096) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 117656670355534) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 112156629123148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1153022669206519822) (lf 118211661586583) (lf 118211661586583)) (lf 17249059068)) (node (node (lf 14966595735) (lf 94566053691436) (lf 14966595735) (lf 14966595735)) (node (lf 1548349) (lf 139646433427552) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 6789194535126662774806) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 12214599734) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 972867686110003236) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 8560081975002093977638) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 12482723845) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916739) (lf 7969669056758351577100) (lf 14295916739) (lf 14295916739)) (node (lf 66527500640313) (lf 1153049060572987452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877015) (lf 116557158940756) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957927) (lf 116556286296142) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 1153003977911222292) (lf 53332287332377) (lf 53332287332377)) (lf 3293449)) (node (node (lf 999903581619568790) (lf 117659421818926) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1564735) (lf 693631315072991244) (lf 1564735) (lf 1564735)) (node (lf 134156257886372) (lf 114359276273686) (lf 134156257886372) (lf 134156257886372)) (lf 3309885))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 8043744286519220420662) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 936845487771353136) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 1153043561538371622) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 1105998) (lf 1543675923) (lf 1543675923)) (node (lf 97318457376912) (lf 14228062292) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530389) (lf 1153022669072302092) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 1153043563685855302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1532059) (lf 9060614240) (lf 1532059) (lf 1532059)) (node (lf 1515577) (lf 138546787516494) (lf 1515577) (lf 1515577)) (node (lf 52232909905947) (lf 8560117993903508357140) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 11476967587) (lf 95665028448302) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 738668410858405902) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 8191291202118238208026) (lf 62129454243881) (lf 62129454243881)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 10067140630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1153024869437767712) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 11543830572) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 12483231802) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 13154148420) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 8191327243009885143088) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295408787) (lf 16912449541) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 17046683744) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1153009475066789902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358887647)) (node (node (lf 846764701211852940) (lf 11543511084) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124558541550600218) (lf 9298194958719975735382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 1153006177068728342) (lf 69825364451415) (lf 69825364451415)) (lf 3309861))) (node (node (node (lf 172037) (lf 3342697) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 954862085102796852) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 882793494539173920) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 127554087092256) (lf 2072813) (lf 2072813))) (node (node (lf 13758734477) (lf 12080685108) (lf 13758734477) (lf 13758734477)) (node (lf 91277957880799342247591950) (lf 9298140900131284402234) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912656949392) (lf 2097251) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 122058139484216) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 119855827861582) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 954875277631717452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 108861181181966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 10403111055) (lf 9298140892434703007788) (lf 10403111055) (lf 10403111055)) (node (lf 68723570810925) (lf 1144052852273938552) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401054597152) (lf 7674674279463350894614) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473717))) (node (node (node (lf 598033) (lf 3473779) (lf 598033) (lf 598033)) (node (lf 8560118009301034123428) (lf 138550679928886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 828753597545512998) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 8560118003799113007142) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 918836587491065914) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 14630469710) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 6493974566855176880140) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543862660726840) (lf 8191327250706466537534) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416458905) (lf 117656804655190) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 117655261069390) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 6789122476433113088020) (lf 66526963769369) (lf 66526963769369)) (lf 3244301)) (node (node (lf 1318945) (lf 11677859886) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 792710506875322380) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 122055857782806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 981884782378696758) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 140754334122032) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 8560118009296671146032) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 14362001415) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 14362083414) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771093) (lf 1153030365653811212) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224719037) (lf 1153040265822011472) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 138547391594608) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 963886876006727764) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388194831515674) (lf 1153025968144105492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927)) (node (node (lf 12013887651) (lf 8043744282121173909550) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 972855591482097678) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 6493992592248802672672) (lf 15638257865) (lf 15638257865)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 12080513076) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035937878814244998) (lf 738675007928172570) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 8560172043696106668064) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 819750798618968110) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 918836585008037946) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 13288366150) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072821) (lf 1153043562209460272) (lf 2072821) (lf 2072821))) (node (node (lf 14295670933) (lf 17046683653) (lf 14295670933) (lf 14295670933)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 8560036925811680657422) (lf 119311441748167) (lf 119311441748167)) (lf 140204310257855)) (node (node (lf 103364428988556) (lf 138550008840236) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559963) (lf 1144031961552978006) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070935) (lf 7674566193072293806102) (lf 14967070935) (lf 14967070935)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 1135006070466150452) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1044923081460310048) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 1153018272636338212) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 954862085975212084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 13690847308) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933443) (lf 6493893502061884063756) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 8191246184813662093372) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 8926396494) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 981896877006602316) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 122055320911886) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 14966546575) (lf 1135001672419835948) (lf 14966546575) (lf 14966546575)) (node (lf 12685107381) (lf 137999715950628) (lf 12685107381) (lf 12685107381)) (node (lf 15906709701) (lf 8560136009401529499670) (lf 15906709701) (lf 15906709701)) (lf 3178809))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 954863182198456374) (lf 3020251147) (lf 3020251147)) (node (lf 14698504331) (lf 972868785621631014) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695729) (lf 8191210143922015158310) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 983118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1153009474932572172) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 1153049060707205182) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 117656670634070) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 119854284357710) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 8560027921910960783380) (lf 119311441764505) (lf 119311441764505)) (lf 3162383)) (node (node (lf 158336117121040) (lf 918829986730311726) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819325103) (lf 891789698677653516) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 1153009475872096282) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 1144014369366868022) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 972878681226281016) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 8191201142220318539824) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 17181016076) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153060609606975676) (lf 1153043564356943952) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 7822203208151649861676) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 1144030862041153620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126021967331868826) (lf 7969930269934786052116) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 981880382721572910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 882786897469407252) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 893027) (lf 6494001599448057430048) (lf 893027) (lf 893027)) (lf 3408215))))) (node (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 12148088997) (lf 9298194936729743179822) (lf 12148088997) (lf 12148088997)) (node (lf 14295834821) (lf 720658410395402262) (lf 14295834821) (lf 14295834821)) (node (lf 909387) (lf 96767761055776) (lf 909387) (lf 909387))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 12482887738) (lf 103915728511147) (lf 103915728511147)) (node (lf 43435743043599) (lf 12617277500) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 108863462883376) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 15436128358) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 14630715482) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 6493929531958414721038) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902529086) (lf 1153043564893814872) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094669) (lf 7822257251347178405932) (lf 10403094669) (lf 10403094669)) (node (lf 101717040758936) (lf 8486484176279750525014) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690034775) (lf 122055723565076) (lf 53332690034775) (lf 53332690034775)) (lf 3211553))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447494) (lf 918833286473154612) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 972862188551864346) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1153030366995988512) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 954858787440328750) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349391) (lf 7896161328929044070458) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192721) (lf 140751448006736) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443416757) (lf 8560145035292481929272) (lf 16443416757) (lf 16443416757))) (node (node (lf 84023517546404981246148614) (lf 1035940073407561804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 17046683768) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1153018271159943182) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099197104318)) (node (node (lf 14966595739) (lf 918828890037256236) (lf 14966595739) (lf 14966595739)) (node (lf 9224227824150619963546) (lf 126451354222688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018337) (lf 91269531746326) (lf 53332690018337) (lf 53332690018337)) (lf 3457327))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 116560447045686) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 855774095798157348) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 1153049058962374692) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 954863185486839862) (lf 2214731791) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 126457528238156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586579) (lf 1153002877862707212) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 122058407919676) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 963886877416013908) (lf 10268893333) (lf 10268893333)) (node (lf 93696104703966975552176150) (lf 963886874261880910) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 6789077440436839301140) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)) (node (node (lf 14966841487) (lf 112161863598126) (lf 14966841487) (lf 14966841487)) (node (lf 16980091061) (lf 2056291) (lf 16980091061) (lf 16980091061)) (node (lf 134156258181284) (lf 1153025968278323222) (lf 134156258181284) (lf 134156258181284)) (lf 3440955))) (node (node (node (lf 1187973) (lf 3506553) (lf 1187973) (lf 1187973)) (node (lf 11745468587) (lf 100063611830326) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 855780692867924016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974965) (lf 114360350015526) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 638981) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409704) (lf 14227865684) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308434414017740820) (lf 96766418878476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056379) (lf 114362497499206) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265098) (lf 1135026961791287386) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076626847213796245654) (lf 138546787385422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 7674638249566820237332) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 1335331) (lf 981880382318821422) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 675618016075104270) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720617126) (lf 1153022670011826202) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408207)))) (node (node (node (node (lf 548899) (lf 3473755) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 112162266251316) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 882787996981035030) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 8560118000500578123808) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 11543085061) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 12483035194) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 140750239850558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 8560226095687728234544) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 1106032) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 917600) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 6493974567954688507918) (lf 48934106488855) (lf 48934106488855)) (lf 141304358953199)) (node (node (lf 12684894357) (lf 116559775957036) (lf 12684894357) (lf 12684894357)) (node (lf 33539064422427) (lf 117655261151318) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701911) (lf 1153049057888632852) (lf 69825498701911) (lf 69825498701911)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9298077846437966217268) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 747685505717813280) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 1153035864554209312) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 95666572230702) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770743823) (lf 963872582892437562) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912656949392) (lf 140751984681048) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147479) (lf 1153035866164822072) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 117653516173319) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 112157702864972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1153024868229808142) (lf 122609976533143) (lf 122609976533143)) (lf 17249059068)) (node (node (lf 12819112079) (lf 1135001672419491884) (lf 12819112079) (lf 12819112079)) (node (lf 33539064504365) (lf 9372081023002843512934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401457315872) (lf 7674638250666331865110) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260721))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 126456051843126) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 11006664740) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1153018272770555942) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 12483338298) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 139651667968076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 8191029985643268849676) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 1153030369009254462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780629) (lf 116556286296069) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 1135023662652096590) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 8559982885914686996500) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 999903581619568782) (lf 119858445107246) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 34638576148527) (lf 720652912837263372) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 8191291199919214952470) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 963870383332311094) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 972874283179769904) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 1153049059096592422) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 14228168788) (lf 1812111379) (lf 1812111379)) (node (lf 97318323159184) (lf 138552693194836) (lf 97318323159184) (lf 97318323159184)) (node (lf 117112149942421) (lf 7674701295563557027852) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436586065756220) (lf 1153049061244076102) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1794203) (lf 139646903238752) (lf 1794203) (lf 1794203)) (node (lf 66524279136309) (lf 139646433361998) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002698) (lf 1153022669609173012) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293461)) (node (node (lf 12013838499) (lf 1135002771931119662) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 747675610113163278) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 1153035864151556122) (lf 66528037642313) (lf 66528037642313)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 119858847760436) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 1044917583902171158) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 7674701306558673305632) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 94565516541957) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 999906876060319812) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 1153040263674527792) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283283) (lf 16912523388) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 15435956326) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 7674584203072756809742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304358887615)) (node (node (lf 87971266199692) (lf 126455380754476) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178115550791936065562) (lf 1135024762163953750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 6493974572352735019030) (lf 69825364451407) (lf 69825364451407)) (lf 3162407))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 963869282746941492) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 891800693793931296) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 17181179936) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 12080021511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 102262098362426) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 2097403) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 127555697705016) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 8926265422) (lf 3825410071) (lf 3825410071)) (node (lf 1499191) (lf 954875279242330188) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1153030365788028942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 12819062935) (lf 94565516967980) (lf 12819062935) (lf 12819062935)) (node (lf 1423171021246464044) (lf 137998105337868) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 101165136543766) (lf 843875) (lf 843875)) (lf 3359031))) (node (node (node (lf 335897) (lf 3506547) (lf 335897) (lf 335897)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 855775195309785126) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 1153022670817132582) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 102263507501114) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 786510) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 7674566187574735667212) (lf 14698569923) (lf 14698569923)) (node (lf 13872496542763149099064) (lf 1153040264614051902) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563942553) (lf 1035945570965700694) (lf 14563942553) (lf 14563942553)) (node (lf 135802102669463) (lf 117655797940302) (lf 135802102669463) (lf 135802102669463)) (node (lf 103971162662587912732344344) (lf 7674566191972782178324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 158331889188880) (lf 11677925422) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911309487) (lf 828739303894351884) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563297027211302) (lf 17181098006) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 9298140897932261146678) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 882806688678707256) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 1153022671488221232) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 14630469637) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 114358605185036) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224653501) (lf 122059750096976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 139646903238768) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 9298122900026426048596) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825607806998102042) (lf 7674737328758622568468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277079)) (node (node (lf 801734203301724323) (lf 963865984212058158) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 945866985711370435) (lf 9530269710) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15638257833) (lf 7674584212968361459744) (lf 15638257833) (lf 15638257833)) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 12080578612) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 747682207182929946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 7674737335355692335136) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 918836586081779770) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 972891875365814352) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549845) (lf 1153049059767681072) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 17046741118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 983152) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748119) (lf 6789194530728616263694) (lf 119311441748119) (lf 119311441748119)) (lf 140203773386943)) (node (node (lf 103364831641740) (lf 139649520484396) (lf 103364831641740) (lf 103364831641740)) (node (lf 103916399648923) (lf 119854284406874) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587355) (lf 7969714098252183502870) (lf 17114587355) (lf 17114587355)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3506539) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1144013269855240244) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 140754333990944) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 7674701308757696561188) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222795) (lf 98963563118597) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 116561923440716) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 7674485122781442850828) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 1153030368875036732) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 9060614222) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 112157703012428) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 17181032462) (lf 53332287348821) (lf 53332287348821)) (lf 3416479)) (node (node (lf 14966841499) (lf 9372080991117006307372) (lf 14966841499) (lf 14966841499)) (node (lf 139100906021045) (lf 137999850168358) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906709669) (lf 1153024868766679062) (lf 15906709669) (lf 15906709669)) (lf 3227961))) (node (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 3154468899) (lf 963870381587415094) (lf 3154468899) (lf 3154468899)) (node (lf 981896882577490058) (lf 11140882470) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454063665) (lf 8560145025396877279270) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 13690830853) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 16912449614) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369429) (lf 7674584201973245181964) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 1153030369411907652) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015642742935) (lf 119854821228622) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374647496) (lf 7674593213570546450452) (lf 119311374647496) (lf 119311374647496)) (lf 3211535)) (node (node (lf 1297089471455625232) (lf 918829987938271278) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 972854491970469900) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 1153011674895384602) (lf 131407143297191) (lf 131407143297191)) (lf 3375437))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1135007169977974838) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 12348842040) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 7674701315354766327856) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 786437) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1153049057351761932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153060609606910140) (lf 1153049061915164752) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 98967589650476) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1035944470581657684) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331803290) (lf 114359142055956) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195163)) (node (node (lf 10773096719422698307588) (lf 981880383795314734) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111747289283) (lf 936830092997951508) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007725) (lf 7674593220167616217120) (lf 1007725) (lf 1007725)) (lf 3424599))))) (node (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 738672808904917014) (lf 14295867589) (lf 14295867589)) (node (lf 909355) (lf 8560081971703559094304) (lf 909355) (lf 909355))) (node (node (lf 2885804043) (lf 100064484048903) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 116560715481146) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 891817186468347966) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056371) (lf 1153030368069730352) (lf 2056371) (lf 2056371))) (node (node (lf 10182836929063844724740) (lf 917509) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 8559964868217642598414) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544902398014) (lf 127558247841886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684845205) (lf 837764096207568940) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 981902374027870294) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034767) (lf 127553281785876) (lf 53332690034767) (lf 53332690034767)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8486421107193269551156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 10335576090) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 7969930276531855818784) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731940491) (lf 963865986829303854) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994343) (lf 954865382027067450) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 14496325720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 1153025970560024632) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312262) (lf 1135019265209892940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 7674674275065304383502) (lf 119311441649815) (lf 119311441649815)) (lf 9408965512754617893054)) (node (node (lf 10805764239) (lf 954857684640317484) (lf 10805764239) (lf 10805764239)) (node (lf 9224218816401005428890) (lf 138546787516512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 8560036930209727168534) (lf 53332689952801) (lf 53332689952801)) (lf 3178801))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 117659958689846) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 891802892817186852) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 6789194543922755797030) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 100064484524086) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 13691125836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 6493929530858903093260) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 17181409340) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780631) (lf 1035944471454072916) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 1035944469373550670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882073) (lf 7674521155976508391444) (lf 66526426882073) (lf 66526426882073)) (lf 3227913)) (node (node (lf 855771900466610318) (lf 11677581358) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980091053) (lf 639588119544446988) (lf 16980091053) (lf 16980091053)) (node (lf 129757942939812) (lf 8560181045397803286550) (lf 129757942939812) (lf 129757942939812)) (lf 3473723))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 954863183003811894) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 891809489886953520) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958563) (lf 8560226090190170095654) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1089614) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 126458065109076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486509076) (lf 1153018271025725452) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2072701) (lf 1153035867104346182) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1144034161046044762) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 139646433230926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311240331416) (lf 96766955749396) (lf 119311240331416) (lf 119311240331416)) (lf 3195157)) (node (node (lf 2617548835) (lf 95663954706478) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 693632414584619022) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8560145018799807512602) (lf 1908841) (lf 1908841)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 12080234548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 891795196235792406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 1153022670414479392) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 11543814188) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 891820485003231300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599349) (lf 1153035865627951152) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645284720644) (lf 1089656) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638579221) (lf 983136) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 7674566188674247294990) (lf 52232641372183) (lf 52232641372183)) (lf 141304358953183)) (node (node (lf 12684894349) (lf 117659287601196) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 1135024762163822678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701903) (lf 6493947550754970746902) (lf 69825498701903) (lf 69825498701903)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 963869282075787316) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 792721501991600160) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 8560262115688654241824) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611021453) (lf 837768495663366196) (lf 11611021453) (lf 11611021453)) (node (lf 34637770711055) (lf 981886980865081402) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027423888) (lf 14898978910) (lf 14027423888) (lf 14027423888)) (node (lf 8121147447) (lf 118759604551736) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 117656804573262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 112158239735884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7674701296663068655630) (lf 135804116066455) (lf 135804116066455)) (lf 2105598)) (node (node (lf 14966595727) (lf 9298113870836938735660) (lf 14966595727) (lf 14966595727)) (node (lf 68723570860085) (lf 139646433427568) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 7969786155846221561878) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391797))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 12214730806) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1044925280483565604) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 7674674288259443916838) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 12482723847) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 14227767374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 8559964867118130970636) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164280) (lf 114361960628286) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 116557159006292) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 981902372551442510) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 1153006176934510612) (lf 66526426865689) (lf 66526426865689)) (lf 3178765)) (node (node (lf 999903581619536014) (lf 11677728814) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 69823216705591) (lf 738667311346778124) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 8560226081394077073430) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 963870383869182006) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 11811971120) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 7674674293757002055728) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 8560145011103226118156) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065690684) (lf 118761215164496) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12550627475) (lf 139647037456480) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 1144052852273938510) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844703002650) (lf 1153024868632461332) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162391)) (node (node (lf 11476983971) (lf 7896161322331974303790) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 828740403405979662) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 17181130778) (lf 66528037642281) (lf 66528037642281)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 12080382004) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 140754333909014) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 1153025968949411872) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 94566926385196) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 139650460008506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 1044942872669610052) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566517) (lf 122057602613296) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 16912449543) (lf 12147957909) (lf 12147957909)) (node (lf 64324987297813) (lf 15436021862) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 7305658328797149446158) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304358756543)) (node (node (lf 103364831690900) (lf 11543642156) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124557991190806554) (lf 1144031961552912470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 6789122477532624715798) (lf 69825364418639) (lf 69825364418639)) (lf 3211559))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 981883681256456244) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 972865487086747680) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 1153049058693939232) (lf 1941677) (lf 1941677))) (node (node (lf 9961448974183116652550) (lf 12080701492) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 1144016568390123578) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 140754334498910) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 17181376568) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 126452763508814) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796951) (lf 963882477960216652) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 114358739402766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 14966546583) (lf 1135001672419639340) (lf 14966546583) (lf 14966546583)) (node (lf 1423205656064114740) (lf 137998239555598) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 811075) (lf 8560117995003019984918) (lf 811075) (lf 811075)) (lf 3424567))) (node (node (node (lf 598041) (lf 3539315) (lf 598041) (lf 598041)) (node (lf 3154485291) (lf 918834384776822838) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 891803992328814630) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 7674701309857208188966) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 954865384510095418) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672361) (lf 15435874382) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 87970325725196) (lf 14698569875) (lf 14698569875)) (node (lf 1024123) (lf 17181425726) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 117656670568534) (lf 14564139161) (lf 14564139161)) (node (lf 105015642841255) (lf 1135024762163740750) (lf 105015642841255) (lf 105015642841255)) (node (lf 103972048106303450790821912) (lf 8560009907512451268628) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293453)) (node (node (lf 1297089471455625232) (lf 138550143057966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325111) (lf 855760901658624012) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777095) (lf 1153043560464629782) (lf 131407277777095) (lf 131407277777095)) (lf 3211591))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 100063075106870) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 891813887933464632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7010609521500759752752) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 14630821978) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 14362214486) (lf 3959840787) (lf 3959840787)) (node (lf 1098997070630109380) (lf 1153035863212032012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606975724) (lf 127557308317776) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 139647037456496) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 981901273442500692) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245066907) (lf 108861583835156) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 1351717) (lf 963865985285799982) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1044913185855660046) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 8560027928508030550048) (lf 128108541313192) (lf 128108541313192)) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 138550545711156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789254) (lf 792718203456716826) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 7969885240535582031904) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 11678031918) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 102261024473146) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 13959454800) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 1153024871048380472) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 16912449648) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 7010555459613533536270) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099734106334)) (node (node (lf 10805797015) (lf 8043699245025388494892) (lf 10805797015) (lf 10805797015)) (node (lf 105015911211163) (lf 1144034160576036954) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587351) (lf 8560009908611962896406) (lf 17114587351) (lf 17114587351)) (lf 3391789))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 102266795671606) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 747687704741068836) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 8560145024297365651492) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 98964972896308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458762415) (lf 117661435084876) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 1152999579327774732) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 114361826410556) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 139646903238734) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 1135019264605683788) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1153043559927758862) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 12819030159) (lf 98967723868206) (lf 12819030159) (lf 12819030159)) (node (lf 12685107373) (lf 138000521257008) (lf 12685107373) (lf 12685107373)) (node (lf 15637979301) (lf 7674701301061115166742) (lf 15637979301) (lf 15637979301)) (lf 3309881))) (node (node (node (lf 1253511) (lf 3424633) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 981884780365332534) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 1044926379995193382) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 1153025969352065062) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 13691297868) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 17046683726) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 1153011673955860492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 17181474884) (lf 2072827) (lf 2072827))) (node (node (lf 1270046982567772170) (lf 1144031962022789206) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 7010591510958326464662) (lf 1144034160575987790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 977398781112287384) (lf 91269397528596) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244303)) (node (node (lf 1297089471455625232) (lf 918829989012013102) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 9396051980) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365787996358) (lf 8560036932408750424090) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3457357))) (node (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 1144014369366933558) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1044936275599843384) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 1153025970023153712) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1089632) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 14630518874) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 7674512145478718750734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1139548161054703804) (lf 122060286967896) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698373275) (lf 810742498443296812) (lf 14698373275) (lf 14698373275)) (node (lf 101717040857256) (lf 9298194957620464107604) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126020317460381850) (lf 8191291198819703324692) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244315)) (node (node (lf 10773132748219717271556) (lf 9298140893534214635566) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758931139) (lf 9932922900) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 8560036935707285307424) (lf 893003) (lf 893003)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p26729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40fe01d803d05f60eec1984b9180b62e44052503d807600fc27f4807900e21ec40a85aa86cb052c1b2474790b21d1c02d47ed8fda016a81dc78301ed40e628f8527039d1dbe433876e909f21bc42786789ee33dc44c183af12f93dc61d883b314111d263a4805a914f0aa428688a6900320043b3c8690ecd2e468178744971703ac0914b59971616142c3858916b12e2e7b88b670b222e425afcb8b0b162d7a5a7c58d0b1e2d3a81bcaff1ee3164c57947519ee21d4281ac6b10d722a023dbc8610f6d214643088510cf11ebe43787ae9007216440150338f061d6e433875aa063209c3e3502f90d21d42816c15501ca01e2815c0e700f140a602d81fd0f1a1d123a4c749021220fc3b54f7980b63de440247ed8e8e21643f65027808200c403e80c3016e07fc3af878f90b21e3a812c0dd00f1408e0ab8078a0433c8434a85ff0dd13c7636f8f1c8a03133c1f9841889f313e433e8500a0171b8c2be857b0c32402a80fc57f0c46135c26a826b203b099c016501b87e60fb427b501982d63c8e1df8f22a02f0c241838faa9f771b8432b8fbaa02b1b8435e86530e41404e36e83cf10393d1e7a388069f0b1b7c7c247fd90c21ff23f5c81f0fd53e3607480788f931f3c3e448279092209a43cc6dd079e3e32382c8790f821b643828671071d404640b85aca01f3d2c435500d8cc20b44163500b8d021c9a804c6130c220f947895007897e16142b6500580ee0bb2801c86f102d1f8e43d87e2a0031ac432387029fff10342e84ffd87fa00b27fdcf0d1ff309341c34ff7888601e27fac455099215fa7f9c6e51e320e9c78d830706123eba7f8c1b103313fbe1e086e50d3a1cbc37d477b90ce1dea7f6c7891fd73de402d4f198dca188413982751e311ef642c87bc9fd3092c2fb47bf90261efa7f3c4bf0a253f963208702907720ec3074fe38d7e1c7a7d6c6e50d120c1c1848fad0b013f7e3728fdf0af53f8637281770afa15ec3108fdf8d120ea2519c69514651cf639e886c9fbb12543314fdb86023e5a7cfc6db089e18b47cf47418e8221ac3754fd9880e11ca7dec16b1f793f5e372826f07ba195c1d086830e4d3f4631e8fd09fab14ec27d4fd384d20efc7e8c0b305313f3e43d88068e131b643844fcd902e16ba7e5c69d0df53f2632687089e831b947a0481d8d6a1c1a39fc73f10393f1e1df82e49f8b14f42894fbd8dca0c041eb83a28ac318bc7de87028abb157403a85609f87132c266802c85d31b941ef872685cb0ba403782e49f531b940bf8fa88a6f1b1c09683688a6714dc34085329f83193c36c86b507a61c127dfc6d90d62191c38245d58b6a17527decf950ddd3eee1ee87209f730f8c3904fb7848a08fc2e248358e8220d4307480f8e7e203a7dac62d1f67165436c8fb10dd221ac3a0880710f23ce27d8c59508a2193436c86650cd21c0c257856c901321bc4044faf88b63eb622c802c9f57115c229802c895f12bc4044fa9899e166c2c04fa78d66165c38147df90921f7a37ec6390df93e963308fa390da21bc4214fa1889e1b647cfc87d0e7a202443c874110d61ba4334856c9f3b19047cdc6d90e093e6634d86330b893e5e363812d06c53e567c088789f271a2429c482590c220921c0c3810c1d3e46307880d109220ea7c7c0b305353e3617a838e9f1718043068663054a12327c4c4b70a213e1e26786c70b3604b429c47038db21c0a7c2c69d0ded3e0e4038f8190f621aa3d2c8490f493dfe10f865504453df6079811c9ef7013410f86551ea93de641f87489eef0fb420d4f75807e024423580b486670d441be4329865219fc1994f738ece3dc6434878482cb133c2bd416382ca00140b140f78196075207ac0f701ea1a2a7b7c2fb07413db617c83629e2b1b1478a4f6b887212b228cc5190a421a2a7b4cf691c0208f47034f69847208ec7064f679ece38bc2198e269ecf10d42188e2a9ecb00ec0a780789c37013c7b24e19848208fc14a442d9c32386c2168e2a9ecb0fc420c4e19886610bc70c4f63845a08ec6ff4f61809a090c03c4f5f84720dda7aec43909613d6e71b8f598cba38b27abc6e10d7a1a2a3c6c8690f193d5611f804d03d2088a3eac8670fa91be636f86330d361be27a9c44700f11bc67a886f110d61d043e0884d071e182c33c4f518bf6180433c838f10a221843e24f4f80da157a3f0c7e10c1e1cfc41e417d896e14f4288417b82f605f40164f4d899e1b8c2c0845908353d2e43d87c09e933cdc2d54f4790f62052257c73d10f912a62548071095d3d16249844d08cd3c5e78b85809e8714f42d54f4187460e9433f86170dfd3cfe3b988590ebd3cf6363868a9e771b8c22a857e9e731b6432684510e0619bc2b64f379e3e205279ac3ff00593cce20385ca9e5b1a5c31783b30dd51f0e36c8f3287271b64796874110d60e4c3e1873d10fa3cce38387090cca17e43754393872219ac1c94f3190fa3cbe43787c29e5b1b643e08879072219c43834f2b85e60e3a794c4930b550e4e1c986010dd53c9e22185f69e4b1b6440388090e821cf4435887d0dd217e43814f2384d20e9241bc36d0da10e06437883686ff0e04039837e9e431b6c25c856c9e3f21ec43c4f1d8d3a1bfa78dc57f0d120e9a78cc57f1e2f135426b802c9e2b195410e85e49e271b043934f118b161134787c40d09113c36036807305d9) (q (ReplayFast.packedGroup 6 0x46c27d50df8d4a0cb286ec1530709436e1fe84f6a1b301b425950d785f60cb286ac6bf0e4d42261df9088a1a71d9c3a150d1840e18dc2e550cf80da159a7f9c1771fe542de22a90b6a19b1acc29e87071e6e16b2865c4ff219305542208564a18f09a41d050c585f61a2a3f6c6950a7a1bb443685ac861f1f4c3f9885109c60c3c36844a7886608f43f684a6a18721f439e86e8a1830f047a050bf84d23dba85ec4b9215d42ee34a86b30a7a42d42d650b98d7a194c38f50b78c7a02cc23c4f259e4a15b42ff86050dd23e5438150af8d2a21bc792856d10fa42ba85ac817102a1cf478f90b38dd217e438150b19e3e15b4857c6050e0542b62f3840b0bbd428e2ef85e30c2219547db90a3043d42ae2f390a98a761b32853cf950dd542960f682088fef1fdc43a50a383d21712850c3ed0831427e264907120c2101c224856502a213fa80fd0650926407c43a4ffd82360bf47fe84fe87231bac80783908feb138423187df0fe942763ff883ca137194c35e843b0892177a84cc4c709ed425e122821ea12b20242b646f78c661a6c37b509390ce1b3440fc81f10b5100e31a84030b854246427887ca0d718cc835508f8e7a2172846c1570ac9422e0ab8566a11309a41d3508784a217da808c53d10de4042842c3bb074d420e347854910de2174368508185960b341368222a0ff14443fe880aa0fb08c43a3507b84de0e8283cd0730ae1418631a9060a0ef081c195507590fa202478850739f061baa838c4c9080e13da437c8090e7a21ba837c1250ede1cea836c6a10b8541ae34d85c29fb318d47ec5069889e20fa833c6570e49419631686e8a0c718d43509061880e170a42ac49310a9417e347905d8c5a3ffc82dcf830dd141663f4880ca09f15242d550218a3e159280fc73f0b55401e31c86f69fff12fc7dcc44f0ad93e86228856c9f1f13843e9880a9f171a442a486cc9ea3133c2bc4f4d8a861b3279cc24f0bed3cae3f387fd0a213c6e12b883a883b0fb420e4f178a7e1b32788c44f1e412e460188b9097171b8c80f487b8ca23e2a2b0c6d70ac11bc636b86f090df1b5c81048698dc63c5a2fec5fd1ea1219e35b8ffe90c3189c7d0485f809e3d3242cc6e51e35215e2ca8f3890ab192478848538b6a413a426c6e11f71212636e8f2a908f010c5c5483f8db6401a199c149066520be31e8f8e903b1b6440e4821888a12aa083c033020d17462da85d083fb00d40fe41ff806a07fa0fdc03503f50fe601b83f887f700dc1fd40a180620282051c0310145029601880a4824b010c09241238086048a093c043024d04860218120821700cc08540b7808202da05dc041017502e602080b8842301141084213808a084a107c045041d043e019810e821b00cc086410980660422208c0470821104e0238412881f011c20747078db21c1a2e9c5b50ba51e7e437879e8fe321bc3f8474d90f61d3240fc87b10411fe643d87f88f6b21ec3da4737907e1cda3cdc83f0f351e4641f87908eab20fc3aa47ad907e1eb23b0c83f0ec11f6641f87d88f9f2164417479990b21e623b9c8590ee51da642c87688f731f3c3dc47a38f9e1e8a3ffc81f0ffd1fde40f87f69077212441d48339092211a3f9c86110bd1ec643087b08fa721843f947cd8f9a1f4a418c7cd10651f6e3e687da9027204c41847cb90261f2a3cec8130f391e4e40987928e6b21a439a47d190d21f423bec8690ef91cce43387328f2b219c3ca467990ae19e241ec8550cf120e642986788e9b213433c460f907a183a3a5c8390c1d016e3a6805a8e8b1d2c02d47438e8a016a39dc74300b5003e39d800e8e6f1cdc00747398e72003a39ac735001d3f2636c8fc8871f1b741c743978dba0e5a1c8c6dd07210e5636e83948dd31b5c37446ef8dae1bba385c6d90e1515c636d85708aeb1b6c2ba456d8db615b22b7c6db0add15ce36d8572a09b013c8264fd38c7a3f4a280c04f0a013c8e3728f22a0331b9480c4fe38dc23f8a7bdc23f1ef53dfe0268f7e9f971b7c7e54f7d80763df27bbc04f1eed1bf636f86fc9f4f19347d341658dc605927b7c6e51edd087e026821e844301341104223809a088a113c04d044d1076027841c8843013c210441b809e106a20cc04f0831107e027841e8e471b8439147218dc21c82392c6e10e491c7e370871e8e4f1b843934f138dc23c4a112c04d044915f6371857c8af71b8c2bd43a98dca0ea22c0c6e30b0115e637185788aff1b8c2bf46fb8dbe1bea05fc049017d04be025812e816b00e405a411d80760472104c03d0411102601f840887431b941d043a38dca0e8a1d2c6e507490e9e37283a69e5b1b5c79646ff8dbe1bfa37bc6df0ded3fd63718ff48e671ccc0074097812e188a82bce6d0cba39a282acb1f13ae0b4c4cd505384ea09cc34584d389a2134c0165051833a065c04680b4a09f191c2e9504d87e2106a825c30107ae14da5c9c44d092612325c7c6b10d662e4a5b2cb650b1e16345ab4b6596ca165c5c750499632103457d5047809601341b447418dae1d02822c5b50c961ae4823500387a24112436d00310d9411e10685d2a08b193c382c6d70e091bae36b86ea8f670c6414087b30f4321243d04f8188a23c82376c6d70dd93cae12f8f2a8e0b1bac7c087048fd321243f447c18b261c0a3a0c7410f81410e185868aa0831b7412f83cd071d) (ReplayFast.packedGroup 6 0x42827a9c0e91ea549a615d8221004602fa933c085016d4996098926381d60482930c33906ed497e419880ca2870c548a1525d8ed6042292dc03d00720a6a92cc0cb24af01fc0505255835e0b3a929c08b017d49463ba8122a49f01bc0368386a49b01d403b8386a497030c7f552498eb602da3a8c0cb00fe02843a881d6a36f46dc3c152478266048a922c585248712fc2b7481390261d12920d02f014148fe2cf8445234612c28ddc43f01c646ea255c0e3095548f60e082cea47709441be5239888e48de07484b0a46b0f1c919c69b0dfd48c632086a91f3543e635190f89ef33de42aa522f8c22185c165522d8c6e170a297c14b0a4e04ba295c52b0a5e1a2a7bec1451ef948ae0f48208a4531a748035159897e456284bc5e5212e177a913c5cb0496170a912c49f0932276a911c63507fe172a910c0e101d211da90fc04b0092074290ec4550af9486e0bf886907513eb63448fac90d31884139827510d142be25c8595215d486635a8f9aa42f1b0c88f52158ec21e0288fc4c7223d484e42d86d0a0e71acc25f8f249fff41cc7ff5211a14e1c0a907c4bf2419219e2da88669d630db475845778d1215dc78c83a8a41b1ba47c18fa0a4173d1c82752098d5a150c847c6e9211e1b32903c5d10d9a102c29d8530a40b16643935203a3e6197a849c6430b6a17a484952018b6a17a4367881f10cd47fe43988330cbd3eb62c0845b1f591f0635987c0a3fb3ea40bf8621075145ae133826b22d547ee3e488851f353cce3508f32a3f3033416d80a1205e1ea28fbcf9b0c0e0e3a26ec7b10fe6214418d84dd0da147d636791f38fe621128f8c6c30bbd20e641d8838a3df0fdc23151ed9f4247ae40788750ddd47a637086c123cf0be434551e58c8218a48f1c49f0cbd478612c838ea3bf07a410f51dd880e18d42e5832709fd476e19384f8a2b7456c43f5061880e418427c84ff0892131c2b251d99e3e3e6a430c6410b12218438151d78f46212a8eac2ff02220cb28e9c4c921c1474634b83af0dd5473e0bb8ff4a39b101c27f51cb82ee443e2678f3aa1f318dc87c48298dca443a3dcc6950dd10d1e822820d10521ee41a351c987ca04ba07dc0fd01f61a2a8e3d1b70e7511f6308861908ed11d623e861508e947161838273074d470e08391c186ee1efc3b651bf8b9e08428dec6370b8946ee23784aaa37305241218353070546de3b78120a1ff15742b3807321fe17da2ebc5d7083546d60658031008603ac3a451b38c2e188423c51b1889217da8d7c6a30b9546b621e85db08351de63ed8778a357194c3935187a30e1e2a3acc3f90f9a1d628d4c5f7234f01cc2b251a59d0e121c69251a380da15928d0c0e3096144b6039912ca33f0484005820ea33b13248cdc16d0af5466633d868109f5465e32b83e70e494656308861908f127ce0aa856493cb27cc2c2858b13c927ce4f9858713c5464e03b806f09613e963138fa4a32310ac3a3518f80ee0baa7c9c6c7025a3e4c29b518d8d8a195410e85e0852b1854310829486cf1a7c37f435f86ce1a0c1af518b89d213bc3455189904e20e28c3c7950421457606b915c8ed31da43af518581fe1a2a3abc0eb021107ee02b805300b207ec3c9876d0eae041c00280a0a2f3015c0298007001645e28c1c335042546061aa834d0d1545fe0fe917d8f261d5a8bdc78f0ea602828bcc0a1225e04228bbc0ed021145d62968418a2e71dc43b38108a2e30014051516f81d604243b2876f108d459603e9164a2db40bc3ae513d820e44f4091516b85fe00b28b4c3ed0a7102ee03e80baa2cf014c02c827f05b5459605c91650eb91dfe077816102461dcc3bf5165a05e028a33ac66d0cea458e7cd91619e620e3a7d2cfa50dd13fde01f8ff6a2bf3dc450f899b075a2a528aec08b0169456e3f986ce90cb1ffc43251598d5a150c2c28510a2af1a947e184fca2ab17e47cd51538e9a216a378c2f50de119c6338838ea2a303bc090514f818e0314701514d829e0c941c3514b81a6032468651498c5e1a5437551478d1214d220ec437083945163f9887ea287079c0fd5141807e00e423b512b860244aa89fc107227b1d9c3b8513b8c9e1c2a89cc4630fc61f72888c26f222144de11b8feaa26b0f741378fbb0d060ea2899c68f0dd9448e18083d92242448a898c3a3074a1a0c30d8720a25f1d543b5512d80da0baa895c3d5225309bc1d445579fd6155a402c6a90e0d155e4028556a24f08741b4512585e20d0a1d0c269077e0e8254ecaa109262a72891c6c107b21c82890c61b0751447e352868aa23b0ebc424511b8d2a1bb2426c6c10cae213288cc6ab10a1445e1818220a1e743cc1ca49a38c5a268a88ac4b90add444e1038330a2230eec7b750f5877643d2887c2fb20a63dba86fc11b21bd123e2288651091d44362578570a0ef1a8c83b510b8dd23e543835109a0a60e9a871c7230e4a1a0c87151078d861a2a882c6350d46170a881c6090ad92cf63168b3ca20318bc37450ff8d8617925d7c6b50d5e2eba87ec207065143ee29f8512a0e718b483950f9840e17124d1c62f134543de2da86b910a143d617d83a2a1e718342b84f1b8ca23c6a878c5e70bc143be3a6886aa1db034c7f6cfed03a943ae03b80730acd420e35790829f8b12dc7e250e98d1e4192873c243044943962f385c4a1c7186c1d050e18d4a))) (q (q (ReplayFast.packedGroup 6 0x3c5a9b4c4950cbd4d9e0b6921ca6cb45740ca50f18d6e2142158c7a510660ac4330820b21e14d8e2da86ab26394d8632986bd0bc1207e105836b103d4d7e29f84e289bb1a4426e535d888210229a1c26b0c6e43449a19352a6b709b410c81f4a6b300f401c801aa6af195c1f18f12a6ab082c2f05351a35e4d442e250fb8d5a43ea9a9d0d121f24d462218408a2271a8c889534f87b644429a6c631107542fe1f7845c87730ee485f4fdd8c863f729a5c20d103d4d26037806d07094d1e4348fad074d4d162bd857d0d1218841d34f358d463cd2238c3a90c36188439386810b0111ae23584710c4544a61ee9128a6870fbc31153418c221864239533f8c8a198279ac6350b863cd42e252c3840600b21eac3d5258547be8f785c2a67b4c4499284089c370f6c70d533b8d5a14fc36853398bce07dc2e2533782a2047299ac04f082e00b2999c6190b014cc62488474a24f1b14893532f81d20bb27efcfdf0c4215f2996c8650d994cae2fb85c4a653489c2fb85c2a64b4c4403b844326494c9e7db8220a64b08242e2532382d60e9240fc6ab0c7e17a42e9881f0d9d4c86368931f98f6217498ec6db0972213a98dcfb72633171479385caa62f0e14197531581b60bb2989c69125793cd61018f34a623172c9138208a61f05ac895530d86020f5c1d4530b84de0f6c1d450958f8212fc2c9909510f94c2610e86c5231a0d842f3836b0d9d3dbe2f386609c3709bc7b74501a31a3c5421e85011c3615fa983c6071f353ebe34482ff1f5e1602982c455016618f423d5303807a01a401d8067070a0ca2980c02b07e6425a97fc16b05f6422214ac329052a006c0c2857ea2b7456c918500d8caa463410e85e720194bf678a92a7231941e62279078a3eb47d433052fb8f4621da853d0a71f354be68e8900f2239478617983ad23c14bde1b686af0d9d17562da85d4800704e400150ff889243fa884c6e522114bb631392eca03b189c80e51ed8b0e47b28e1c13b2385424e35b9092a0c31a8483050cd8b1a4332829c6e520a547ee35a91fa84d70f0c13552b98d524ae28dac1332369477635191dca36309448d851a9889246a21a3c6b9068d19d63018674a13f1a8484f50118b0a4042977c2f525dd425e3299096a433190490c52e182964b821aac14906a940ae025902a8ef303243bc527d819249f22ecc2450bb1450e1159142a4d3036c9345165818645928dfc231237d48d631a9234a5d31af497452e382964b8a1b3c3c506cd4abe0aa928a802704540095249848a4aba8bac6332469175e21e85d690cf1924433514f887245d205dc0c30175452e064914ea0e303548a549a38c4e268a429c6a120e1211e35888528f4f04c442342dd818e0b7492487a6a3bf08fc8ef409581b6025297ac0411a79494e06b9252a3571af48d550d18d464342979c6391e394bc621c904c9ef707a47bd4f77886e3dda8fdc3cf23f621e2977c259079e0e3a84bc6bd212d4bb68619218a5a70bfc96950179f56405c0b783a6a03b429c90c4801827a20025c5c0b308aa2e2c23d862302e205d41ff901ca5d71f2443b86eca447078c0f0807884d71a8c103882f244609ac133802d05fe044419851638bf218048b152e98b3e46aa973c4490acd408e1269022a5cb091c10452e38a5204ba970c3530a3a04ba93cd279081110c621880d50e754b7e35085c8a5bb11142b152db8c721bfa1aac35507054b6627684f50d154b5e06d80bf012a025a8bcc1430e8d07ee8bc81faa5070aa4933405780ae014c94152b58f5a1e227a9c0e32569026e1278f528133026c04c8622a5ab039c25952d385fa00b2968c62d089e118a815c1472055431637290c4a59f195c1f38720a59b113423152cb9f46198a8d1c43908350b3603891a2858b0b3430d82c4a5930f5c87a52338c6648ca963c8850e114b1610081f4a5870c0483d52c1899e16642bc52bf8cfe0d8a95ec6b70a7e424a90dc6890aee486a95dc62723a14ae63479210a56f18443934f518b363d428b9c0eb22e51d5e0988756a53f40bc94f52b588de02d28c2c75f24cd04060809184a56701f49594f338c6a3cca959c0c3014549e631a85c4a2af10ec03c4779810a49e214ec7bf06f50a4e0aa856680370a4c30b829c8027008400d8013004e455a092c1250ef2104a958c1550fa117662ec85f6a55f176c11152ad88721062955c15707094aa69168208a54f10f420c51b7a36e0752952d295020d4a8e1f6843708114a86067846101454a7e03f80a2a53b094403c529b899215fa931c7bf0eed45ce098917324c54a66121837ca52f01f406180b8a52b1d9c3c281d4a5271b043915291899215ea947c50f056d4a361288386a51711142b25191808e4642944c1ed06154a1e008801900f14a1603680710aca131c2b345d5909e208c2ea528380b209f48bc81fd0f1e1e443a9876b014200140845281827245da93fc08f0122188a001c03303be1e143c387670e8e000c084527d890602e2915c23f245549ee3c381d4a4f3120405c474980661d2293bc033027a10c43a45275898e14e23e8c03901be01e21fcc3f90fa21f5a939c3e507ce087a938c07300ea176c2fb5261845e4982937c7450f7e0dda400c10910021552936c025017d3d3e0388f4ea4d708ac0f381fea2df094412485c4856f04c48b74095812a0adc05f50a1886e) (ReplayFast.packedGroup 6 0x18cc646881f14960d9c50b837f06da3a8a411c81f14962a3417a88230b0646ac5858ca915e64ee49ec89cf15fe2c341069363282d32a6411858323562c2c2da881f14960bd436e91530bd22c32411c81f1496208c57f8ca90b3a500c97489cf16162c341e6820d0bd23b6472d82450449174e10685d2904712e440f8a4b05ea208c80a8b0b26c61fec76987230d7e4af2769c81f14961abc2cf8af327662b52411c81f14960bd436e8c8d161a3b4c8d58b0b0b6a4d8c2f4882322a6411457993b9139d3b4e40f8a4b05ea1b74357869109b61c3c2cf87130aba2bcc29f90f110163c44561863906ce285c1bf836d264132a636e84db0aba32a45794c8d991a3b4c39591fd903e292c0b590f5142e0dfc1b68eb69dab05fc2cd8fad23f932365888ed316261cac40f8a4b0d5e1a4454682f5079e323476a816515fe12e487d5155871a20ea87dc6d7109e214443e887122a93b4e9f994209953207c52582f50a7e12dc35786910b3a32a4769883d0e9a1ffc42d90fb06761b429f9c6bf283120a63548fe48a6f1a6c2e5853726211a7e34f83bd10511f0632087c0a75b1b6c381887f27e621f28a9c691096e454a9c9c74d0fde216c9d64f4195fe2a341e08f40a15f1c0464e49a18c5618a44d04f6d90a2202c2b6481f903e1c048578c9d8e5e1bda432c59515a9207e58983e5103e2bfc2ce9392903f42bc5868f6d1f7a2a3443289cf04be2b5432186dd0d22136c25c8451103e1574579853f0d5a164464e936b142e0bcc41c917513260b941698c6c993b2c3456a8ac3095212547888c9d285d207e56a86430dba0f94360812d25d22c2c2da86ab103e506c41c4f6d8c5618a44c992351585207e17c8f6d103e0da2432d3572772160c432541b85e6285a432caf3096e14fc35692bd1e2a46342058864a1e312dc348941b21e22c2aa18c651089a20d2a17c80d272b11449ca50afa15e2c42a16c0d3285708f47f642998c360a6288ac21706c142be26d90af0aba4454579853f0e563c0a8aad1550dd150a692981cc9dab136c2ae872b15e614fc76a5427a66a50961ff83f4a15f05948574fd18c363f42801c3b104b218bc80150afa22a2bfc58986a9215e2b5282dd05b1f01508e12f8394a843507495e541b8d5a14fc25b87fd0fe614448568f1690cb179c4328510a2930ec48a4511587ca4452975c3af25d54456a0e941a9f073e0c88a486590ca3c5aa0dd41b257b1a445868af316164af456a541f8d82501aa0ec73120294cae10493252655506e36094198e624f72934c24124d1505e41185d2a76f05dc844464b841a192c9db54158d8e133c096859b0a69503e2cc9356a507031c941536f86064dba9ecd3d9240905960b68164a7b305b4a0752c1a58218649ec54138c42116422d925b0059504634d85c4a81f18642c0540d82fe0592a04c6bf0d1505962cd8164a5874d4496154078e621c8a7a0d4090cfe4fea37dc1771e824d1438b86fb0cfa19fca03540b8b06442a2c0c4cf0b321602a04d4070cfa4feaa03c177074e18842bf5405807a00ec19854038cae481635f9204a0eb41d4383540187521a0c39353ff90ea41929fec6c322114fee39786faa7f3203c78853f78c5a4be29fac17f26154fce4288809220519e636c86789f7b0f047de53f18b2642f29f7c64f1f354c261f09308a43b05dc90e51d9a3b221aa9f6c3e11ed94fae33f82ef0dfe0eac1c753e9895e3e828fbc7c523ed19e633a867910a21f248fbc87f23ed19d63058674a7cf073c0e58093017d4bae9758848a59305ac96453e58882159a9f1c67d0a714f8692981c885c7090417153738b6a11449b953df8b3a3c4a8c7c071231d4f762cf8722a7b705dc78c53d98b323f8a238c59d07be05fc23853d78b3a4d9a8a0c06b00ca12c48a04f1387ca3c4a9eac3e50b3e3c4a9e9c1c70e2e072289fc0eb026244fa9d9c53f2765482e24c858724164ef29e8c3dd20f54f3e32985dea2a71ab48a98f168fc31f8496653b98d7e195c9dc53cd8b0646aa40dc83310354f2e34d93c98c66172a9e3c59f0e4d4ee62cf93b8a78b124c2c388071e214d4601f803d0b954b0e9619350a7870f7c9d453c1a18a0bec268910926a205cc10184d28a631afc2984f479e8e3c429dfc3df20314ef62c38f80a3df179c8f753bb8cae4ee61f38726a76f10342ea53b587ca04b42cf81cea1174934845535f896e4d7a9d9c40d0a214ec625b90faa75f16d43248451107544662da9118a75b3c5c9d5d39f09c14ea60b590f49f5f3ebc345500d87c240327d7c2fd1f5d4e9e1e19076a74b12dc87853a38c6a11da842c2fb21094e862198746a73f179c1fb85c2a73b0f6c1d2539b8276138a9ccc0b305c94e5e226883aa72b194441d539382da402a9c8c47f0ba14e3e026804f0bc91e6e107879b0ee91bc635786f0a71b1dc43be815ea7171abc17884dca7130efc7f945d38c7e17a435585d2a70f0eec7f9538582ee4d129bbc2f126ed40ce81981d6a27f44fc090538381da041a9c0cf7303ad4dfe019803709c94df62f486ab0d9d4dee31a85c6a1e316d48785043805200ac821512787c2449a9bcc10309c54dde63e84dca6eb133c34553738c9220d29b8c02b07fe4c429b7c30500593c5e3488f168a6f48ac1818536a6771a4499d53638d224d8a9b4c64326d14db610e8360a6d718e41b34f178d5a)) (q (ReplayFast.packedGroup 6 0x18dc9a8868f10fe1fcc36886cf0a76179c87c85c520c6170c45b8201141a1004316856b142a13240bd84fb23de15fa18ec397063a1e4a1cbcb110eee0c7457d839710fa2024081906921f62b2a5bcc6a124590e5e18e887f0fe6287c349883716210c7618e8b79063a1ddc8c38aec863b2c4426d831d023621f47978103079e0bd448c8fb906d60ca41028207133609641cb81590d4a046c26384fb032e066c2ac855b0fa13ee63bb84db063a046c3528589098e1abc7ea887d101221fc3f986d10da619a42f38fb920c62b2a18ec7010e561ddc281833506fe287c43e8f2f10fe1fcc3db87b1079e1abc17a86dd06da1a4c8f08c8110a2131418e47778eee2c425bcc64b16f11ddea058777160d45562a18b74906f1abc57d8837143d1dde3bb87938e021cac57d879315d91dde84f86af09921ddc0b687010e5622040819154a4ab06c492a51558dba2b2c56e864d092612a458f8ec11bda328c3149154a817059458353e98ce63ee29cfc6691f714e5e24c8662a5ef193476951ef8226504a3bbc60d23dd0c76357836d25ee0d0c1a086d1026e048c11887770ee21d9c08481e7063915e61e782f50af143ee351811b080e418427f84f902ae1a241964579a1f612d472d85790c02502a95ad2b503a942a63509063080e179c85484f6a6ef095472d510b8b12442a232c65f273e1192983c62d272d47de080830a903f18b42b5d10b20ca43ec2b5886b1e3e3d2c40f51ef8896396a8ecc3b106dd466e30c847aa30f1abc3488c8ca2c718a4227849f23de197a892c69325ed404e36e82590c5620ea646c2f50dba162425c8c8c906f150c41b4f7581a23fb23c9c69f0a921a4435782f50dba140c2c684b70aba505c809470b888213fa130c70b0b2a4fa2081c3ab02060dbc3c982610ceb19d450f44bd859a3dd2130c3ab079e0bd435791f70fe61edc3d8826106da1a4c97b831b06320d0c1a0823103ce1db43ab41e783ce12f2442c5430b551e4e1d5836f02064c1a33cc5350d863dda33ac3c313350dbe357836e8217434c085436f8d1e21e2131c5891f7107fe0f3918703fd040e1e2826302061a4c33a426382061a4c1d5825923f619341e28a0e82070eac1e782f50d5e47dc3f987b10cf212d4131869d06de0db4081831a86df0dbc1e28675878e25f21b7c3ab04b24bbc8fd87c90c9a22141b7901309772b542c48ad286df0eac97787c9110a404c2c186af079e0bd433c84b52335098e1d583cf05ea1abc8fb87f30f6e1ec41b7836d25ee0c6c18c82630da20d0c1a0823103ce150c25d87a70eee12f63c981fc89770eac130825923f61904574436f878a098450841038da2040c7ea426387561abc1e782f50cf247dc3f987b70f6209841b692f706361b441a180eb086a141c4004261a3b20eac3489125079e1abc17a8913122e19e48fb91630cea12f425d87f3143e4ddc58f8641246247ec440826304c220cc1b790f8a6ef0eac4cd930784b247ec3268adca5871dbc92351d9878a4762794c58f1e5147661d58675078e0eac4be825923f619345075189893216aa385c64d0b2a1c2a892c6af10f141d632685970e1521e617a83cf22c61bac43c9418a08b1b0c32a85e091ff01bc0368382903f4c1c1cb46fb8b6a462482244d389a63eaca13802c8df30514097469f903e292c325c69f0c960f0434f86fb0df121961b691248d3f192c34f91d907be2c4a37dc64b0df60f0447f46fb8c961a7c1ef88ff0df62bfc58986af0d3e0f2c9618ac310ca41d2961c69b25b523fe395864b07be1a7a37dc64b0df6192c48188ff0d3e1cac38b8177268d1bc635192c28c97192c34f8a8d0dba0f2c40f923307560f1c1e28993142e0dfc9bb91e08c971cc4588941b151a0bd436e890311fe1abc34f83cb0d220f9c4e7825f0c962bfc25c86f1075e0ec450b899304d62b0c316844f161a191465988388c972a3417a86dd2582167457990b9096e2c2c3258ad4a6ef4ddc3e2541b951a2c4ca0d9421075619d41e28a16a843506c39786f8a8372c4c8ecc69f0d2247645885419a2c6429a8f8c4b921f521e643586071e9621e28ecc3cb23fa2c328adc65523e110c636187da86df179c399915b0d9a197c330837106de10c287dd0fb0bf6180c8ec86e8a82f21fc65688509fa33f445c554038c8240729aac6530d7a4d529f9c2f510454d7e348935ea6ef1abc1b69376a7b3189c37453b3887e12c29c9c24d1ec94d8e40484b90ae6182498e50a38a7e1a449c947db8b864a8c851400f8fb6003a9a6c4cf220d19d61b683cf05ea1aa436e91f70cea4e2a72dc3cf05ea15e42bf858302b2396c383534b84b247ea881c20d0f8a1edc1a041db889a197c856848883b321c443588511f9e440a028c1d900a2076a990c5b526414c8e8328f951f4d4c862f49152a63f052409751fd8c824bb27a0c25f2861323680993ad10fe180c428482384b20ec48a4900f071d1a7e64688230d3e1bee2b483891e820f0437d469f8d3e47f441152bd84de43c61e093228d3f2bfc3978823191a1a7c87883c1195143c6579853f09b6157440f8a4b0d5e1a4417782fb142e0dfc1b6931f267532a60b583a28d3f2c344118c8d103e292c48188ff0d221afc34f8a1706da4ba49dc8b0b2696273a411cc8d103e292c546882316260f3c6544ed988aa3d42769c44d2699396e79883969953) (ReplayFast.packedGroup 6 0x1fd63f9811b0d4a1a3c27f90a907ee2b3458987f515bd2dde7cc922b0bc11ed60578389066a0a6c373872916ee1ed41bf864b21de3a7c1e480af21de192c34782f50d5e288459092bb0d4218dc43887b10fe60c6499c86cea1df0ebc51047b585362ddc352811b098e1b9c39480af09fe2c4c59084070f6908ae5bb80af04ca2474490820683ff08ac0ff50cf8db64dca855d40f25f9428e31a9370a0e7162483950758d6641d283bc6bf27b940c634a906490b303f497046ff878205dc1d3867f0dfe2162187c693061d3ff633f8ffc853702bc8188b26840f18dc1e1811b21a2081c14d9113080202a49695031815e0cd43978b771f960f14325837f1d6d3f561e38eaf8c763c725bbc343015e2bba41bc7932062174a37dc2f522061e4a325c36d1441185635e93ce8c17202c40888510f92182c1ca457d8bf64742288c61502da15f21a1c3430a22136c325855d0a923c0a288c5110ad71b9c39845118ad6192c2a4834309b6157428884b7066a0dfc509836d1d5d15ae1a18511096e1d3457d4511a0820d0c26d855d194e1a4428886af0dba0bd442888710df5144682083430d22136c35782f50dba15ac325855d16ee2c7c3989321195a2c64427851110ba20da5bbcca70d5e0bd436e8fd48e9b0f1491945118d462ddc35e86530d221abc17a86dd109e1d348a987fb0fde179c27093cf0bc20fdc20585c90a22080c102858324e646aa2b5d0410686136c35782f50dba2bec34d86330c961574653856aa083152434f4fdd901220fa7eac69b0c6615ae2a48691109e15aa7e8c047008614525bbc0af0dba0bd4357869106862bf425b8b77164e1ca437d8cb321dd2dde057834315fa12dc35782f50dba0cd434d863321460d9c1bf8a2106da31f247cc63326a123d69ac86e31fa1214e03890ce8fc311343f047f589264b3237fc6150dfd1ed62548ef90932127c59845b38c7e17a45bb434382ca0d0a2bcc8170b5510c68078792872f0e5c40543718c86126432f43438af20d0c34886af11f223d458187b50c9615242188b070c4e1bec439887110ea2b4c41987f30e7e190c24c8f8b0da216cc33185ef0bda0dc47ba44318c9612d42bc83430d5e10c458085e91f16218c41385d30fe910c634d85490af20d0c35f84db0d5e0cd43298f570862179c7c587f31032214c2c18fd50b55214e8d583cb10a61fd27eac49915a5214e3e2863304be4faa218c6330d3650442f08431047e07a49b5923504111f6e0a892e68f6b15e41a18b030d7e1a4435782f50c9615243da85b50bf6180c58086530fb62c1c39886fb0e3e21d456985830e7e46223edc57906861abc35f84db072e1f6c3fad3b913990e5e319869b0a921a443e987f3072d1f6e319869b066a1f14422879307564b6c3ed8ac10bce478a3dac6dd0d221524428874d10e21fbc42d86fb09c23e2c58387af87ee179c83543438d221abc25c86dd05ea0d0c37386fb10e2076487b85830c961cc42c390b915ad1bee37486ed20ca440431383af121a242450d899704d62b1a1a1c64b0d5e1a4425c82f50dba0d0c58f87310b3e4ee485c89d70df62c621a1d3b90a921abc34884b90a060bd436e833510a61a6c3198e5b0b6a17ec30485b70b72180c3fa85e71f16218c42e885b0fbe20cc40487f10f5e4d8c3da93bd26fe1384271815d02b60fdc2e581f723be3f541bf8fdd06da314c18c804507161cd41a187710f4d3f76506916314353f561038ad922c619847dcc9c505a626223fac4db0862170c5628b1507ee127c3fa4e5b8a9212e4348931d0ad52dde9018f8a90a70cd49b5837f246645d41d582e510a631f4637836d1373286c4df82d312f9214e25c86910d5e0bd436e931d10a221743e286d10f26207e1b689be8df717a437d4579815e2c2464e85788f270bd482045798af202bc59383ab09721a4435782f50dba1e4c37645798af21dde3948ec68af312e434880af0d5e0bd436e87770af21e4c37490650c4e2d0a3bbc4b90d2202bc35782f50dba15e41d783b10eee189c374879390e221443948cb28eef25dc4ba8a3d04d626e22bcc0af164d15ae3a6885d0fde0e5e9d58f8a86df03ac89e431d84be0e3a14ac6291fb9095658685891605040e34e93fa815f02bc1e786af1f3619349188ad8815f02bc081923282f72ddc2a18b70815f21f439e83cf0d5e0bd41c4831d0d1e0dbc8ec80af1ee205ec4c691f120ca26441cb898882f71a3c43f87f3023605ec4c8881f1312101c83190ab09f105ee347887d0e7a21fc3f984c9215241944c440af82f60c74057856a822f21f439e9064815f1a3c43e873d10fe1fcc1e786af05ea1a8c31b90f926a2179c367836b015e045c40f91f111de09ac55e40af82061abc05741178d4618dc9a888fb20ca09ac56040af840e0ca408b90770d1243e486884430d4618dc9a88295049e02bc9a9845526ee20ba057c01f08b201e472d80af04aa0a6a2b5c17b063a0dbc1d7868f10fa1cf41e786af05ea28448f89065142a28341cbc4550af105ee18e836f075e1a3c43f87f302060f3c35782f50d4218dc9a8817b06d61ddc45b8397103e28347998407016642a4100847b08ae3f0a1cbc10305ea1abc1e7836f075e05ec1b587770d1e21f439e887f0fe615ac85583968eef046c87e439790fa1cf450a8853072d15ae87c9063072f4194506417b8d42)))) (q (q (q (ReplayFast.packedGroup 6 0x47cc55b839f281a03c449d8b950b2e2daa49dc3c102ee160c9a240f1976225dc4ba80f08cb3012c02785388af70bc41b684dc873f47cc5908ab70b063f848f98ab707b60f5c1cf817f0b062c5432c887d0e7a24ec4b4896b0af524ee0bf85830b1e24f449d857b9f5a4d1c1d5857a8cb319642c78a631f8227aa32cca011f8229da2bdc57b16c6165ca068b8c8af716342c7911b16a61b8c9a686a116910e7e0bf85830af6173434484cf09924fd432c8b2d12b20e7c34a8b490b2e2dca4acc9590b2e24f2596c9570b2e24ea1cfc58302fe4d141d584cf0c8e1ac4371921b073e0f2c85386250c5a188c22a8b2d0b2e2cda55bd1f3156e2a842cb8165155547ce8f983df152147ce54885831fc111c60bf84710d061a248f94dd78a1214346eb48ed91da23bc03c5205867a084a8abc04f22ad4506310861722813bc62c5849309523bc22c0c5810c3248129cec4931df14e6e80d92fca723193c38252bd87b64af27d7c66b0dd51bee35186e3099e166435f8fae897b12f40ca46b98d721bea3a0c741072945861e293fa8e0b1c149c8866b22c14e467cd86650e094e2e1e79218a70f189c37553778bca17841f892a6a6eb18cc39853739faa1cc29b8c6a10d821b8430b826504e23f0c8f4868b262210049b7536d8c4e4be29b1c6a323be087c121832aa6b30c1c13983a8a6a73eec172533987fe11ea999c40109fd439637a90e50cc12eae3719374973741045d5853d173542160b5908496bf2d645af4087810e295298bc6a300d200f401d8067262d4c8628d855ca2c7458c52645158d5a1b4436683370a29297e2c2858b14bd4c761a18a84a5c3167c966c7312171386670c822487730f7c1dc52bba576293a952d2a515114aee1a18a90a54b0d0c523529d952a0d0c52951f3a6661c9a434c37123e63d321cfc39f10d13d363568f4ca40f0ec44ce4f418dba3d022a7c54f27361b5255cc6ab240d2a0655c834315010b8e06d82bb05c5145628a85e70816185242fd4151f0e10ec42f527787a20f4c51f4aa787a647f2533caa7015e299a858cfcf216149be9de84af895e44ba16bc2d905ae49ba384cf950e1121e61d888788ce30f4438446078e121c1c3038670a46b16749dd5203896e14f42704b998a7a2e62646c6b5191947be35993f0a3c7190438451db89321ee44368f429f073e0c3dc51d9a722197a8cfc4b90b0e48328c4c0ed230f04e4952516b8c4e1ee2273c67f0cf64db201bc033006e139a8b1c343151d423e35586270bd2423a89ec445246d44be32685950e05408e2289022a2070ec495c50fd81ca0bb287bd12f0ead42562408dd0a0f3111c94e50238c9a42527ffc4930b163d0a7a7c4930b16117c26d853d1dfe3bd47a788209feb16343598fe49e7705b479d4ff182da3fd2659c58b1903126431385ab10da1ba258dc3e5283d247e1f292928f6b1aa438147738e1221bc43e46ff8cd21ba2325c7730f32467a2b9c07d016d1316144922a8987110401f804901b6408a085c13d01da042a18cc0e105d909760b5930a84b7179c2e3408782122a5c0438b2703f30f0491940f1a7b61bfa043c921123a042454b8335010e2c24078938706fd03c60848a97010e2c24490891d270e192c373872b1d6d021e56f80f113b219442b98a2105e2192c19a837f0f6a2b3434786d70dce247c48d8109152e1abc0b581f916261cac8748c811bca21cc0ec87e9260e1314261825d1726021c65941f984b62b7a078c57314420bc432587b5159a18b456f868f02122a5c3578b1b07560efc375899d10e21ec418c81f901e2096e2c38b1281e318b437588730dae247c48d907903b203c433984c31966096c7698643164132ce39b878102bd2c6e0848a9715fb09bc0b5939c8ae71ed45668adf02122a5c1dd8cb31c360bec1dd844d0c5a1a3c36b89d921ae267478d85b50ce62c6c3518fff124224747d085730b2205649fe8afc99671ed4566868f10e641923dacff1133a1a3c36b86e7124224740848a970e56440443887b516123fcc8e79387075632cc577864b271628823dacff1133a1a3c0848a97162644044358fcf10e61b9c395862f15be1b5c19a8451277a20fc5778afd21ee3adc3da837e9fe3248448e8109152e0efc7f98b0901662b7c3738b130e56161c784816b1fe2406287dc63d04d20efc41780b3080e080480b847aa1ef0dac352864aa1af05ac84450a9819e49da352c3bb02361a9486b4fff901e4ffa74fc4bf0b223e823fad0cf10d51ed617d86e5242e2c6c2da87b50896115478d8b0913b2161c2b8815926151ed67d48b090b0e11442b88f1b02b24c2c4ec45079e66101c8ed44c190661f1a25ac5911ffd10c67b9810e85370f147e54109815e042414d868f13b212d4260899d0c5e0ec421886ea896b0f341a180af15de1a3c17a86af21de28843c992f90f8a17f431687f3096a42a456644c1868602bc577891d1242081e1e1811b21a2081c889840122d508ae075874883cf113c41d4109815e0bd41a186dd07121abc19a87b505361b9c347872904560dfc32590ef19023a7c1e4827714422bf459092bb10e21ec43db87f310a20c6418d91250da21304283813d021217bc1a281e70ed908ae14d868f015e2c84313822b133a0ec4375887310e21f7c0578b210c4e0d0c57786e70e521a3c17a86dd0d5e1fd425a8cb310a1) (ReplayFast.packedGroup 6 0xbc4414820b0da2160c1a2853b023e142c29a894485af14b443887f312a2243c34780170d52179c36783d5127e22cc017c52d10e21fcc439883307aa25444af862f002e243c34786a911b600f401f830d0d4624d48d785c90c6a179c36786cd005e236446986410cbe125446a402f828600bc05788c5110e231c2a6864105ae1982296c95112be18bc487868f0a5915ee4a8895f0c5e243c34790c312a2257c317890f0d1e15ec296c6eb075614b44a8895f108f3cb4459457b802e254448783d512be1aa446d86d910e215ec43887f310e6209c00b8951121e3efc1ea868f0d521b3c4238339118515ee2da803d007e179c2f485c90d46231c4a588bf076615ea1eac3d510d63c7c49543d592a2257c317890f0d1e1bac1d583d5128222ba495c06900ce0194035892b002e255c487495f911e2424132801712a2243c3478039007a00fc32086270c6e0a5c92d82d107564e1c439883304b619824aec6410c4e48424abc7b511cd254647c8914927f0db446148af9e5a1bac1d888ae926f010c837493585f64c5a498cf291e6e1ed2337c66f1fc9236e35088da924f127c8ff49258b1e1ed2491c58f0c9a484246dc067007600fc03588db207923de34e84fe802f005c47b891c91b7131c46d49058a861ab436848f780ce00ec01f806b2772236e2b284f8919312fc8f6463b8c4e1bba296c9412605139e34484fe87bb19ec34084fe8597189c1ee4017923a0b2c00b83a5121e233442683431185005e00b890e87bb162c8ed401792120e9434f82cb074a019c0328039002e00fc034806b07ba202c438916b0a5a17dc47c84e712563c548558f5d12ca12e4788856d124e112c9d1452d85960e941ee887122d600f401f84e7231a14b431285c68a5b23e4034806b12e21aac2d98951093e249a1eec3a50fe60f8c1ee856b09cf139c1a188f911b5139e47c88c887c71aac2f48f8a87bb152434883dd07c6179c8c688f912e10f8e1f193571e9a1b541b589051e2a08741af88f90a5a25721eec06900ce0194035892b07c64d5c2a486910c4e1ee464088750e7e16ac24f83dd1e9a1b541b589371e2a0874273835f26a214b431a892287bb01a403585e7231a254449242cb85960e96035806700d2019447642cb85960f0448a891d07ba09bc0b583a90d0648d448e816b04de195c1ee94010b064444987863a859724741ee9111261e09bc1d28fd702ee160c165863b99c2230c47b88b32106243a165c2cb0c762452165c65700ca01a417681bb059524be34792088ae701f406194150ae524ae4978079126a24c42c1892f00f2005c1f0892b025a255c7c3841b231a254c9464935925e01e42c19357127e24d45d5895e926b24bc03c858326ae24fc4b6858702ca259a498c93512c6163c49849578d8e0d8c1af8689043a106c29c4951807a00fc31a92d6926b16242ca8934925724bc03c858326ae24ac847858326ae248c2c1896f26ce2542495c92f125601e24aac26505d924ae00b858326ae4bf490f895f125625544ab88f912ba193424a8a7712b5487e2c19357211f423c2cb88e692df487c2c9896ea43f487c4af52d78bee171a90fc5951255423e49f8bab8b1625b24b7c591127d2586820908e92a71b1c35182f9175523e634d88f892831a8c17c94048c77099431d925a925f160c9ab892f1282013c2c19357125e01341f08f9312c2162c4b74933809a01243108619059d24be2c192d707c2487c4a9892f0b2605b449949538b1e165c4a952d7809e013402585830d8e14e434483e106d149b606e84ac82f305e4184930aa4d3037421c926d0835177615d92690bba4b5a925c0310082492aa1cc2a905b550de7be84eb09e61a2a841c36d21051e6e3cd8120a86b03440ef5433884e3faaa17c42b1fd54e069c0810ea53f4a7c3a1542781da1d22a10cce115c945ce19d91729ecb09447b2541f9eee14e2a0dc5390ac9506619e917286df04c41b742dd80fa0b72a0bc43f22f3039c258422b826208aa3b1c79d0ec540de2149178969f2d3c81b5415a2da02828dbc13301de46daa09c5cf151d4a2e0a8928aa823031c1559266a81f03440ea540d80fe0334050540b90ba1b326fcc1571bf14ffe11d9190a37f01f4050400da37e173c0068412a7fb030c2b953f585160b929f8c13f01ed4fae117833d041d4ad606892b505b54f76024804d059d4f6e3308fa3270d434e08780470856434a9e7c0c5275702dc5c1c75b0f060752540ca8117054d368f98b20a68f01dc2b35345810e2c9290dcb27242743bc54b51f393b20b4c4ce504b90a6411e22284b096f72dec587502581963f6e09c81d496f71a7c5bd4fad8d3e2b92596cb4916593cf66b98d690556340a6fcc4450acd34fe222902499db189c7d94ce99bf2336c13e8e0899c31a7c5874bb1939a0b4c4c84b959c6a3be42d38f0896d73a3c720827d19ed2d26033904b07ae3f6c12192c9070d2cde35485890d2241048589212965b412c1eb8fdb04861b1c1809047025a4b240b5924d249e4c2c1d4922304ea02fc0e34ab7a6de3cf253bc62d0d1e17a48ff906492ef34e42438ee692eb1a3c847496b9df63bac2408d3e899f1afc26786588f6b19343da49598ca61af49c747f584b218bc3fa9100927b294c1e689d6927733846768ce9069e090c10f439f873e16342c98b9c873f2e342c48b8681e3)) (q (ReplayFast.packedGroup 6 0x22fe023903691771a7c53348b98a063d3a459c69520b522be34a919e87b3011c1ec4117892a045a454c61926ed217e2cd885e8d730f3435c48a58b1a42ea083c131020d0da632b8368913f0314933447187be11c244ec6a32189226e35191d491331a8c8f4432b8d460caa198c6a306610cb6351832c899f166426745378c6614da2d9c6ab0b65225e31a88f483b31b6c0ec417ba08205ea447c6d7260d222e36c92f6910f1a5c97548558db64e52423c3ed25591f662c48f248e0b0044224824f20591a3693e85a72065131619384c4820f03ac083450f81a650ca004c13101d6143c00492508c031cf479782f323a218041c740ad8022101c2668fc31f5602b423d436986060f94136821706d20b3a2bdc141027e1b422a6d06920b22152296d16b1f2a3fd2285c3590d150cbe351832e86d34d5c36081c106d10fee17c83fa891709fca06440f802241e21fdc6c7223d0f66215803e86fb00c494f40098ec21f6405c8009081d0d3e1f5842507f50c86121814f06420df21a2c15127c90d0637282fb242d0c5e2069158862b01c403785f685cf0d7c88b8362854b0044786809a85471a3c34b8a328543052c28e856483b7190c41987e9092a076a10fc7f30f6e1abc1b691250682179c9aa4117889a190c244406b85560aa472c4069893e41a42c28fcf102a2212033c62b04ae0b4c14040658276509a01fc035226d00f635182ff066100ee8208ce10a7a2ab201cc49f092a2a7a00dc33b24c9005e008811b0d460cb48ea86891ff9004600b88cd002200fc868888f003625441d8852d12a20044351890f0d1e2424375864505a6045c439401b802200f401f8625235d005e28580118022237c00b85e70689005e484852d002222cc47c8645122a237c34b8627002e223c1d982d327b5005e00b806500d20bac01c803d0c7a450414b40159a823b6c1578e6c8023239c296806700221254484401180ca005c034801b05ce01ac22f84ad002202fc459803900760b4c152827d002a32f201dc63104ae019400b806900360b9c328844d00d6117c25688b311f200ec01e8c6b1aca38e46348317062a0e04769884310e6198c375897280cf006c47c8897043e226200ac017007600e400a803d19823374671831305560aa449d401b8542006c2498968803723e415089730c5a22cc34b86d70ca20194035845f095a006c0088017017e019c01d8069054a0d3c67f8bf106264194693887310d64c1c7a082eb06fa236469083d9054634ba1a7c2a111f225cc31688b30d2e1b5c032806b08be12b41a782ab055a122ca18886b20c9122e00b806500d20bac634434f91f225cc316801b11664be49df88d8854b23e44b9862d11661a5c36b865100ca01ac22f84ad0036004400b80bf007a312468a906510e621ac9838f41055a23641ef8e3c8543087c4a842218c520aac15682952862210210fc62911661b5c34b86e9092a18a4328844d00ca01ac22f84ad0036004400b80bf11660054034887310d61fa441986630cbe179c10f848b17e2102ca1886150542088468c421f892a18a400b803b002a00f403482ab054a0aa4a188c5919122ff4624821f069e0c4c63c43a58d2e4f621d0c627079a4be216bc3131be5096e32993d48037006c48e420b88a23e449de401b91f2006a08bc833007a00fc9a885c90c4a3dba00dc9150a5a006c16b81170776250208bc1171212190412d82d304150d1601e803f26f5082e3138039007e11d424886630416210a12dc11705ae096c44742d78036045c16b857a84570ebc382401b822e0b5c48483a100360d1480182d3045623021a2c01b0742045c16b8017113a0d1444d401b8742236c08b82d7002e00fc00d88a5113a226c44582f50d6a0f3c8f893051151006e461811705ae24243208039007a0f4c115901d05a20eac00d888e8743045c12d83a1111d0b5e34682d68743242429682d3118608ae08b89090c4e190401c803f1f8208ac440425b802e019401c803d00d218f413482eb052d045e296811707a6230c48488db0a9a14b408b83a506021a541e58641007a00fc1d0888f02d60b4c9868fa50c2e096a08bc8db1212221c46f8847129e045c918484791be211c2a68909206221ac78f92311f3a1acc5a4895a910f1a3c34a894e8a9b005c44f88db1212153444388d711821a54553488787a2211e46d806700ca01a403588ed1212190434a92ed118515364848627115e15341e888468a9b221c46d88d7206221ac7a5854d115f2424313894107562334382c3d10e09221e484862711a60f4438292f90756250445c4879893e3be22e3c6b30b8d211e97c88b28e0b097c9c846cf87621c122e3c58d0e051536466854d116515ee00b890f113e2334354900307a2223c9f7887d1e5e447445983c3128115361e8911c8a5b005c44f450b8d4640fa26fcfe509bb3e549ec43d5890e45921c1c12d06bd0d1635a887885af00f401f86350b9508ae41993310cc5082e39e8846805f010c1154017805e14b44358f1f10e21fcc3db857b07aa005c4a8890f0d1e236c01e803f05ae17242e3867b0cfa184410588b30a5a21c43f983d5002e2544487868f0d520d1449f86d0868b25444af83b307aa01a4033802f070614b44388017121e1a3c35486d9007e230c3d8836d05e2137418d84df18e9082e35488c5128e22ec4a585e106da) (ReplayFast.packedGroup 6 0x33f46f8807f01da057a1dbc11b061a0ca40a38f551b760edc6c89014876f04241db86e70e52376220ac04d05a2046c3518d491ae2069c68082ab028e063c661857304fa356c11f91df245e170c202895a828f051c026889b065204bc11f8f5523be078c8ad841500f1002e3b4800b1ca6136c08d8d6b0eae1d943ad830d1a623a940d181ad1bc64a0c694400b8ed2002c07582d11c8e0c348e1833d1cda36de6c88da7878a1cc26c8d2330e61002e08d8d610ed20b44723830d001635c419e8135061a0ddc3dd876f0236048407781a31a99002e19e813500160dda698c33f227d002e3dd8795054e4fac005896c8ed3046c3b48d6b1a9234c408d87691a9206a47d7872f1b1934c608d8d6105a2069c68082a91a3606a46b84d1b87960ce416289c08ed30c3426d8d1b1b6e394c7d582a7034e34a4063819f1bc603b493387690219346e75c830d09b604ec08787650eb6346c6988da71b86068c0d68d912506341a698c1a91cba069c0cf8d312506379a68dc3391b4e069c0cf8d1b2822377a75cc2d11c8e0c3426d8eb91f4a3eae75281a91b6d3ae61688e47061a136c1e58fa51b6e394c1538eb91f563ebe36082f906c13eae4e081a705893ae635191610e5a3ae27d2c13b2382043a7cecd57005e367a7c6c5650ace140c26d82b69f1310ec2938edf82961592739c18d09fd1cae37086df0e55392e2c3858f16111d6667d8edf1bde01fc1f587589c8f392c723823b045a394a723ce4b1c8e08c47394e4b845e08f411c8e4a86a30d4498f4b378296255a52dc23d27410ed69c1838b0eda1f2c1da49e189722cda2e9cb4714b62d2c2e989e09f0f2c7424f8499165d3dfe2c4910d17e1142e78a92fd214200ac988400585520012243c51d0a15002624380089edf186404e4d35893e26223a4d0f70141120e09d874888c33be467d84611dbd11fe4b5848308fe34d27b6c71f03621c827b0c59f123d206624985870b56206440b87f310124e7c3684f5f8b0e150c4038e9e9a5f097c69748058972162440293ac9e9f0ff40164f498c5e095c36b84510ca23d2441d880d10e63e8433491009e9319cc333920c887b10f47bb93289e8f10042e445618b1e193431683b104b21584377866d111621ca7a0c4bf20fe3a7a79fc3b104b218bc7d7838e957318fc2f48ab88f5f18a441987df08c61ebc32f4f378d461b148f3440f82a6039c20746cf84b21b3a79ac6411e5709641d891fa89fb131c2ac84fc9e531b6c24f844f0cc6210c40493e90701004602480109e4b091c14482ec9e3307ac1044f118cfe1a2427b42238296090c1a9895704463dfc97185de801b1e543ea800c9de3111c2584edb8b0e3bea76ac53d1fea16347a447fb881a213c3fd8f888043008c0104ed39a1e37f41548e029d0307c42f249a9893e26a2721c0db00f12d7e7218eb30626361254ec04b009a0d7a010c02106152a6e026824500f100a6014933d08122d7a4f4c6450c8618fc4f44a01940212544f349a9892a26a254cc039153a2ad201cc0391536126454c4de19bc237b432e8df09c7b34e49fe8cf68c2f185c30893dc973f0aac2b94b5f83da172a5acc33d20dd2d3e5ac8b4e805300a4015830a8abf01cc2af4b4f969e2d7c5cf4e218c62079a6f9c5ff0cd215b26bbc60110f9357e22c845b005922162c28f4d0cba2212436c59d233917462d7886d0ddd141635688250fe644642e885050d9935067a3904e9a7f0db435786d09a5f191441a4d2780ea436268cc24b04a20cba68ac62d23d641a226ec4dd1fe91c2e38584fa99ff099c9624cdd8d8e1b1420e4cc1854e47e2644c27d24b131e606591b698b311bc2044c498186495a5fec031019a3faa5f8c6a90b121c0a498c58f126118061d786008af712544e344a781a61b44366857b094d206e32184991035201630286031ed91e6e93b89c1079e270a3acd2a108c21d62325c0ef02c102de56382d31389001e402858927f10016116864b0ebe02dc00280070f35049e19d812697570f7c8714b8b87a244ea402c589110620147e48ada956f2adc585858317552ade2c18ab717162eae3298f129717161c56b4b49a64e0d7a55bc5870b122b7a553cf3f252d2a7e93f80b4903716ac40d865e94cf0b4c99f41e78db6079a4b7c0e92472100c25849499c4216a477248bd867a46da44acd5f0b9e35da3fbc69512de1fdc9ec48899292222445e8207112912b621f84ac85074bec1414a33879644724b9c0f5266d25c605b8d3492df12e49bf496d826a0cec09092631ebd25a654183af1419259e155889e92cb08b419e83112385258e35b840d0c92164422884bf1e561222008c0111a7d257e00893708df7004437d495b8022488a4abc01122ad25460088ab6929f004487d42078022081a269c01109a5252e008936e928f004476a494580224f024a0c011271124fe00893349277004479a493580224d0a495c01120552476008901684d70044135491580224b4a487c011171524260088ff28137004404d4577802215da47cc011221123d60088ffc91db004482948e78022414246fc0111e31236e0088faa91b300447e148d780223d82016c011005901e6008807891ab339474484611d01234e3709408919b0b3441047098e124e1a463c011088a3e32090c1350241231622f8ef091871614907450f808e143a460c0c72871))) (q (q (ReplayFast.packedGroup 6 0x197487084c70236466427c90a10bc61334008800b061a136c1a887bd0f5a1b9c3bd8d9b1bfa173c713477b806608ec068813921a51b9e4a48ee286ef004408d830d09b60ddc6c686e71eb50dde008837721c2131c08d919909f24284266800b061a136c1a8877b1b0e1b9e37387cb9dee16a4780435186a206dc16147ad8dce1eb23decd5d1af6351c6ba85cf8a1a173c57a47ad9b3638747b38e2701d614344004767809a1ef21bbc0d101aa38aa008c01101ce411c1bb8010853b09f405241fb818e033465c401180160a7419183c505a2046c26d919303f611140ab80110962030407181950e621f2c3d687671b4233a466d87bf1a251d9e26d830d0272043c3b38785018207523e5c157036a06dc1c283530aca3e247c947ad82ae1cc42b2934918020fea0fdc00b053a0c8c1e2811b061a136c8e990e109f21334263843f23764284258819500da03044b68b83028e1eb40fd810f0f961daa5c1c11b078a1cc46c4496d825e06dc3988b1b169e3c220fdcdf71b3e3364119827d03f600ba3e5c7ad006608ec1418e1f0f963662448c42b005d2236850841907e613fa430d3bb017d1f2e21a802e8f7f01f43a447bd922a00b40f483308f5b04f40988d9c8f132e0c05c477b9ec638bc71184291f390a7614e876d8e8e0dda3b4cd8d1f1a37623a3c0e7208d10c607381530862046c87084f90d1210fc198824921f24a1c7a9429d82360674071829d0863111483184b2853b046c0ce8197011a438427c868922263d4a00bc13908624092005c01700150a0e023942e802f005c75b828301ce411c14e42a793260b4c4e74283802e0a0c26d811b1ada0c341538e0e8dcf04e40878f7328691b2609c93808cb719741688cf71d82122c6f04017802e002e005865d0e9a1cc477c4017802e039c823801706ef039c08d8121a76613e200bc017001604841bb437b9b4e06721bbcdb71eb10a7687086890e620f1486f412186ee005c005811b02420f1432d8195053a03343988cda853b136c186823b0e62336c09d810f0eda1efc3b5837b053a17b46d0924b0366344a32dc11b2376038c82384f8872303e409743778236002c32e865b078a0ddc3988d8086ef0ddc08d80e70722131c95784f920c612b232dc3770016197408d8d7d076f437c34483918d46046c385917886ef005c005865d023635546ac82839b4e048686f8689076d005e18684db01a204fc0908377001608ec068801707860f141d5865b027e074c352811b061a065404f8391008607543c387890f7a0dec36485ed007e0a0a1c8c09f027e07543c387890f7a0dec36586c90bda1cc46c182831a963e241ec8d7886ef0c34068813f09b6048400b8159061a002c11d80d10d4a0f0c1e283ab027e196c37388cf122e224412c839106ee0dec17a86c90e811b9e08d801703120c3400580d1078a04fc37381d485071da43a388cf122e0a0c44847699196244c44682838dd60964141429d821e00bc3b685ed05391b9e09f823b0f0e1e243de837b0bda1cc45fe8cc4802f04fc068830d09b60484005865d002d0ede08d86a3033a46ec27f4017a1be1a240e9811b0d46067427f91bb1af9002e00580171c1a034426d811b1ad604e41868120802f005c1e2800b061a136c1db813b021e1d9c3c28731281e38da33ac4c721c10ede1db80168bbf04fc1c89260876f0f1408d87311b190e463de927a802f002c08d830d09b6005c7068d6b054f03440a3c13902434a540874017a1be002c0a38017026a08e4344811b0d460c3426d819d09fe04848dd8d8700663e943ab833d0ed637fc730850f1ccd005e005811b002e065a0afc3391f49005e005811b033a0c3411c800b028e057c09d84db021e1db43df837b0ed63e9401990df05f21a2434186a502361a8c04684ff02420a9c02581b7002e06d40b682c305361c8c04342c38e621cbc95b8f1c854f367c6e3850f2376373a090c04f0241057e86f82f9023635246b082d1036a06cc6b882a71a35051e00590df05f21a0c08d8329009a3dec7aa85df0243046c0ce8121032d021e3578109010e2a545458a8d10c22a0a090c68902361a8c04684ff07da2452005ceb502360c3426d814700160cd417c90df030604d411c8fa506ee35343dd80ef0ede0482005c4db028e046c352800b0dce0f140c78183061a057c6c387570eda1efc3b5875507960f0c1d5813504723e941bd8337076e260c33a86270d1e0e44a0682c2876f08e40a384db0236002c37383c51b0e013416c802f08461cc4161827d1c8a08fc4ad42c3831e0f143988cfc82bf0b0c3ab876d0f7e1dac3aa87650ef604d411c8fa5067633bc1db827d1c7e057c7aa46e78016046c86f832902360134344823f082a3dec3418f550bbe066c3448687009a046c35184ff07da24542e0809882bf3e941bd941d02bd105608d86a30e161b9a161cd711a9a03bc4b6414784720c3426d8147066a3e9416143b799de50346f342c38236361a0a3c00b076e051c1e28731035237620a3c4db0236105409d830d021e1dac3d680330472013486f8329028e1a2411f91df1b760a7c1618d070082031c7f5842322ce333c373d2b121c110560d48d48876f08e4005841509b604ec186810f0eda1f2c3df87650ef6046c7d2837b076e0f140c7818302be1cc480a8f55065e1a0c17e87210cae089a0afc1090e52) (ReplayFast.packedGroup 6 0x7d40ff40a7814e38ea0fac247049a0cba0f4c11b0b9e437a070c00b06623a6428390e102360b94176805d01c20654344811b02d2236413681e9040607d20f4c1e9042e0e1419745078662002c7868e98866300646d3833087b3043c1ec876a893b032c0628cba86634384344811b033a065c198808d093a046c02e906311cd127610188d8884735a46d88ce70e9201f46924415951e2a144338a8884f722342f240a7a4d6393201ed0a10bc9006608d8019078609ec01e815704a2029c88944058892159200cc01905ca002c74c8da70846131c202841504f5108e00c82e5080a094400590e12362055c3a6838511323cdc3948c728833256432987d10059101600c82e5007a0a6e1e2800b03ff1cc474c40978c4e1a3c9ed401982360a6c22480190d12132c2638d190bee025c197815725fa0e1204bc11b098e11242de820313e6127200cc29b08920a7c351811b061a13fc2df801904a2421c0ab874d0b9a0e1444c8f37043a1ca463081ff18a1006608d86a309fe16fc14d84490652108c00c809702aa1c140c781830f950d967438d691b624a3c74d409782361a8c27f85bf065e0ca41e2842300160d94122824f012e195c3948e98812f1a1c08d86a309fe16ec04b43658b7e046c197868708460a6c22485f70b7619543bd879a8537046c87084f90d12132c26384430b7e34642fb832f0b76101497e90dc8023336c6ac87491b41002e005801106ca131c14d84158892423214dc3650992131c265800b002209446db829b023613e413d83f708863c9c1d583c30a0e176486e841508323c522ecc11b09f2002c00885bb04f6141c1e183ab04a23c9c2df83f706ca13246db829b082a1016344935b09390d9600590e10022055c8d882511b6e0e1465a8f36814f0be41c240118022002c2638405089227cc08d80110d120cbc0058d19080a112410185bd0bee437c1e183ab0d021a143528db705360c3426d849d0bc623640b4819524fe029c2ec865300f20d943de449d8d021a1432a849d11b21f4693f879b8132065221bc2fd05fe23d446d91b30139021e309861d08f1004608d86a30022021c27f840507860eac00584490d4a36dc14d85bf065e1a0c17c87d113e610dc7b692e10b3e41dc308843d035214e221bd0550c4e4d3421b86410d1e1aa43cd90a68fa3046c3518011010e13fc0058183080a05540c7844905a2108c3e5c27103c602f454d8f6f0591021e008808707860a9c6db91dd095221e405bc0b713111efe16989d48f7b41549a683e90f3610dc7538d730d1e08e4a018fa4886f4d14591899915263cd452840878016046c35184ff010e06540b484238b7e108c197409180ba2452043c11b0d4613fc8dd80110312002c3528db7053616fc197868305f2108c8ee92cf01224a6c21b8087149621e45204437961e3e1c77c4423886e108c79344378caa10da3d6c9a5092a26aa3bdc6830d0e17dc2008655093a49fc48a465b821645722f1c8a105a6224a2bdcd6d1b7233ac3df8d2a893b19549c740118016046c00883288917161c56d442380c2108a21bc683271e108e2008914882b0a9c82a86270dde21cc3ef8423131210544c8442385a602dc4e68415893e4b4204bc271012e0b22202c00b0236438427c86890b7e0cba1dac49f092a2b521a8d2251402277216cc0c71a1d09ee08d90e109f21a242df833084471274169857b016d042e17f8689015623d202bc5f712b201e201ec11b21be0ca4344811b00231a8c2df84fe80170b4408d830d09b6002c00880570846378401e810b0cba360467b80ed019a04343b587550cb6495c1918b6a82170c3467e8d8d019a03b4086876b0eaa495c245827d1c8a0c8c765403d8022015c16884231bc2002c1a8815302360c3426d818f01be10dc32e823b1b023b0401980ed021a1dac3c8803d1ba204c408582230492255c7738283018e0b641da8d39035a3b42111cec11b021a8c198827b1c81042e21b865d0236108c0088d81007a3744021803306a2063c11d805705a237840058153061a136c87084f91de61a2421a810b0662031c1248d39009210143e8403d861a136c21b865d0236108c0088d8100ae0b446f080ed021a1dac3c88351031e3b0406f800b00961dec01e824903522cdc20a90f51da23b9c34088590716415c2f19412807b3b046c08331007a088c720477b82a6474c87084cd098e06ac097891f169e3bea13dc68904f6450c38588d720ad088e17e827b2286088c82b44379e16108e21180570236369c0cd442386a2063c6c8427f809e10dc03c405780160d440a980110236136c0c181810ef63c2c32e823b1b0233dc76080cd04fe067c6e8802f0e92108c215807d1dce015c69c804f1c82036412480788ef70d440c18d90893b34d44c94377893a128c561435180220d44785865d1df10d461a883768ecf1b848e4871101f50d461a886e782360dea2e7c24906610d46046835100161cc4395936b1faa02d416683fb26910d461a8811b033a0f1487084c709f2004418684db0e62173c7ad435180220b4408d830d06a21b9c7ad8de101a21d9c068865d231236023b3d1891b19173e85087670cba173a3b3c0d11b1a1f2c36446e786a20dde08d8da7032d0d46008811b061a136c0c4808d21c213e426584cd098e1d9c85083770cba0d447ad85cf9b021dec773435186ee)) (q (ReplayFast.packedGroup 6 0x22c430427f84fe4dcc8ae429b9c0a197471942838d42489a083cb792455033e7008d951bf650646a840a7820e10b47b480cf014d09fe0f487310d3a3f549e98185031213fc126d28511cd085e2fb824b279107a620381e8828f034410b4107820e3552087c147042d023e087808e84870d241bf41e9a6e607a2110c6bf2356507a102c1390a0d07a66c8915d03d107fe370871107321a2a0fac70d0ca61c4c8d4843d0a71043e0878e1d1b3635544488e2a83d306249e9410f8cba043a0a9d2890d15051e06a82d8824301f407b93ab0f0a0b4c920410f9f3a109c711410d942e127c50641079aa219746ab40cf89223e7432e85bc819305cc01640a7885a00bc6cd4091809a090403c408f9aa237ec70382310b79019671681471b01006e0698330803304ec09c81311b2d00466898cdb00fa0042006c0491c85002e00c90f902360194006801b01b2048400540658016003400d80d9208d002e00580651d32046c0479199001a006c0d681af0121023e032800d00360364024800b02361a8c26d8155011e255c03c870b0d0206bc0d681a706ca02466d382c2811f023c114800d00ca006c00c800b0236136c0d081a70336369c6b48ce71d1e3a746d880cf06450196006801b01b2006417282ed017a032200dc00d0eda003403290fd0122002c08d810f0336006c6728d670016067c18684db021a1d943b5875b0eaa348c95981a301c24a5c9fe8c6b18d2088473e401b801a046c048810f0336067c005800d00ca43f408d80190122043c0cd815302aa1a8c18684db03c606940d189571ace006c0f48e988037041c05387651a0a347468f876f003507a695587311e3a40249fd40a7820e03840538e8d047a39ba0a9cd9119cd043e006806521fa0a6a086c757021e04f46d74065a3260192085cd2522ca339a032c091001a1a8c08d8065033607a4344819f21c213fc3448683033601cc0308077034a05a448a83ed2835029e3b580310186038405341078eae043c09d8daa81c31d943b5875b0eaa4a5c24a92b280cb0244006818300ca046c870868903ea08a400c800b09b6369c6f08d6919ce4bd474a8e8f01da42a2053cdad02620a0a032c00d0306002c6d38e9900e6018403b80910032046c18684db05ca091c126824103ea0a7c34482ff05f210dc2b2904500ca14bc0538d4f1a06360466280c3020d029e08580a701da04343b2875b27fa34f2053cddd1bca37a46f880a701c1042e67b8cfd19be33ac67980df01c1019603980770aca140c97a82290ed201946a58d4f1a0636046628d6d1ac603bc0618433006204d45ac4065845201cc03b8f8d1ba233446dc8d93019e10cc0324107a4ce45b4959849f092a361c44a8b6081c304ec1ec40df894a128424d8b2a814f030c0678d0a812300340c78019012210c41db4091801a063c919800d011e43f406f8181031e0064005811b061a136c3988de11ad203b408687650eb6029c87084f90d12437c0a98e8f1a4a09fc04840a782aa255c7478d2501231de4743408f801a06040c780190016046c18684db246608141948243049a1cc46f08d6901da04343b58791014d00360489193001900fe01f80cb01a6338a01fccd3019e380a006c0190122046c006819d011e065404980c90366002c26d8da7007d032603086a30236091c0fa8f471229023e0489193001a01bc08d808f033a369c32d40bb893a34340618cd2811f046c04880e100160324083406f80de02ec047410780ee3a643428d888193046c006837a8177033c0648cb8811f33540618d0e80df032c06980c51979003608d8091001a07fc0fa800b1d32369c05d400d812202ec14d809101760624114807300de0184070801902361a8c18684db05ca091c126824103ea0a7c17f82f9021602d403d808f0b8a18441678107096604bc29781c30a0612a40068d8b1ab2340c6c08d6d018a04fc346400d8066173c09c810f0eca1dac3ad850f1dce3bf4734842b0019143e069850f12e1173e01992f50b9e344c71b8e2d1c1e1d7c064813b14b512ce048807701c201cc0378061023607d4083810b0176062418684db096607222e7cddb1a2638b43bc8e24896712cc2b2851f1b12173c09c810f0eca1d6c7c68d931ba234243bc8dc88b9f3e346d04107812209040378061023607d408580b5011e0b9400c82470d46171430882cf01760f141f3872c817701bc030811b03d2042c47340918032046c00584db012206740ca80bb0dce173c0d99315007f35a41868e8f1c1236c4069803f020d173e9978e9885073a341418e828177046c048800b0b9e176474c82e505da030471a8d89053e0c3426d8139021e1d943ad86c91c7a126467d80bb1a791a167868f8d1ba9196e08d81951c6a06dc18684db1b122e5436445d98b9e0244997800b0bb23824005830d09b604e4087876b0eaa349467392b308be12a22ecc11b001635a22e7c11b01220dea2dece031c0e3654191c433005d00fe3b581391d1e3a746738db10866010c8da803f047a38ec1918e748a0f04fc0998d448123002c00c80e101220c6474c40919b4e02421c2ce970b4e3a22048c11b01224aac398872b26d60fec16688e68123046c0cb808d01210cc60628d38842f452c8388d2083ff012432d409182361a8c86f868909fe418c200809111cd038687086890016046c07081e9078a) (ReplayFast.packedGroup 6 0x110484d80da81ff4d5c1f2824c81bf3e1c587403d823e012c00181550dc2002c26d81e3033e069c0d581a92356041c2f3844903fe1cc420287051536015c1508f890d3a3f5410b92910a523e4c09593b9007a08a48c98f3303f248cc34584f10756063c177830b03ca037c07f82a7176207b40f889c70b0e2d7c4df41f185a626044ca8837130507b65498b1714a227541e6834681ff39241948e7d1a42338c71c82af204d037e06f810d06ee088c6b38e7109060c4c07680fe820f000c0d481ab0e62041c0c681131e3a0b0c80492e2820f000c0d581a90e623f54239869d0016041c0f687270d021afc86541ed8d3a06ac0d491ab00960554370861b0e1a195c87880fb025e131c2ac88d312b64a240f88252820f000c0d587310d3a002c09690090042171200bd24d0ac9000e00b8003001603e60a5924d06b60dfa013c02d11b20fd200bc00b0006005c29180210006052c00b8523080a000c00b852306624b7a010c14b080a159403b8441020e033c01391c90041033e35092a88043009c0f6812f0d820d8200bc0170006002c07c802102961a843b384c7019d03e68d580f909e613c406d873081f346ac07c87310d3a036a07fc10d06a22a6412f83950f8e1f143d088270fe6019c3d689a90d262ae456240f9802e000c203840101f206540cb82d7039903e627784e9009603e40b480ff005a07b4469435b825a159216bc28f22b903fe0a5804b0dc20e440b486c11296462a00bc01705ae13cc07f42d780060b5c00b814b06f6131c1ad84fe86f71d9c1adc69d0e610b5e00b837a83e30d6c0f8822685070edc153415f9fb63dcc940406b832a0a2c0cb40178006052c00584f1088200848d587311faa11cc2b285290e4e0b0c32b83c11f32179c2fb83151de208a41228f33073a0eac00584db02b206240d9806b021a057c67a80171af9057e6aa8dfd1c16057c70a406b807e0b5c111828319ea34dc03e806b1af90b5e19482d708320e144d0439d832a0b640e64387825a410a035c13900d64eaa141c2831aa90b5e6a882d71c010cc62208ede8653359473783131c710a0e70583131be9008627784e909e2052c37087150e221d9c34580fb090e06d41ef8165032a065c398904300420c2c37a81f30c4611ac22e427b9596127c588410193da27e4502896313fd035e1d08350811f1a5c9c3403d808e01140208d168007002c01e800302ae09241c34003807a035c370800b00061c5c3878713011e0404279815106521cc47ea922b0bca036a080c00b0dc2035c01e80030e2e1c3c047873105061c4c38786e10d3a3f5428c922b20d6036c224827a811f13c427484ef033a06543458101073a4a241af93732455000e001803d011e46ac0ff906b0e6107fe2248fe881b741ac2248216811f000c01e800b011e13cc27580cf8e221b8434581ed0e623f543199310811f00f4001808f01ae002c26d81950e621a747ea84ff2456126c26384c908ea06e41f380cf066210b2047c24709421cc494288f6805f05ac0b383c9040200b2001c4f101ae00f42df800b033a036c0ff91ab09d2088420e819509661b047aa84070e1a11042b2807309b6391c466808f032a002c3988fd5041207ac163816d00060c8c5258a47149229440348a40800700fc26d802f054e359c1bb8002811f00fc04744b38b8246ac27786e10e4e462c080865703da0e745a4830a83ff035c2788195033a13bc274803d0dc2002c38881ff231604041f2928881b71b847928289048e036c915820905ca4294136865723161c4416740d5888a493c258403f807e0352250c7311faa0bb201ec03d1b21006600c8d43026a354a20cc10d00720d44179864504be19842608394807b00f4389870f01ae1cc434e86f50832172a21bcf0d086d106634e86e109e213a40ca868b0202167c8508f99235210047408418893b036c00682df017d00fe068803e81ab00fc06a80cd19a9126e22284ff250a12c2239cf0d05ca195c39386bf086f0b348028564876f0edc77b44339afe3e346e6402f8b4e128c6c2802f1ba510c606e9046885b11d446a838515850f669b08f5706af07c41ab830a876f169c78343a1869212545218add141e0e84542403d807a46ac1bd84e904421cc48d48f9886f746ac35092df0b9646a430890d4869327145658a4115060e84506403d8e221a8406b86e1001600f439881f90c660d242e58151231606541ab81f123ed0d263508f990c66101498d85db24e900f6350803d01ff4dd42e5403d8e221c543988f9901fe01cc2ad803d1e4d0cc61538bb106620b4c4c4899900d2263a067c0cf054e2ec419882d31a6a3b4a198c9cb138a01a44ea40ff8e2a035c27881950dc21cc431980990e22462c07f8401088213a479985650cb200b40f9862302ca42fa194c43b20410c8e1918ea11b7e0cf472b4323864636cc19c8da286470cec19f8e4e85ff0cec19f8e50850719fc273427f888a4682126c6c105cd07a60428788814f136c0878329014e0a0c2fb40d783d21cc434e8fd501ae06140c484ff25e6093206bc27f0e623f5434e87130e2e07a49e9808b01ae45749798639032213fc2638323208e002c2398621017e0b1c91585ca84ff09fc17f818925e61cc217fd3d304fe07a4398869d25b6064417f43298892111408780a686470c6478680770ac90bfe1ee82d981ae))))) (q (q (q (ReplayFast.packedGroup 6 0x192010c03f002e0d84010919724a500861b0801721724abc189803f03a6136c48f91970a760d1c16b818f044a4aac0c08fcb00162eac94881d107960082032c10f01ae01946c08ead06223b02010c02101ae0d946c08dd11cd204bc756402f82ce05a431a893b005e114c99c402f82d60f240b38169005e099c016403f807e0d8400b90b901bd066e0af8de0825704ac391403f8aba00fc0cd819c811f247c8cb87230cf6023a0cdc361002e066c0d187230cf61a04865419b807e066a047c08f06ee0b349f3408f81fa072a01fc00b06c21bdc0f18361002e247c0f5837709b605a42548361002e465c16682d7017e4f9c01f808e83d706540f1c01706c243241ee872303460d8400b90c90a76002c48f919721720f7494887230e3e0f2c1ef86111f0a074c1d5802082571c94341912081f71b840a580fb239102ee0fd80ba821b2a3c5428a8912c62a2a083c4731ba90406217842b1db9033e09c813f1ad902a6254842c811f0f7c1e482770952043420c402181ae023a00bc021002e0614054801702a2100c2b192dd020102a62ae8021037600841b080a9020e0d8400b86bd0e361b0438c84f309e2172408d8f55068e13c446680cf03d60b3c16b842c820f005c278802102a20d8420281bd0e421844836401786c2008400b80a9837a40548d44017802e0d8491f849b0aba008405482cd002e023405a816703ea080410b4101888211d200bc01700420d840de901501bf157401cd1a920c5005e1b086f70042069446681bb00de0d840de90150b3a157400584db068e0ca40db85830a76005c12680df04ee10dc1e4812b0071037e2bd841901be041c1b68100834f3dc40f18a1e807300e411281a682774c0426c4039807204ec1118e76865305ac010403980720ca41a844199a7233dc03e841886f711241bd85f704963cca095d015109a04aa010c0210ab9100e945829189e211d20fdc0d103f5008601083612452002c14881b107be11740a884f30aca1014201445d88ba065a148c00b004248fc1b0901523520a442788475093702cc21b842c852348a424d844113e615940cb8195029602cc0e3829124a5126e9a083dd0e41121e6d8865d1ba1120e27883b688bb065405983c884cf18f41338296828f18448cd410f828e043a002ce89000a031c69b43f1867e0cf475341999b8a36a419c8db8804300842ae410d87960f7c1f3810c8057264c1d98a16804300ac1f8819702a2159420284f103322334005836100420f9c8c7842c8043005c5bc92df22ba00840e343f1919a00ac1b081b122620fc2185d16519f507ce1ab830b03e60b22086c03906a20434443827a883b054420243f19dae3b1c6f78ef9071600e2002c0051d1100ae015855c852344d41e442878eb23ba2015c02b050e054420284f309e248b421b428786c223340158151080a10b2126c84d049902a6031805f0ac9029e0538d68805715741b0802b01520d1c0ca806b063102a6054865705ad00ae2ae802b06c21bda054c9f308820f747b6402b919a00ac38d8486814f363432e8d8080570d849678483032a494c1a384a90b3a002c1b086e1002e121c38e81c307ca0f7c1e48291050e02a4311845d217e00ac1f89273212e035c20e80a6890f0d8480a91a90859120e1b08f6d02aa27cc3088405088241b2239c13319f6048469e446b84723fb2216c42d1df110ce1e28972885b3a6432e8f0a883b051c20e441f8496429220ecdd11bda39a445e8eac883337446c0874919ed0ed61da8abb09322b0a200cf5b1c1104be075896481fb052c097856501fa1c2a1faca091422281c1a18a1c800b372c7558e651a6e04d400240b5811a02d21dbc19108e9027622b809c8743236c7a78026873b4a745764391a2c62b9a079c0f30df1001619e800485730ae41754385a356194c35e92a308121794015927286f711242af85f686ef052c1c84361800615721add04708e90a6e14d8e28868f01dc8d3424f8c6e4ca2006c24f00190cc657c85851609005e0ab801686530f3408042998c220a6210bc8d9042d0c8e349884f281508161ef81ce8033081400c43138876107a16bd12d231e1592161c63d08f10a8636986650da900f63df89988007002c001803d249a0dfc39880f913e61b041f2869d098e167c1108e730585085e3509333005907d635091bc83db0ecc4c441e39ee20eb44cd4107820e2c3c24f8a2a8257195c8404107820e28b424f8a3a820f041c4ba8a26820f127c5878a3720be28d2080ca41093e292a047c08f141e286450989631429023e047812b020d023e080808f0d2e21d439f81e313ce27ec4fa84b513b9078e4f285b0807b000c01e859f03c6426c4f941e591d6126448141e3800600f42cf873113e61a7406dc44101b5069e1918a4d1492291c4b18a4282773dc413d412b8c4e023c97c8875151a2a24545873f0b0a16c2083cadd15f62c644b18b0681c3283c24c8a16807b1cc4919800303c600f408386bf02aa069c2ac87311faa4ee41728165098e1a7426d818f03061bd40c681f50e4e06b4778812b05ca03841538499033d03866b38e711f1a04ec6638d051b1e03848bb41a78e6248cc08384c70d7e000c3988fd5007a49d434e800b031a13fc110871516ee3dda095c43302560a9c5d88587033f271c169898a825736b47c68d64820f000c398869d13e6) (q (ReplayFast.packedGroup 6 0xe68738038839f090415c41cd819a0a720dbc6db275d049e0998126836b18ac53341b38c4e0dc20d2c22d1181068e21f8c5882bf114ca124157899e1bea0a3c59d08e104a63148464821f1914158410d8cee145207cc3bb1289036e34d90e481ab1a442a740cf8c6e243a054c0cb06f9029e3488960812718fc53b4077840e24d2017c621123900a65b38495168100160148005064a055c8a6928d2116092427892de8053001401780770ab200a40ab8431001603e494680a71f1a121c3b44077898e07ec39784ff0b3e234c18f824301f20882017c02f000a055c9738567088a10b2017c0050e620f148454029800a055c01481e300164a34017842c80cb30041b78c16805f00a400580d5000900a600281570052063c9738567211611142208da708ea02a2014c00502ae00a4973856700ee10b439793b5255500a66fc800580520644014818f005e033c26d8093000a38d4032810c819f00a40c88029031e00bc04980050a0638d46c48def085a019406780ed25ce07540a587832586375205dcb1315aa165457f40b5808e010469940938e62078c04980290e5e1afc16c872f000a00a40c786f327a604a429392e70ace185406d406581a2034c744402f84fe00a603280b50052078c05240298052019421687db005d00a639886f70de600bc01486df086502d6032802f02a211d422084f10acd0196254843101760014017810f09e2051c398818d025e048400c80650016044c09685290a4650dc1cc81f30169019605d802f000a043c27984f1028e1cc40c681130016006422280650392148428f851907320d5c1e485e5049d02ee017844500e5019605d8c17190631cc09a8064825f184c30e847a821f111403981e3245101ce0a88566805f01cc2ac810f005e04bc96a80a481fb06c41da80fc825f01cc26380fa8243167c7f1410f83c601ca06fc6bf278d01ce06f8073000a043c05492e703c20652087c475032a110414940df800a1d1c0ca40938b3e1cba039c731005e055497381fb0dea159c22085c2805f00140ca4019838e148c0e640058312061c00240118cf64f8a002c0050dee00442188005014a10c423a8093036606ec024801901be00ba00cc16b079201cc1978683003101ce2df802e80331a248b489148023062400286f7030e060c08780050032002c0b58011036a149c1e4827700e6117c083c4a9014b0ed477c4073817601ca008c16b021e002c00280bb09b60f2413b8011020e108a032cbe3187a04845fc4019821e15642ad8005030e06940de80bb036e136c00c812f02be002c0b583c904ee01940528f3d08be3e3425483b51ba1043e0c4810e83032c3c45d8b7a821f060c8258005030206dc09485270ace11040874181830e001405d80191c6a33ec69e81211d31059e67d8d891a7a375455387a6821f1184085c021020101ce0398181019e02960ea80650f0a40bc0528cbf055633c2039ce9b234a042a032c1d5256a1e0c11c875b19d64ff4695400583c6001404981bb0e5e1afc9dd8853017d00160c181e3000a00a635f872e800b07ec0e787310dea1cbc38a93b507ce07ac39581b5073606f40b381891b4e0f1c002806508924b9c03985f700520e1446985cb264248ac87f406580ca10ec28d904307b2106a032c53909a24d748354005a8421cc4429845f06b611e422083ef0ace068c087927100ca0012087c1f500cb126408785a700c907d667a8ee51a6e0f5477a41a3a4f22ddc7aa8f77053600140d1865d0505073e0fa85210a52073a0fac1f503f71bcc39841f583d606240b58da70e5e1b842cf81cf0e4e04a428e83870c224654973935d0b8507ae82581e380061cba0cece4b0339069e153934d0b122ec20d1cce51d2e348c1ea8e84833b12ec56f419b810a192a0cbc33b067236920c0cd1319b62e7c70b415f9ab2383c6d091731c2d04be73a8d691cfe45cc6d8410f9a22459466b410d9b1238d40af8dee82030c2c69e40fd9b023b4475691731ba103ee35091cc81bf18f423a91b30b7e0a5a06bc2e105be01e205ac1cd03920d641f44065817634ec74b8cf91d6638c409f81208073477c11382fd0655005e6af929a8013157401c8009002e0d848cb891f24a603cc03280390316002201cc361002e42e401c83610dee0d8400b891f0012046c05a86110e4a0f7c8cb84f106924a2c23040b586c2005c85c800909e213cc83684492651023e222926c80cb06140e4403f82660482004c361002e465c00b800906c200fc03280b5036a023c9fa8196816b4a4c83383772851023e004814b06c2005c04792dd007e02d423783dd0e4603ec35181b524524abc1ef845c816b00fc04784450955023e004814b007e0d8400b90b900ca15748d4856509b6029c200844107ba1c8c16c81b5021e066a032c009002e0d8448f81a90e4619ec07e855c804311fc4bb896a801300fc1b08017232e00849cc802106c2019404793d7007e02cc37e8017016a42e41bd91970a760c4c929842d092211bc0868009220a069a004cecb1a5a384c6b78dbd1d923af408080c50011023e01f8189011d02d68cb92530409023e0328361002e465c9f0803e80cb0d840108017007e465c85c92af06f602cc172842c804315741b08017232e00fc9298361002e0084047891f039200fc166800b06fe02d40c48eaf07be136c8cb882105ae) (ReplayFast.packedGroup 6 0x18bc3674217842e1cea26cc8d1116e0ebc48c44798992432c23c4461852e3c0a1a2d31d15b50cfe34784608333066419d833e863f0c7c1a243f19cbe0fc46e244d1800a0022261c4c32689133e210848f0b0e060219fc33f1ca911fe23f8a0c884b11bc95143f99646287c1b68a52834b08b415481a504221e643d542ff898e13fa0cbc2ff032e36d2035c23900d50fae1f5842507f2104a265d3450b1e0602247cb0f091e285a261c6a90d6a2942260c6c705cd12ee0a7923a807b00f458e44b38cf619f429a44ab9382207c4ea44a1884206042ca9344893b03747ae449b81d624da038c27d03f900667bb801908ee01c48264137828204da0cec6c70935006600c84768177067405d449b825a451c7cb42938d6a49ba014c0290525123e1b68a4a890f161c7a4448395260db451f433986720ed4586447f95920db4520418183022b6a23cc4c909f511ce7e78e9e88e31674398919688cb161c77a431f8a7a0c7a230c5e927b23e8c0d9445d9e9a24bc42e85ff1fb9110e2f3840b0c2a2a3a18ec4511efd055e1e88157063910668008fa715ad0c4e1898418841b2c5410689d283b312fc2c281d888831a4c69f443b8d521a3c26f443797622c0a219c3d71fc110c65088aeb06da2912216cad3092a2b02211c4231389109e16989c888472b341e98a4088432854524836d16090e6e359839a8833406c21044038c8617a48ec44018d1e4f621cdc6b507350ff657092a515f10fbe5358b7106862e221ecca4915c60d0c58243d585a6272a1e3c3cf148502562da8094843309b410c43b3a06a2e3c5d6439b8d5229ba1ccc2af091d0e1e5c080af14d10e161ce8b2286fb1ed47ca913286f71aa49f74377843e1f12191c2f306450bc634b86270c820bc2056c63d01590bc62cb9210843f0bc410f435f86be15d21b7c4511f223a7a1b2c4cb21b50d8e22d8459126600b21b0c58307963f820edc62903b50d7e36e860a86b71aec17a885086b30a9c586400d87a2003442443578f9221dc31d43498b222d8a1a2cb450a922d520faca9d03e90ce61da832f95b2124c563432b8aee15fa194c3290a922e62124c24906bd0ca68aa8b80863f2d2c2a18b44863301d403684b086232aa42a18aa486172bec54483af14250a461488aec813b09c404e42fd88862a6a170c2f906590b7e3138b3c85bb150c29e8b3485b31a548fe42cd8d2e0bcc3a04137826e0b3216bc23d23210b360a18d968593034c8db42c19d2e3a442d28e04857f04cc0ea42bd8d0213da15dc4550951071e4b784a8805300a40e34083930e0ecc50540818106020441d42b98d46479a15ac0c50f11086610c82c885632a045d94297852e2b842a48af8853b127c76a429b8a9224c214bc5430a7a2baa149c02917510a464c683b1150d0a1e797873d1e7d0a0e7618e110b523afa13fd26704cf48540cd424f9c6a3c0c2d28f0883d303140f44241942a0ecc4c8422396222a341d78a1683f70f6c4a341bd837a2c7207fc59f27aa04b432980fe83c72c74527836d143507269a28a8b149202bc58241c79686124c5b641bda5762ba20ddc73126a506be0d78e05019a335a0d7c0d1019633920c1ca910212293a0c0ca4306da283a0b4c21506bd059e36393ec82af1f24963415587b60b92085c3df20ed04060b6815681fb4ef456c40d78dde37cc37640a5a0022b1204ac6d90d624244800408789723e3c9de406f9f621bb44358fcf1e3e215a035c2ab05b900367988b8a800b003400281e30ded0016002800d078e025200cc457017d003600c824f001a147c002800b0e62136c0378049038a06ec0d7808700d60644080406b80d64d92043c48300d6065422e82e5015605e49ac83a080df147c29187310a0601bc0c4818702cd01be28f85230ab600140058ff90e62136c28180a500de063407e406f8e62001400584db038e021c13b828b00de035c080c4f103f5035e1da8418814b002c39880a5031e06340b340a5838e021c145829100d500360028731049e003409093b90c320b949fa82c301490036398824f001a0292043c2e507b60f22006c0190016156c2ac824f000a00340c4818302d605a413383c909de0ff424e845f0e62093c04385250a5200840804087849e021c398855b098e156400286590216254406b82412071003600c855b049e0014006818d20c10036398855b0ab22e540aa800d20c505560e4852704fd02567868853200a159a014c2230052126459840198032093c04a93b90e5a029204ac1bd000900661278005003202540de82c105760af49dc815524aa06ec1418475068a06520aac24f02aa1cb41278005172a0a0c23a84c3050e072c1af816b03010a1e220814b0acd06f6896918f0acd00661278731003205560aa818f27ca11d200cc24f0a0606f481c80190312061c143852302cd0a1e5ca827f80422b520dec24f050e11d413f8441037a01cc0ca4287800a0a0e05983191e1a4d1a13fc24f172a46547f1827f07b60f840c0427f88ea1104002912d0acd059e69e8ee91df212040b34267831211d2085c45f0215093e89e8004849b0ad415f86228487189c965863a820307240c4810084833f1c1f44223893e00a2110cb0f0d3e2cca10bc7d50825048e3c187850ede40bc8b88122840b03bc92341fb9df23ba4213828683eb252c1b141f38c821c220f5c26d12bd))) (q (q (ReplayFast.packedGroup 6 0x146e0b6885e80bb1a8c17d805d21091366227849f0f5d134e096912680ef099403b448587ae40620a5c14b09091176327867086171a3c22e4015802a0c2a0afc01502bd00be00a802e802f005400b440f802a103a195c015065507ee00a81fa896300549c94027802a009a1d0c015074102b600a80ac890b005446342a5802a0a92240c0151ec907ae00a81ea881300544ad42ed802a2542175c015129d081e00a8206856f005426942af802a252a13cc0150de103e600a80f884d700544a041e5802a24ea03bc01500ed033e00a826a813700540674079802a2422031c0150135018600a8ff680bf005447c405d802a23b202bc01511bd013e00a88da805b0054016404d802a01e2025c2b70a350126834849f100d008608787c6803f18ac087401d9e0a375c7754015802a017403184b0802b007400a86f71231005600a8921121a189c024801f004223ea024c6950d2e23bc00588b68043007400a890d0c4e240c49086410db2012469e805d009e0134030802105da224c74c85e3058a23ac0f283cb0b1e328c7738fc903e6121444082791075008600a892104ee42dc47182ad11d5007e7d988ea802b23ac00e8015009e012469e8057121a012402780210096007c4818499009e3b9c0248d3d00ba01842cf83e700120bac74c88a71de500564ac804f00920184031805f122217dc00a88ad115617a469e8eed1dfa1204451401580c2256403189110bee012448680151a7a0abc00f401592b200542f48938802b0f2c02680490029017e1e586e100ba01340248061058a24cc30b865712aa188a025c0491a7a013c02590951b91015e76884811d99007e0248d3d009e013473184811cd100762b58919003a1cbc4ac84d900be0174030806300ae007c204906a8abf20a4354855e803b1cbc31c895906ce0074030869b22ea4caa26cc6330d3600740308fd50e9a4caa18ec64d063912ce32193968927161c7d0431185ca4d3474c42c180060b0201dc03b06210fa61ef835782d64302185c6a3122a1a2a14cc25907620d5c1c742238d7607620e3c03d03630b9474c419b81e21614557409f9426291c1b68af881271a649d2401b8446024c8af83ab123212cc254801b0b3a12a400d8093013e21b4576409f81262b7456588b902ca0c2a00dc0932436457c04f90b70ad22b742c7829902da1cb46f68efb0716166c76881c3038a06c46e88d391c5a071c0cd801b07d21e0414f876124cd0a6624980931595027e54a80938af60ebc54884d922be0eac04984b312d1024e2bd83af150a189c2b992130af61a5c1d7915f0756117c111906510e61f7c4198f45052a027c168829901261af40ed85832599169e321844d092a12322b9c57b075e1a5c8af8277150a169c4b48223055b18b432686d70b1e4194439886b0fbe1fa478f8f4517263f243818573055a19b4a1845a7a2be13641d584b28af7125c50a8a1b143e15ec45b822322be0eac39684b30a6625a22bdc57b1426125c0b28a148af7457c1118a1b092e285445b83ab141e12cc070858b0952167477a4497941e282450f849721de33b450d4497943e088c2c3849714261cc42cf8f08892f22c445a8223143a114441f8fcf102a202c3f987fd0b2212fc34786ad0a863d7c7a685130b5a1b440698497026650aa1ccc25f073114ce2548878896742dc982843f246e225a1ffc589101a2204337856c815714cc25984c70cf2426204ec0ab01390f4e193922a857b19ec15e4269a0aa3a62126c04520f9071e19a83e5038e091e0999150838f1dc43be85a10ad2066a0c9c3d3161103962238a9a81930fb48a7402f805e0efc2bd402f8192253c01740c9861205bc844402f877e00bc7e9863d0dca0324791824d01c9032605983bf04d200bc4178fd3048e18f43728173019200b412683ff20f611dc33f81c6819305bc06440e5877e02cc134882f1fa6091c31e90d706120326017912d05d60474072922103260ffc064410f84ae0b4c087457f84763fb22bdc16b238915de35a910a802f05dc00b457585564f3a2b7ca9f0325159e263869d11a50e6635b83988acb101c84c451f8c524da20afc4c70d4203ec203863520c6489c08c9099089201e428f80b102be04bc23d845712a1152606280d3091902263568fc50db61a4425b88090fe202242b6854905e618244274089896e20243f8856f0ada4d7c04480ef271a49922b1c53d0591157e8a28f8a873310342da86dd097e114442785d510721f941cc85fc8a9f0b4c27744f38d5613ca164c80f0e7e1ffc92285ad0b560b247f345498b0a12fc7e2853d227e138a298c6271185083e154820f0ec64ff2297c62f0dd511b6321883481b707dc06d446988da11a4311452995160ec44c84527a40e2a5a274c40d09d114961d78a148a4729d45d18343156514561c88b1681272a4c5488a8f1506145404943d987b22a2a28ec5911165146e35788648a3319043b94515950a1254548450f898e14c2201c6ab080512be2ca84af1f010d161a28a428a0f3e548f143d3939a0f4c52441498292235a27bcb2314a6042454a44f38b6a17a419143d587aa263a256cfa326d10b361d782cc82af193c0ab432b86563f7a067c6e3019d0d2e07484ac82cf04b40b342198caa0862190c34b06410436335810c81f31a8c07c44ef8c523ca2275c22d198113a62c88f4089cf) (ReplayFast.packedGroup 6 0x2e40008bdb066a07ba000c5b70b6a050c5ed842901721434000812482870fb42ed91a2814704d40218447045e0cf405187950f761e0c0a181a5031a2f34068837900e62f742df8bcf006a063c39d41a581461e7422381a5035606ba0e6c071183506be0c3818d183106ae01880430b7216dc03f80ef0e71069601880a30f2a08bc09a8043019a1cec3c187bb067a0de40398187026a047c09e818f8aa250d20a1c14318dd05860c38c1e8287028c3cb878d045e16e40318151029a050c1528277051207f4625414381461e5c3c6822f026a04de05482a4816b15040ee40a981d216e413b8285051207f45e78c2b177600c406580b9188e0fb47b585d708d1028e11785b90b6a4812020cc93004a01045ef409180e62f72020c43f190a00940488bff0082028c05480b500e631ea05ac3251efa13d427684f1178602d2054c18d18fa32c463783251efa13b427a80a902822ee405ad18106fd02a611d80cd1efa13b427a8031015230e42d28bc5195e460406481c101e6326c05a8503042d02a611d80cd086a3df427684f509b600c40548bb9230203cc2818f79008e011461a8c2d064214aa054c23b019a10d47be84db006246e4a1a878710064644126855518ae140c42340a3814610fc0398ca6814700c40c681af187231bc6588c130282061c11d84350086309c0d1873a80833214012809117fe010405480a30a7606340188c2f019a301402181368153321406580a302860dac01881cd196101ee03d845f1a4d028e0518187015204f60658c11184a030e0d182be81470dac0188187031a30647b48c3b185e30dc602807f034603342788043026a1d3c39d80a30856117c9518c34808304f4020843f031a01cc61b404181860514018843f0286061c0c68c19187630bc29a80cd105a06ac817804124ae2fa413e80dd185608fc026413d8196030c0188187015231bc09e8cb1194e04fc2d281ab195e011c0648c9a827b04fc06581df0f0a1e1c81787cf02c214d46148c890ea204f46274161984a32243a88c4b027b09dc1e940c38186317206cc07318b5030e018804501b20c9c7be818d09e2030c61780cd026d030e0228031019604fc06140d9808a05141b58031087e094c026892b0182037405480d9026f30ec61b81430355036602280310b7216d409f80ed035631c462780d917ed03b62dc85b518da312c5f980d984fa0692061ccb10356329a048cbff0122324c054c44500e713c4039409181da04f46588bdf031a329c09b8435028a00c40548143012206ac06580c3186a12745f4409181d2011406c8c8f18ae10fc04840d9808201140748439093a02445f640a981d23c9463a8c771862310c21f834b093a063c11b845f030e03640548c20826f06340188213193231dc6078c35086a04dc02180cb02c1084e0748f5c839b31f46098043035710d40b041a3808600c42dc85b70ab104f607680e9027a2f8464b8cab18fe00c421f81430356068c065818d187506ae11a822f189e131462f41a38852011c2dc85b50e8a085c05c879d0a0630540a280f301220cd41098c5e827b03b409e843f246d063e09f814118f506260c68c3082c308f44098534829306345e6413d8856011c2db85b517b231d46488031047a050c29a882b10621f5402d84130baa032c2848c0d186606ac64a40ed81d212c421f8c928173010c2868216811f10a42ea407b8b7209f40fe878f0ea60732012cc85004a46ec0c88bfa804b321403d84db1926068c21280251ea609dc145828f031e023c01985b9194e31bc6268c9b187204f421480d10466011c814408f992611bc0c4818f184e03b4019853b187204e405c808f17e902e62dc85b70cce010404287330e6e1cd43c187810eba021406280b902c2021c0eb40d9808a010c0208be517de05245f6407b990a16e4649818f031230e4613813901da4a043b5879100f63d4c13b828b051e31bc626808b846607f203dc0330b7216dc03d808b01b201045fa42bf8f060afa2ecc0e9096117562db85b50a1a104a2acc07f01de1cca10bc5b70b6a10a410b41ef87da175c2dd92490bb607bc97886228a6b16d4365823d086a17c220dc4c70a6a14e42ac841a8b9f19043218ade836b19043218b6e80cf019c8eb81b48b33097c8fc44ad83b621ca20bc629095a40c2167c6430bda15441b8884510861fcc1c0866d0d990abe32a821d1e2a134c1678417017a0aba1b0cf9b06c21c0a1f9cf37231a3c5426983f3254d136631f91f489af135c016408990ba022442d4105820a152c271420b8db6082a236c6db08a211b20e5c72d0621036639b925c817f07440e580d9017d109e73b87171cf50ffe320844f09b20ffa20ac2e51d32066e213898c80772a349dc85990336127c01d8aad0b162a8a01dd3b9151a16640cd862900760f9c8d58a8f0c7e17a432f8845104a10520cdc19b1555172e24f8d408b33117c2548a991dea00ee5488a9300762a3454580690b9500ee546849f08be166400484a910da00ec77745cba7722a222e4c6970d1e28740058b1c8b8b127c2d945c3896e16d435b87fa8b8319ec95f44c1825a067487584c08b7b482c55d45b1a77a497c25945a98b121654595457b83062c72124c23f049102263fc808885731b1c15c450182da05942804573a15e2b322b5c59d20150e7e1cf8ba10b0a2e5a08ec0f50239)) (q (ReplayFast.packedGroup 6 0x12e44f082ef21620dac19687ef26f10016002855c81d306dc440900081cf0eb4642901281cb12bc336820a806700cc24d40dda5fe00ba06cc561055903364ec89c70c9a3e6c35489d4804f188413a8273004d025625c8589008a02540ab86b3162e275457c806180c2134c78a826d04e20c1449f40cb89721624858885b0fde1a44820834313c23e2c02284e3047a0bcc17b91c281931ac43ec40c58d5a329c18740c38d5212e41cb8262818321c443f90b281731fbc3e98f1f10e242ca05acccb1992168c66640a986064452051c0a316b616145a940a38b16161c5c340a1a0c6101c31a8fd908f6111c8d04099a45601ea042c08502824f3a048c8710fe621d42c286ad0a861104164408f8d1e21fc43e87f30e7a43a4253408b85ca09a203ec3c922be3b1a03dc5e5254e1782039c24f119a2e52038c6dd06b501b634c810480d71b74697406387aa2bda00cd269003101861f082ae80b30be41f940558dba0c8a00cd2530031014e36d836e808b1b6c402404183320fc201fc197007d00c60998030807f39640cb8dc1067a3a8a018c0ef0086034c8e34025809e4e8a000c025190a2ffc0208c93000200fc0a280630062318c5df832504a20d547be92d9069a48ea018c03f008a2f540c4814500a62fbc06e80610496310c018806a80a7014c066807d01421d4c3c780730b72022a029c27d00e501162238187064a120420782511efa030406e84f1008a0ccc0298c2317962f9c612807d028215d2029c05900aa08cc116805303aa1e0c3ad89670b7e2faa029c32504a20ccc0298c5480b30c947be84ed09ea05148dc923b0b720cd48c08bb7176a083c5de4053864a05141a9923a808b0c947be84ed09ea2ee48c084ba807f16e401f804500a601640c3840f18322f340d1878b0b7e30ac119807080b3014c2dc85b517aa30c4073814d01ca018462982290496310c13e81fd0f161e540d1821118420aa40d08bee80a7014c6318c31029a018a029c14f081e018c6174045807e111c022805900a601b4039c5bf188501b60a780630b7e310202ccbd30bb22f52029c0350086111c2dc85b718fa061c192814f0902018c60f807f01de1cdc3ba8247066a23fa022c5b901a2011401a823300a609f401881fd0f1e1d4c02c806b830e308202cc447030e120406e806a80a7010c22385b90b6e2f540c38325029e12045e580dd01de2f1c04287350eba1dc4941824717a20cd494c4045808a16fc5e7404581a2061c06185bf183500fe6058bc9030e053c2078c0300c6301460480310b7e301a018c5b9046609f48bf8c888003324c0008031007e0634602403f828a018c01f818d185d00fe2dc8239029206bc2df803f04fa07f48be940c807f0634615403197be00fc0298c13028a018c637813f0472032c0188c5d008a326c0648187195e309c2d2875104fa16fc6264045808a16e42da8429042e1d14281879d230603ca029c03f0b7e014c60980cb0b72051403182fd01ba01640c38c6f04fa07f43c7875324b201ae8df8be680b3051417e80dd00c616fc6208beb00fa2eec0658031027e4fc42ba8787188a22fc1ae81ef188d014e11a8099180e0514031403f807e08a411a85bf0132301c0a58c4a807f111c029803f0b7e01cc06585b91822312c0a2806305fa31b406e827d17e607f403e917a80a7014c2788c11028a018c0c38c2500fe16fc63680ed189606fc13e84eb1915014e065844700e630440a28f7d00c60c3419385df01da06fc645403f888e0362000cc93088e028c0008053007e01ac02c80d880d708d42df8c3e80b304d40368187183900fe649800100a600fc09a85bf00d60264223805900da032c01880b900f604d42df806b0132111c02c806d0196075c3c2878d030e16e40e68c1e80f7032c01881350086124430186090bf61694637807b00fa03dc23582b50a82122489c812280f72fd40dc8c2680db032c01880430b7216dc03f81a301de1e0c39d873503ae1dc42a0820480b3047c02c815900e604f2035c0e9039d01660c38073184900fe2df800100a6032c02c806305fa026406e806d00f631145f5803f00d501ee0658031026a010c08f836b088e16e413e81fd0f161e343b781a30f0a1ea43a182db0152023c03d8bc1012102a605482ab00e62fca054c187184501ee02181350f1a1d0c3c2878b0ede02e40478c8680db319419d8c7902c101662df805300020164036809900f60fb48d64099846a08e4620407b819600c409a80b918ce01ec623406d82a231b4625823900f501660a885bf0002014c0c6805919160cec63c8187184901660658031026a010c08f836b00da1e2c3c687d50ede068c3c2805901721d0c0478bc1190e024604c8c22811f04d405a812680db04d403687d5034604dc02cc11f06d6016411a85d51776306c04c8c4680db04d481d4053814600040c6813506d630b42df8c2b046a02440368151186e014c61781cf011e1e2c09b408f9772047c3ea81a3183202640478c3481330fb42eb81ef0b76026466e81f480a716fc61585b900a502462df8c2b0b72018c617805384fa07f43c581a3035d0006051844717a209140008bcd01ce05340264001888e02440e980a317a216fc5e78235006a2ed409a812517a603a40e78bd70676000402980c5178e0b8c14680a90bba1e2c5ed87d50ba904965da813501a2) (ReplayFast.packedGroup 6 0x3c3a01dd17500022664587801f160a122c007869d00762c5c0288af9215e2c940cc8adb06262a4c2a6840d075a2b240d78eba80a3000401d8b17001e45d4587801f160a122c4cc830d098e012c7f78b2502062a4c3588647075600349a589d514a21b1c1f0812d0a6e14e41f6841a809706dc58e403b8002003c34e803b1fde040c1d58b2515260bcc587801f160a122c0ab89d5161e1cbc0a8900700c201ca01dcb0f22ea1af485c8b1d27760b9401e82c0806b16d432381e6801f000400f8b05161e45d4245800f006a4ee4172803d1d2d00d63978f08801f2c3c57c8585001d007e587816502da2be456d92910b16003e2ae82971dfd00061868c9d00020fa45468a851522003c545859d02ca21b49eb8a8900120a5c4628a82801f1a6c3198a851522190c54691750b0e482c5438f1d0006003c54190a31e66101c0d7922b057a068c329807a801f260c01d81450a9d000600f8c9d0156096417986dd0d260004315800f006a012ca108ad5161621b432185b50bd22bfc28284510e95012e64e80ab04b2007c000862b001e00d400482f30dba1a4c2a180510096015456b886d0b6a17a48a98ace80ab16742a19093118a4f5c5624051993a02ac12c801f000218ac00780350a861b7425f806909e62b1456b9233241606bc573404b95a6424c580403595e62b4457a84990bd216cc1b88ae1108221b48678af0801f02ac000862b003e327413b83ad04b20bcc36e8693061a173432986bd009600d457988f111e62b4457886430932161c22882cf16ee179c1b8884310823cbc1c087e3072a16dc2dc848902ba056c0078412806b3274055800100961af4329862b04ee0eb412c82f30dba0c3434986ad006a240447e8ad515fe190c2288591097e0d7c41c815d02b616dc2dc873516ee17cc2fa87850812014461c404b8d7a194c31583ad04b20bcc2ce93df246a46ac1e5838f0f8e1f14087821f138100d601a8c9d0d7a194c055862b04ee1a4c1868ad316ee179c43440358a861ab464e86bd0ca6173400f8009015618ac13b83ad05e61a4c1868585097e015430485b70b72180c1af815d02b6012c8ac8fd1081618542f285e724563d346258863006a20cc39a83710cbe1f5c251841080971fe442d86cd0bce2dda000c01f193a02ac13b83ad05e61b74186869315b22bdc4858907161a1ab42a1858b009616745818451097e0d7c0ae815b017a2c5432986bd00aa16dc2dc873316ee1d942f3932d161a2b642c585430d5a3f9c8ac840b0bca48ac9e583f7010e2ba43ab8f3300020cbc64f4055897e150c35682f30dba1a4c41e87ff22b2102c30a85e700a902f625f86ad0b6a427418b404b961a32740558ad9003e2bdc2c58543061a0eb412c82f30dba1a4c05e8b150b8610340258ae913a61a749ab831306fe078c75440bd85e6194c8d58f130796293c1bb838e8097194436e83990b862c0c4368ae8803f32740558277075a0c3435f859f2772007c05e804b06d60db407f81e307ca04b4804838305ce17047db40ff86d6167c05e93b9036e059407f8a4507ca130207fd3b905ca410407f819f241610da07fc36b0b3e03fc74984cf07ca067207fc36b0b3e43ac26880ff099e39ea05ed421036e2c32025cc9d0156007c9dc804b13a6271c4e881b90c5612642d989c880973274055859f003e1afc2818277075a0bcc1c4830d0d26012c06f8611039a02f409681cf162a05942da86ab16061a6c29b81a51eee49d457441cf8d260e2405583ad193a167c00f81cd017a037c308825905e618ac16987b303ee1a6c7cc931b087a3e4a05ec277149e293431581f1017907361a186b915ce2c540dbc003036d012e1d6825905e60e2434983cb07ca0e3c3e387c510661ec43db831b039a0d0c02541cd84ee293c521862b03e212ca00fd3b90d7e0eb412c82f30ca64ba49ea83cb071e1f1c3e2821f1382007c52741b9993a4ee40b2859f036e14ec0018a0313d627f4355881913be06bc91941b783463ddc28741af9e66418c20381ff062a13e477883b683570f9432b935706d207ac995916f042a48f40b440ab815645d44c940ab85e63274349830d035602ac8ba898b131e26342a1869d10da26444cb909300d226544c486530d7a026679990a3013102ae64e859f27721a4c17981ab22ea05944c58979132e26344c886450932000c2288587034602ac287812d08163ddc4c08489079a087c3f341ab8dba0d0c0d5917502ca262c4cb920b132106ae8ba90411302262c4c7858b0b86265c4ca920b0ca64f7c4c840898b0a02220d2c6db1cb5000e26880031f95068e78885668343260c16989c2817b1aac05e419987be0f040b590f10746186c34182e8832f45d44c7418f85ca10dc74c40bd8bd2136204ec0bd01390626030850a830f09dc01e80db8c560eac3d0883301b60a02074c59501d10586288836682a34d145498a51163a19049a591751331053e35b84e8829b080467f867f2379052e31386e910ea1cfc43988330932162c2598371190216bc11d84350a8a3dd20a4c00b1439051612b825f1305050e8ba899904ae09644ea92bd152504f61a28ace826f018c74c403b8076270a09ac1231605049e2018390824b2b8456888b315e1048e0058a14823f061c8cc410583362ba207bc20d149d03b682080ec81df12cc9ff837081db1a443548589008a)))) (q (q (q (ReplayFast.packedGroup 6 0x22a000c0a9001e000c00080508007000c64e80210d7e01749dc9175001650849b58001006a2af44d3897b033626142c3864304be13ba01acc9d00424ee48ba800b28424dac00080350c5200ec4d5803d0b6100ee0059421000245d4905898a806b00048ba8988804300040258196800700048ba80451321000600790af0002012c0018a1115c22bbc9b58abd159e2b94574804515c607e4543825922ea161c32184ef27720412001c00f215e012c022869d015204d4315800b142600ec0019099004209640fc80548043003c507864301c20fdc36d8407141a12a464f87e0800300849b580bd0042338401a800126d6482c039400180024dac507403580424dac01a402199c20084025805f09b601145788ac107b218c40228b051582021c58185c504b62c02043c04515822c14584829b15a5017e0258021006a0f14351804515e202549fd4035808a003c50a402180423ef402f402199c2008401a800f1412287435480ca806b0084055803a804333840558021152e0f140768a928043017c67080ab010e0964318844f0972011436f83c50042016405d856d101a1f7c41980db01da00d458b40db889e2c8424f846307ee41ac2f3851f15bd00861e291750e5e00840768310815702ac67040c385ca04da055c0870156030c31885c50151030e2da8631163a2a4c31f825904162b6a055c05f0d82021c22784b9156e15b440680ab163a2c5c32981db15b502f60078a1c81572adc2e580a98c660d9c039405f810e18c426d8ce100be02ac05480c3017a145426d85c50379030e05484db00960ff2054c0a90156017c67080870096030c04ac6bf0129030e3188af915ea171457b40ab810e33840559344812b136c04a405f810e338405480ab09b6012c02f934507fa02f482093c5068902f68ba8b1d093e4ee42cf848b05ca00f42548e8a80bf136c9a286330d460bec7ab83bd27a21af43299175008a1b7c05e91c500be4d8c09d9361113604442fa90dd269215ba05ec3bd05f64f443518f57260205bc0b9827881570ffc0618b1c8153003c67080a9010e030c50e40a989b600ec00783e907e9025631980f8810f136c1108ac90b7a2b1a024c53d0b0a0122029c499091a122407791848097014c025942100162c32029c0530e9a01140078a151422287450d920b141d014e0078045026a1a74007850322ea014c3a6803b1436000c04392db06ca418c0508f33080e06bc953861924560af42f24087801e286c50680691439014e029800b20462b62029c00f141e021c1e5805306ae2822029c00f141e19348ba897d0e02140c02285a10b0a096404a85730c6232bc02940958e021cbc91440878d6612fc1304043808e010c28b407b81ea054a03ac7fd02f901ce0078a1a80cf0f7c8634055801e2822022d0af008901468ba897c8097003c50b4045808a012c436942080972c4c022c0450e9a00ea022c86d001e16740b293d702c2284c5078a0d1172284201fcef50e2e3b3a01dc00f14410086172803d0e5e3a6200fca85138e0f34521400fa2ea00044cc8b0f008a0eb412c8b1d0c5600840fb800f05021e8c42584b315b5003e1869175004248ac000801f001e1bdc38b803b066a0dfc168803d058a070401f4021a2ea00044cc801f163a003c5878f992796179c1fb80210c56012c7998ac9093e113c231859f0fba2b6c2398af8809718ac2c1859f15b60a5c40d40458002011201dc001007601160fc8a9280770004528801f0d82003c8ba8999061a096437b92330e2e1c4c01d85e716ee41ac7cc8b1724560114168803d058a0b1c78c81c104910116000801f163a18fc91991751332003c37b80db101a012a01dc001163a003c38b9175133209641d6803b008a27543228067030e07dc40693cb0097160c587859d160a2b6c27793bd1592101c57540458d3618cc3609175061a01147fd80a9264a4b947cc81891e7101168ba800113322c74315869b0c66003c1868189162e18fc33088430f3e0a040fb9319263645bc0b481c1058900ee8ba800113322c74315869b0c6609640078b0f061a00f40c48b170b6a18fc2ce81ab160a2b6c1058aea80431674582401f80022c94007858322ea26640fc8a93075a01cc000800f0b06007c58b8b2503f22a4c179917513320eb40108aeb0d322c3c04a8157160a14044ea4021964a45d44cc869d02ae275402a8a510096018478a80750232223200fc001164a003c2c19175133216d4323814303f22a4c1d6801f15d640048fd888114a20084592917513322b6c2d0888b02be2b22010c14322ea26647f88adb11162b2200fc001164a07e454982f30db2003c2c18b0f09b61a6400f8b0502ca2be414b85c315b5007e34c8001164a1ac40fc8a9305e60114587400f807645d40008999161e050c00f81e1160a122c0108b25001e1a747f7810315260eac0c682f302ae27540288b17009601ce5288055879e4bbc798881c80a345d400089990b6a191c800888120c23884564404b80c23c548c6840527350086000801f160a45d44cc8b0f03322b6c549845100422bac9de880d10221f248f083cb23562c5c2da864920262c72010c00103322a4c8ba8999163a18ac0258b170d7a46ac32993bb0796275401091e080972c3c8ba8adb163a126432189990c56007c582845109161b6c0a185cd0b6a012c3078af90fd6) (ReplayFast.packedGroup 6 0x270c37688730fd21f7c0a38aa10ca21674078856901962c3436b816327ae1e0454184a915321d543168b93089a119c6508f1b189100a606586950dda21ac0148fcf161a03f45814029810605640788a910dc6032c58686950dda21d439f886b1e3e054c763808d225609bc98583db02f207ec344830706c602b45cb8f431e7600a2056c0cb161a1a54376886b1e3e400458a86550c46189405686b512462b62056c22514d90236046859b1f52443c15d83390415020e03d808302a62a440bf8dee811b2c3404680ad0c9e171c57b40ad93ee3e9c4f5408d877e0702041c07b01e2032c5868695028e1bb443a873f01062aac7a193d71531020e0a3859d01e205b476c84a9153237aa03dcb030972032c58686950dda21ac7e7849315b1018e596812b2592054c031404d8756032c03c8a910036033c109402789b606f2012c1770655007631e82c3282e11ea007c01d001e004e7998201015a03ea007d0631e660074203800f03fe13e2007c013004a007400786190141003e20383dd001d00760268013213e009479990630496101c350845f09b6428c91592a70146009c2fb85cd009e16840a98eeb1dc20fac03d86c501e6107400e407b91520282027c6bd0ca6003a013cf3320c6092c01282090026427c58e84070196112422385f308ea062c0c28191238a009c141810f156901360898f33040202c2013c083075e0ec44bf40259e66080c831824b080e18d401280fb09f21334224804f1fb211ec0718319009900967998203022a02c2009cf3320c6092c20386350d4201ec09782fb04060d042fb81ff087a13f42238013004e0e841938025011a0e9a097c07b0dca131c8318f330d42159417581ff083e441a03dc4c700f502c602780a080f71a8431a8f3320c6101c2b2824b08920bfc2ad81ff0236013436180b108f604bc22b845305da01ea113c0411f7508967d38a62821f2e945b1810f136a2e7434787f481ff2c3c57c80ff14e62324532422186e643b210fcac7028614b45664217812a008414e8070842b2bdc56c8b0d162a2c0c2a68ac684270ec44cb421182ae3a62107c19d2841083635486d9096e4ec499d8337109d00fe2c3803e8417054c77d40d7902221dc06b420582ae030c2a181c683fb002c01d403f807e3be20fcc50722d507de244840b0a1d07d63478a1c83e3202439e86ff092507be0dd8a148123024489940b98d2a02e427141eb9f9e114424985870ae219cc1c6846c83cf249c83241d58c0221f41d78607201e1f0a031c1c10362063c1728e9906b2018c0ea89b883c709dc08f41d390121cf406b41af835e2b8a0b0c03b031e030c0d8819f0016189c28e81048257055c033402b805601c205bc35900c6058421b8d15016d019e0b591228083019c36086bd0d4e0104587812b0d1e4f0c2478b0b15aa074c586412b80e2010602093bf0d821a0c0a3812b02d644a40e7c1cf026d04ae03386c1028e297a020c04107be05ac0ab812a823f055c0e340418e1e1afc020855d08c1010636086bf0d0219ec02080f303c613ea020c6c103ce0eec1bf870f0e361af435f804103d6089c1129359068e047a0f5c68302d644a20f3c71b0d0632a20f1c70b1dbd019e36086bd0d7e1a0c0f18af515f21a3c033898f03ce272c9e883ab0a5e21c43f983bb013e4df457b41e78d7e019c14f80c280cf1a0c1df806683c71afc01040c382ae030a0f0c04f08f5077e34a858f09bd077625f849310161ff41859159062e110a0ebc9690285075634b90728147028c5ce8349171906c60b081b083a7190c90041cf9382290c5248f491301005637184d7002907360b68056800300043bb41cb800250720dac0010369070600081ca8037000400d41bb8002125a0dcc001076506de00083f8835f000429141ab800211c20d2c001070d068e0008384833b0004194419980020ac20cbc00122bd063600081ba831300041ce4187800209ea0bec001127905ce0008b1a82df000497041698002501a0b0c00120a9057e0008b6482bb0004824415780021cc20a9c0010e5905460008912828b00044cd414380022b2a09dc001122d04de0008a52826b00044eb411980022d5a088c0011375043e0008ba68207000458c40ff800229f207cc001152903d60008b3e81db00045b440e180022b7206dc001164d032e0008b1e818b00044de40bd80020f22055c001143d02a600089b2813700044d64099800226da04ac00115d9024e0008b7e811700045ba4087800226ba03ec0011699015e02b935906560ea422c845b005b0c240164073800201e400d407180022c4202fc001160d01760008b2280ab0bcc36b887f10fa214439e857c80a350841fa83af096e1a64281853d22361574438805100aa329c0384055875e446c438886b1f9e1b5c17980930d32140c53c80550d4e0e6c53f865300be01742ff862d0c5e20fc52c8981013629ca02fc3af223621c43e9869924060fdc43a873f10d63d2c7e782f3071e208c3068981107e29cc9828a591ffe299202ec3cb0e4e167453288c314e501561d7911b10e214f417986d7096e1a64653885080a30fd41d7911b10e212dc36b85030aba14f4062404ba7b221cc41987e90c4e161c24c920d10f619cc42a404580020a4201ec0010a4e2c9a01dc00100f900d600084f68043000457d400f8d420262001c0010e5a)) (q (ReplayFast.packedGroup 6 0x3b649b38f3b02da160c0e2868109aa027400a8219037201c406d809501c2008420c815d00ea21fa043c3890e5e07f406980c50132021c4c0809b052602a2069c1b50c56096403880db012a0384072805e81970f2c05c80cb01a6190427380d71302486443e873d001645ac4c640d78016034c1e583e103361a5415384dd03f20f544a981a681a70f2c8f983e10016267457793f314a9032e05c80cb133a02e406583cb02ae0c441f0829905ea2952065c6410796139c05c800b0195033617282108197189c1e5872f1d320b941f08981243221f439e87b9131902e61f383e50171032624c80e08187189c25988430e7a07c48b58ae28183189c0cf819b115e2ec205cc2e5004e047c0ab8e9903fa06c40cf84150d1e02e49608fad208232cc06140b9823e055c0d88627004e07f420a82e51d32067c0c78161116605bc2008873104e20cc09340b7823a065203bc65700ed028e35985930d2e257204fc04d036e024405c8421091e027c25581810096003a04fc1b7009a02e42108091004e028c376886b1f9e4ee404f8e9f030101369a281b701821084026847f1f6a0602026c04d268a030421081b7091e16240c0806f0756028c57e82eb016d030602681b701223fc40b28181013e3e9c43e873d20ca11fa05cc86d0099014631686ea809b10c40db804d017205b40a383f50036446c4358f4b0906014404f93b90b0228cc25540b9836e0244210804d004e028c376886b1e960fd405c8483013e1afc9dc859f095628cc0b440b9886206dc1fa80510905013606080b908624d140c08a1d036e059404f839b096e3e9c026887d0e7a3cb4549826b1331030605c843119c24d140c081b709960df4039c3ab00e502e69a28431036e108426184a1217902de25581b70ad206040e78f4912fa0db44cc40a3836e06ec1d7848281231a5c0fa408381064ea40418091039a2732048c02713b2003c09a89bf02d6020c79189791e5a21ac78f87c113962cb44e086b5225e271a041c027001e0f2c09a80cd10fa1cf404183a5137d020e09a862700161ee44e44027804e02e4041402d860e00b2013c0a3004e003c0a393bf095202e41a880911d123be421b819f06b21c4c2324091828e009c05180b9001e0d441ef8091075612a49df80df016e3a22051c0a30173055c11340a3828e028a056c6270932161c2e840a382ae037400782e5031e06c40e382110d1e0d649ec887110ea1fcc39f88850216030a048c16b02ae44c2041d3bf05c9019e2c381f11f99009e0ab8026808304dc8b58a44804f4efc020800f0216002414f811f004e3a6416983591372019c102837f1d622602020c10b053e010444e83b9001e047c061802703623a64313868f06b2067c46182cb031e1324082405581c2482c02e404d8d2e0152019c131006500e600d81ee805316142b1402780820632007cad9001e009c01480390172032c5868487132d00e69dc89d28053003c01393b913a6003c0138029075601ec05c80cb161a2b649df8a4f0b0e2a4406b87c90f2500a60b7815700520f942cf93b901720484308861b161a2b6407b8e190b0e39aa014c59f0d7e05a2013c04d163a00e40568b2101961a3c01390650dd200a40c180dd158d009e05c886b1e3e44bc5b180b917e217e4013403980722c7400780b90196020c0518a3d0b1202447cf80c08147003c58e803901062c8406580b9165a1624048887d03a60ebc548409181722c742c48bf12002193c58a806113a5020e59680b90196020c5d48a39156a4744354886b1e3e44bc5b14039801e054c04880a3007215ea056cb1d0d522ebc53d40a3898e32d415c4039898e22741a08521165a054c05c85690776386c07b80391642095473540918cea003a013c0b901963ecc56c400f817215a401380c901220f7c574800f03960852014c0290195024605c85690192028c5868b1d0172034c57b8ad90122038c74f4091819602e4013905f015a0ebc04840e3861a032c34780b9004e202c4078fcf0ffa1fcc43a88152202222406c8b73040e26c206cc68f097e1ab4185854322b224147e885ad0b5610ac09f942c81a702e40658aab03ba2a82064caf7161a02e42b4839f0196032482f8b1c8193009c574800f158d030601380ad815a28c205ccb03009a21b47f88153161a2b64254939d158d02c694d84c90d46046c8e983c309fe11e425e40ad801e28a2046c301276e05dc89583108107032c00782de809b009c5744029801e268a013c04d1606009c58680cb0d2a00a4590907315ed00a625c8b0d004e013401480cb0d2a2c8464682550192293c4378b1510fa018422e89d2804f009c041807b15ed020e586804d16062b6401383e50a7a053c0e58b1480f7055c7b0402780520e24013404d80f62c84026859b00522c34065869526ce2b6406c8ac680f7013401480cb0356274c0b693d7020216045638a1b07964fda026c0cb161a1a5457b853d009a2c8456c858b203e4f5c563404d961a00a40658ad90a7a163425b86b301721a5406087fd0a2603ac45290b51e86034c7d38055230d00a60658b0d0d2a00a41d58a9100f62c840418b03270a166c56c8af72646013410f4083819601ec5908a91161a1a5425c90730fb22bdc35a8b2d149d01ee0658b0d1522051c56c8b030b0e22cc31793bf132d00a603d80290106032c34a81ab028e) (ReplayFast.packedGroup 6 0x16602b87010845015e02c8abd0016050c31380370e021cbc02b8061090a2b0c5608a0d14821a5c2bb4061806e2af4380872f00ae002c030870101260002030c3ab0085015e0b5805704d60f6c0aa8fb91d31016602c858302861a5401b8061158210cc9c283ab28062902030c1430d2a00dc2c98595157e47f45968a5680b3050c34a80370a3207cc1d58079158100de541803707a2025c0a18ac915862714347806100ca0dac0378abf20e616344828ac110b61b8c78f8059014901be0308a83006e2b0c564809712a62aec560804307160c72030c14315062b2434786a9006e0f444e280970072018456181430b1a2574007406582861a3c54183d1138a025c17c8167157e41cc2c68ac10dc601645628647274e268c881898880c32afc030851b0087050c560806f157500de0a18a83012e010c0ea8037157e1c0403e808707f6046c0a9812d00c9021e0a18a830086075450e843b001d01f60218143157a07e40074043806e2afc02185a902ca2ce2021c037157e025c2c4858f0086146c5604043812e2a0c0a18061165e2ca44ed895306f635dc511403780fa00dc2c68b2a806f01f435981430e0e21fc44187d30ffa1cfc0438abd0d2a12dc021942105ba14b47a190cd006e023c564408782862a0c0ea807d1446025c281814315061acc383887d050e2b0c43f87f302362b24347890520e60dac17083ab07860e4c4cf8159016101f600781431506165c0ea907510fa1cf4359862700fa077c55e800b03ae021a03ec07d1449025e5208a83015e2b22049ca0d03da050a048c37f013e3ada001c0270e5e01fc001818f0382071c2c4843a81174f5c19c40898c821ad41b0408781221baa03ec00b2841014e0ed809701e9012602980310092011ca10820f010e022c03e83430111022e90584990116258c0494089a84201f4076811901120f8a043c0310136021a04bc4990c861fa44198489215a0dc2043c047004e0622029c05f00630124018805315c6021c1f782cb2841021e57180470d1e189c1f2942102f6126416585b319024f345c2405395a600c6023804900a61a3c3139421063e10044ba887110d621d43e987f31f9e1cfc04383430fee12e4271803114ba24b45a88ab71f0616ac2d68f21094a128c30280a713c6056c09c918721da0ebc16a85ef012d029e49686e1231a01642f38a2f01aa088415040318fee100443a873f10d63f3c43887fd06161ab42c292431f8a40442f785ed006216aa043c40110ea1cfc4358fcf10e21fcc3fe89750d1e24a45a28b4706161ab425f85852486076428985ef0bda16ac2d6810d0061014e023868f0c4e01242288643010e0a7ca1085310132161c24c80c3241607c44a1840100ce48342a987e5108621ac06886771f9e3d2c0f5805321e5021ea10868f0a62012c90589ee80930124023859f02de4ee4a108087015205cc05340a98d1e482c19f804b13e1029e2008873104e174c1a180a714c1021e2cf802702e6068a024c04715c60d0c0b7859f15c6011c820804912ea05cc53840498b3e009c0b981ae808f2c14024805d010e2b6c31380471166161c5874047808e14ec58780998c4e07c42c384990af1011e22893b913d2167c3138b0f03e2161c24c80470fca07dc5be404788a2140c31381f10b0e12643f288171086019c24485490b560dc4023840b085205042f5850f129a155a043c05d15b62c3c57c86270a3a230c2e48aea809f055c090404980ba1af4329816f009e021c5878af906620264597804920ba17245a54099897e189c28e88c30926172440681db1579021e027816f15f2194c35e805d004e2ac45ae8b0f0596021c57183af0291021e59d8b5d0c4e0cc425686ee809f021c0b78af900ba2c3c04c8b5d05962b8c005804e813305bc5878331010e2be435e805d0c4e12fc0548091241a26ac04c81e28153001c0e54087819e01740b78b0f160a2be425f83310c4e009c0488a1d010e483455183af05e6088c07f809b87ca072a04cc157259d00e61d78038810f02443744019a772037c9748611003101fe97f93bf090a027c1bf81531d6d004e059863d00263ccc20381130402078200ac1b1002a4c3c01d401583624c3c0a280f904b20be431581b1109a036c00380e1002a017c0748595020601648938655043a187c91e8cb6802b03840fe809503621b8c4a980590042040c989805c800f02e4003801500fe020c0ab80868107055c1eb808305ca189c1e583111d320b4c4c0921910fa1cf43dc800b0829021e17281a11d3101fe00a800701720f2c1ed83e10e5e07f454b8a3f05b22a1a03aca8d150e14b45444015800e00541ed80f8802b055c0d8400781720f2c065800307c2001c00a80c900e1005606d80151302042408840158c8218ac33188411e3e486409b4007871202e439780cb03fa0f2c00a80070ad205b425481871bda01d48ae81bf035a071467b8dd11c5a082c03f81330efe140c0af80da80eb02e439780150196000c1c481fd0796001c0b684a9030e37b42b4829f00ea06a469c8dd1018e09fa03ac0150172032c00183890e5e07f41e5800702da12a42b4829f00ea070c0c38e2d1a7237446f68267113d01d61c480b90e5e032c0fe801500060f842548389172a066467081a4800f01c406d809500be001c0a140158172032c168800307c20e2439781fd010e))) (q (q (ReplayFast.packedGroup 6 0x4400680270065004600880031509004600680030c4e190c22884990b0e026403381f1006605043f28843004e12242a481b30966232c46784290afd000e0068627004200a4377887310d61fa47e780030c86114424c84930b0e02b404c848d0cd215c4025808480070084006862700521bbc43a873f10e21fcc3fe80150ad2239400193b915a2011c2c280d8800700fc00a8029001a008400b8a0f00721a5c47488e50c4e1bbc43887d3071200240278003138e015c00f8acf04be0b3425c806d02b20104568859f25d204b480480bf03a2008c00c8011264e3e4a020c6270dde21d439f88710fa621cc3d2858524061fb47a1842f03d219748768231056500fe00b8a0f05e60084006862700521bbc4358f4b1f9e00549b6838f138e18349dc8058807300341e583e726da271a014cad5002e00841c4800d0c4e190c228802904ee02f4642901310e6474450b402980520024009899280530054014800c802f00540068569002d00a62b48030804300540068569071200e400bc00b00610056006803315aa00346768014801300a4013803f0016003402080390042002400b8a1715aa1a5c02884b510d62bcc7a593b900f6273c3c98a4a8083008401480271519002601f800b0052009c0048017001a189c0918a8b0a4a1a5c569842d0c862bfc25486eb03ce21cc0218242807f005c254942102ae21e201acb2d0121005600680331625002601a803f0012009c56f4009807e00d456f803f002a2b3c022801b011600fc00a813d0082254c00440458116055c76384d10083055c01f84a915b64104779403f806a005400b84a9007e009c397808d268900fe37180452842003420b86270f7221cc419829504761f7c24a844d08ce0b2c020803f1512055c9608a96808312540204045889a190c00686270dae2b945778027150e01140f381b30cce0a8c420883500d609644e4807713190116543800d0c4e179c02288731066010c14a4045a0ca1bbc15190f90089010e11d8495089a003431387df08ce00fc020c157194500fe22686430c4e1b5c809888f0102166201ac70100531cbc083401582ca0054579802182ae14cc00b4015802a005c254802110da2c4a010c87910da1cba00ac00b00e61c0439786b3001a005c2548879142e0bc456a400d801a1c04013804327ae00340138015009203e200ac00d0e02009c0218157002607f2006c15700ba036c006807100522204419803f002a00848f28013002d00860108503001a01742f385e9006900fe02e80db004201c4014887f0fe6140c006800b01561a4c09b809f224a4df42f38035807e040a010c07100420174006800b01561a4c06d858d1fea21fc3f9804d1e99003606d805d012a01c401a8021001a16342f3855e806b025402e807101b61aa40ab802910fe1fcc7c583e30bce040c07080550536017c00b910f239605c40ba803503ca0adc01d821b029900a649280e0801b036c2818029001a085c00b4029812a017478b885b1e3e3e9c070400d81b6508402e85e90206025429f84b70a061a4435486d902ae16347fa855d10fe21f44418cad0ffa1fcc428873d041a00a4177804100be00548c680cf276e04d4055801b001a03e201fc02120c6038432186c302ae017400b81870c52113403884a91dfa328c652803f01b6163c49288810fd220cc029883b10f6195409a403f8bce009c831803e809b179c02680db004e418c021404d81c2190c2f3800b0156136c0a8813b0e021acc02e8693105217bc2f6888110fe1f7c3f488330fe61a848318017030e18a422681170b4e0a54063804d0da2151c02d87cd069e118a026c05d02ae02ac0a88375009a0b5c00a875304ee18dc8df8128806715a405d85cf0c4e00cc7d98451093207c4033809912361f9442181410a921224077927a806715a405d8adf08762b6a001c63b10e620cc313886b1f9e0dc402b865f0946129424886611e9621c43e9804f08be000c2b48a85138e2b3c06082d30f260b5434a84b9016618f4521803307ee11f423b93d50896016641f8ad08067290c474920309c21394568853b0a9600cc2cf812d172202d202bc645138d013e009800b000602f40cb8057009e000417286271cf2067c464807b07a9015e1728587033e39e2027c0030016065c31d8873106602f400081fd0c4e013c02b88c907aa12ca02bc2e5003e067c213404f8016000c05e81970002167c76240038ad2000a021c0db00e2010c01f80090b3a21b40ce8021002e2314070404380be00fc010801700ba01a4038403f80f6010c06f86191ea24ee407c817d007d010e254818700e2010c027403f80e203842548187007e017a021c0e10b3e186438a8f511db6017a00bc143002e010c46e88e11586283434b800f1576015c9dc814b157d015e00b800f1576189c5618043004e075c50686970dd621ac7a58a8305e627149b6804b28460f2c56081590ad5010e00b8043157e04042cf800f15822b0c2548abb076a1192021c00f00162af456182cb1575005e5668017001d00de04193a8802f00dc02b83cb0286190480c93a90126005c55e8695270e21ac78f8043165a2afc35991ef06c22b02021c14300ae0f2c01b93a92032024c00b8abd0d2a4e1c4358f1f00860224520401780ae0f2c01b93a92032024c0b5935900c201640bc8017008501869878fb90199) (ReplayFast.packedGroup 4 0x1b8c0b68f3b0cfa1a0400e8319019e02da000c00d0002005400981fd0076002c4a98005131a263c2968992800b004c00680150076002c4a981fd00220ec47639421000a1182005c00d000200540fe86410022002c4c68f2b1489002e005887d0e7a45ac006400b801a0004320801300224e2c4c084e702ca291c7d383c68003002c9a2800b002a00240098b25002e3fc40678aef0036410400080051e05005e0058015002600f40fe803b00022bbc4a9800517363c0a00ac00b0e5d004e0ab800b00062c243208011001a189c58281c900260c341d7822b23a200ec95c89cd10e609944138833201a0052009c003160a003400988730801004e001812315c6002c0e48a1505f22c2458286a9001a1a3c32080110c4e209c4198013132214a40c79149257221c43f99309002b2c042018ad28027033c004400b801a189c00880150006005c09191d110e600240058ad30c86004c4c880bd01ce112c05040138026002200bc015001a00c40084015a7ae0022008c00300122a2c9eb8011002a003403a8a96802b00240018ed9151500460018a8b1fe20022001c00300222a3400a801702ae00d200bc00d00fe4d3c0138036802b009c0088b13004e15a45a78011001a189c00a800b024a47bc5724015801200bc006801115e600ac0518a168023)) (q (ReplayFast.packedGroup 2 0x340048001004e0014003800308aa473c03c921d004a0a8c1d5858307960f6c0f981c080070004002800702d6009c0018009001a189c58486410016292435a8241142a1a5c8538193013a097433f90a30059001e00393a880170004002930f00c5001600080dd00110006004801300023fc485b80b308aa) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26729 : (runProg 6 (evenMask 217) (s26729,get4 s26729 0) p26729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h112 h114 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z897 114),(R (R Z5294 u112 112) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1746 114),(R Z6168 u64 64),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u53 Z2725 53),Z7423,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3884,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1098,Z5508,Z1098,Z1098⟩,⟨Z1984,(R Z6529 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R (R Z7663 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u110 110),Z6899,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3211,(R (R Z7844 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5089 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5786 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2347,(R Z7162 u64 64),Z2347,Z2347⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R (R Z5351 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1817 u103 103),Z6249,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),(R (R Z7470 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4204 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1130,(R (R Z5538 u103 103) u120 120),Z1130,Z1130⟩,⟨Z2046,Z6661,Z2046,Z2046⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7699,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4468 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1317,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1317,Z1317⟩,⟨Z2221,Z6976,Z2221,Z2221⟩,Z3259⟩,⟨⟨(R u79 Z733 79),(R Z5131 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1495,(R Z5834 u120 120),Z1495,Z1495⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7201 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5431 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6353,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z7556 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,Z4314,Z334,Z334⟩,⟨Z1165,(R (R Z5590 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u57 Z2099 57),Z6742,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3038 121),(R Z7758 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4552 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R Z5692 u112 112),Z1363,Z1363⟩,⟨Z2247,(R Z7036 u64 64),Z2247,Z2247⟩,Z3341⟩,⟨⟨(R u79 Z749 79),(R (R Z5209 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1536 78),Z5918,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u114 Z2605 114),(R (R Z7261 u46 46) u110 110),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z5459 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z6448 u64 64),Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z7616,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4423 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R (R Z5608 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2157 u46 46),Z6812,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7816 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4620,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1389,(R (R Z5733 u103 103) u112 112),Z1389,Z1389⟩,⟨(R (R Z2291 u112 112) u124 124),Z7105,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3386⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5258 u103 103),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u79 Z1596 79),Z6021,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2661 u113 113),(R Z7342 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,(R (R Z5327 u32 32) u96 96),Z911,Z911⟩,⟨Z1760,Z6185,Z1760,Z1760⟩,⟨(R u53 Z2731 53),(R Z7433 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z3958 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1113,(R (R Z5512 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1998,Z6577,Z1998,Z1998⟩,⟨(R u121 Z2944 121),(R (R Z7674 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z6916 u64 64),Z2194,Z2194⟩,⟨(R Z3235 u64 64),(R (R (R Z7850 u46 46) u64 64) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5115 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,(R Z5793 u124 124),Z1447,Z1447⟩,⟨Z2404,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2404,Z2404⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z5359 u120 120),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6285,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R (R Z7475 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4222,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1135,(R Z5548 u124 124),Z1135,Z1135⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6677,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3000 57),Z7715,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4513 u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1335,(R Z5655 u103 103),Z1335,Z1335⟩,⟨Z2225,Z6990,Z2225,Z2225⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u79 Z737 79),(R (R Z5141 u103 103) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1499,(R (R Z5849 u112 112) u120 120),Z1499,Z1499⟩,⟨Z2472,(R Z7226 u64 64),Z2472,Z2472⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6377,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z7572,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4362,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1178,Z1178⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3067,(R Z7767 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z580 68),(R Z4573 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1368,(R (R Z5713 u103 103) u120 120),Z1368,Z1368⟩,⟨Z2254,Z7051,Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u79 Z753 79),(R (R Z5237 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1548 u96 96),Z5961,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7277 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z5471,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6469,Z1951,Z1951⟩,⟨(R u57 Z2917 57),(R Z7622 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5613 u32 32) u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2164,Z6833,Z2164,Z2164⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7829 u46 46) u64 64) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4658 u112 112) u120 120),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1393,(R Z5745 u103 103),Z1393,Z1393⟩,⟨Z2295,(R Z7117 u64 64),Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u65 Z840 65),(R Z5263 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),Z6041,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2671,(R Z7382 u64 64),Z2671,Z2671⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5342 u32 32) u96 96),Z940,Z940⟩,⟨Z1788,Z6213,Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R (R Z7449 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4139 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1122,Z1122⟩,⟨Z2030,Z6609,Z2030,Z2030⟩,⟨(R u57 Z2949 57),(R (R Z7678 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1300,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1300,Z1300⟩,⟨Z2210,(R (R Z6942 u46 46) u110 110),Z2210,Z2210⟩,Z3244⟩,⟨⟨(R u78 Z695 78),(R (R Z5119 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1470,(R Z5801 u112 112),Z1470,Z1470⟩,⟨Z2412,Z7186,Z2412,Z2412⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5378 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6305,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R (R Z7483 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4261 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1151,(R Z5563 u124 124),Z1151,Z1151⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z6693 u46 46) u110 110),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7726 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4522 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,(R Z5662 u103 103),Z1339,Z1339⟩,⟨Z2236,Z7007,Z2236,Z2236⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R u79 Z741 79),(R Z5161 u120 120),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1509,(R Z5871 u120 120),Z1509,Z1509⟩,⟨(R Z2479 u64 64),(R Z7237 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R Z6400 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R (R Z7584 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4372 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z6763 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3075 u64 64),(R Z7786 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4590,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,(R Z5720 u103 103),Z1373,Z1373⟩,⟨Z2259,Z7070,Z2259,Z2259⟩,Z3373⟩,⟨⟨(R u79 Z757 79),(R (R Z5242 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1568,Z5977,Z1568,Z1568⟩,⟨Z2634,(R Z7282 u64 64),Z2634,Z2634⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z5483,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z6485,Z1969,Z1969⟩,⟨(R u57 Z2922 57),(R (R Z7639 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4433 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,(R Z6855 u64 64),Z2177,Z2177⟩,⟨(R Z3183 u46 46),Z7834,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1404,Z5753,Z1404,Z1404⟩,⟨(R Z2319 u46 46),Z7143,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3424⟩,⟨⟨(R u65 Z851 65),Z5272,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6077,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u50 50),(R Z7397 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,(R (R Z5347 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1813 u103 103),Z6233,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),Z7462,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4182,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R Z5521 u103 103),Z1126,Z1126⟩,⟨Z2038,Z6633,Z2038,Z2038⟩,⟨(R u57 Z2956 57),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4464 u32 32) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1310,(R (R Z5645 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2216,Z6965,Z2216,Z2216⟩,Z3254⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5124 u32 32) u96 96) u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,(R Z5814 u124 124),Z1474,Z1474⟩,⟨Z2439,Z7195,Z2439,Z2439⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3805,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5399 u112 112) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R (R Z6333 u46 46) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),Z7506,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4266,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1160,Z5586,Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),(R Z7732 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4536 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R Z5680 u112 112),Z1346,Z1346⟩,⟨Z2241,(R Z7026 u64 64),Z2241,Z2241⟩,Z3325⟩,⟨⟨(R u79 Z745 79),(R Z5189 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1531,Z5894,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R Z5451 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6425,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7601 u46 46) u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4406 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1198,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1198,Z1198⟩,⟨Z2131,Z6791,Z2131,Z2131⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7794,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,(R Z4608 u120 120),Z599,Z599⟩,⟨Z1379,(R Z5724 u103 103),Z1379,Z1379⟩,⟨Z2270,(R Z7081 u64 64),Z2270,Z2270⟩,Z3380⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5246 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1592,Z5997,Z1592,Z1592⟩,⟨Z2646,(R Z7292 u64 64),Z2646,Z2646⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1078,(R Z5500 u124 124),Z1078,Z1078⟩,⟨(R Z1974 u110 110),Z6509,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7648 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4439 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2184 u110 110),(R (R Z6878 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3206,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5060 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1419 u32 32),(R Z5772 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2342 u110 110),(R Z7157 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3430⟩,⟨⟨Z869,Z5283,Z869,Z869⟩,⟨Z1734,(R Z6100 u64 64),Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R Z7410 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z899 114),(R Z5303 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1750 114),Z6169,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2726 53),Z7428,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1101,(R (R Z5509 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1986,(R Z6532 u64 64),Z1986,Z1986⟩,⟨(R u121 Z2938 121),Z7667,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R (R Z4444 u32 32) u96 96) u112 112),Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6900 u64 64),Z2189,Z2189⟩,⟨(R Z3232 u64 64),(R (R (R Z7845 u46 46) u64 64) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5102 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1444 u124 124),Z5788,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2401,(R Z7166 u64 64),Z2401,Z2401⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5352 u103 103),Z967,Z967⟩,⟨Z1818,Z6257,Z1818,Z1818⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7472,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4212 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1131,(R (R Z5539 u103 103) u124 124),Z1131,Z1131⟩,⟨Z2047,(R Z6669 u64 64),Z2047,Z2047⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7701 u46 46) u110 110),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4478,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1325,Z1325⟩,⟨Z2222,(R (R Z6978 u46 46) u110 110),Z2222,Z2222⟩,Z3260⟩,⟨⟨(R u79 Z734 79),(R Z5134 u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1496,(R Z5835 u124 124),Z1496,Z1496⟩,⟨Z2459,Z7221,Z2459,Z2459⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6357,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),(R (R Z7561 u46 46) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4318 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1172,Z1172⟩,⟨(R u57 Z2100 57),Z6746,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3039 121),(R (R Z7759 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4553,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,(R Z5704 u120 120),Z1364,Z1364⟩,⟨Z2248,Z7038,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u79 Z750 79),(R (R Z5222 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u78 Z1543 78),Z5934,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7263,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R (R Z5460 u103 103) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z6449,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7617 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4424 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),Z6823,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7818,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4622 u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1390,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1390,Z1390⟩,⟨(R Z2292 u124 124),(R Z7106 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3388⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5259 u103 103),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1597,(R Z6028 u64 64),Z1597,Z1597⟩,⟨(R Z2663 u113 113),Z7351,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5336 u120 120),Z917,Z917⟩,⟨Z1765,Z6189,Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z7438,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4122,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R (R Z5513 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2000,Z6581,Z2000,Z2000⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7675,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z464,(R (R (R Z4455 u32 32) u96 96) u120 120),Z464,Z464⟩,⟨Z1282,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1282,Z1282⟩,⟨Z2196,Z6926,Z2196,Z2196⟩,⟨Z3237,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1450,Z5795,Z1450,Z1450⟩,⟨Z2406,(R Z7171 u64 64),Z2406,Z2406⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z5360 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6293,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),Z7477,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4236,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1137,(R Z5555 u120 120),Z1137,Z1137⟩,⟨(R (R Z2078 u103 103) u112 112),Z6681,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3001 57),(R (R Z7719 u46 46) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4518 u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1336,(R (R Z5656 u103 103) u112 112),Z1336,Z1336⟩,⟨Z2230,(R Z6991 u64 64),Z2230,Z2230⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z738 79),(R (R Z5145 u103 103) u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1500,(R (R Z5851 u112 112) u124 124),Z1500,Z1500⟩,⟨(R (R Z2475 u46 46) u64 64),Z7227,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6381,Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z7576,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4369 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,(R (R Z5596 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3072,(R Z7768 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z581 68),(R Z4574 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1369,(R (R Z5714 u103 103) u124 124),Z1369,Z1369⟩,⟨Z2255,(R Z7052 u64 64),Z2255,Z2255⟩,Z3357⟩,⟨⟨(R u79 Z754 79),(R (R Z5238 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1553,Z5965,Z1553,Z1553⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z7279 u46 46) u110 110),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z5473,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z6471,Z1957,Z1957⟩,⟨(R u57 Z2918 57),(R Z7631 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5614 u32 32) u96 96) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2166,(R Z6838 u64 64),Z2166,Z2166⟩,⟨(R Z3180 u64 64),(R Z7831 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4660 u112 112) u120 120),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1394,(R (R Z5748 u103 103) u120 120),Z1394,Z1394⟩,⟨Z2308,Z7126,Z2308,Z2308⟩,Z3417⟩,⟨⟨(R u65 Z843 65),(R (R Z5264 u103 103) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6045,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,Z7385,Z2673,Z2673⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5343 u32 32) u96 96),Z941,Z941⟩,⟨Z1789,(R (R Z6217 u46 46) u110 110),Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z7452 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4140 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1123,Z1123⟩,⟨Z2032,(R (R Z6613 u46 46) u110 110),Z2032,Z2032⟩,⟨(R u57 Z2950 57),Z7679,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4461 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1302,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1302,Z1302⟩,⟨Z2212,(R Z6945 u64 64),Z2212,Z2212⟩,Z3245⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,⟨Z2413,(R Z7187 u64 64),Z2413,Z2413⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5379 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6317,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7484 u46 46) u110 110),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4262 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1152,Z5564,Z1152,Z1152⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z6697 u46 46) u64 64) u110 110),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R (R Z7727 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4524 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,(R Z5665 u112 112),Z1340,Z1340⟩,⟨Z2237,(R (R Z7018 u46 46) u110 110),Z2237,Z2237⟩,Z3317⟩,⟨⟨(R u79 Z742 79),Z5170,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,(R Z5872 u124 124),Z1518,Z1518⟩,⟨(R (R Z2480 u46 46) u64 64),Z7242,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3839,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1018,(R (R Z5441 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1903 117),Z6405,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z7586,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4374,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3077 u64 64),Z7788,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4596 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,(R (R Z5721 u103 103) u120 120),Z1375,Z1375⟩,⟨Z2261,Z7071,Z2261,Z2261⟩,Z3375⟩,⟨⟨Z758,(R (R (R Z5243 u32 32) u96 96) u120 120),Z758,Z758⟩,⟨Z1571,Z5981,Z1571,Z1571⟩,⟨Z2635,(R (R Z7287 u46 46) u110 110),Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z5485 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),(R Z6492 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2926 57),Z7641,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4435 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2178,(R Z6868 u64 64),Z2178,Z2178⟩,⟨Z3197,(R Z7836 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z633 78),(R Z4714 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1409,(R Z5757 u120 120),Z1409,Z1409⟩,⟨(R Z2320 u46 46),(R Z7144 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3425⟩,⟨⟨(R u65 Z854 65),Z5277,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z6081,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2695 114),Z7399,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z5348 u32 32) u96 96) u120 120),Z958,Z958⟩,⟨(R Z1814 u103 103),Z6237,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),Z7466,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4194,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R Z5525 u112 112),Z1127,Z1127⟩,⟨Z2040,(R (R Z6637 u46 46) u110 110),Z2040,Z2040⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7686 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4465 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1311,(R (R Z5646 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2217,Z6969,Z2217,Z2217⟩,Z3256⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5125 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1476,(R Z5815 u124 124),Z1476,Z1476⟩,⟨(R u79 Z2440 79),Z7196,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z5401 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6341,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z7511 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,Z4274,Z304,Z304⟩,⟨Z1161,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1161,Z1161⟩,⟨(R u57 Z2091 57),Z6719,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3015 57),Z7751,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4538 u103 103) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R Z5684 u124 124),Z1347,Z1347⟩,⟨Z2242,(R (R Z7031 u46 46) u110 110),Z2242,Z2242⟩,Z3327⟩,⟨⟨(R u79 Z746 79),(R Z5190 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u78 Z1532 78),Z5898,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u114 Z2598 114),Z7255,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),(R Z5454 u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1917 117),Z6429,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2872,Z7602,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,(R Z6792 u64 64),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7796 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z618,(R Z4610 u124 124),Z618,Z618⟩,⟨Z1381,(R (R Z5728 u103 103) u120 120),Z1381,Z1381⟩,⟨Z2272,Z7093,Z2272,Z2272⟩,Z3382⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z5247 u103 103),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1593 79),Z6001,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2649,(R Z7306 u64 64),Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1087,(R Z5505 u120 120),Z1087,Z1087⟩,⟨(R Z1975 u110 110),Z6513,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2930 121),Z7649,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4440 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3207 u110 110),(R Z7841 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z638 79),Z5063,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1420 u32 32),(R Z5773 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2344 u110 110),Z7158,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3441⟩,⟨⟨Z885,(R Z5285 u112 112),Z885,Z885⟩,⟨(R Z1736 u50 50),Z6137,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u53 Z2722 53),Z7411,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z905 114),Z5305,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1752 114),Z6173,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u53 Z2728 53),(R (R Z7430 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1104,Z1104⟩,⟨Z1990,(R (R Z6553 u46 46) u110 110),Z1990,Z1990⟩,⟨(R u121 Z2940 121),(R (R Z7669 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z456,(R (R Z4450 u32 32) u96 96),Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2191,Z6905,Z2191,Z2191⟩,⟨(R Z3233 u64 64),(R Z7847 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z5105,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5791,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2402,(R (R Z7167 u46 46) u110 110),Z2402,Z2402⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,(R Z5356 u112 112),Z968,Z968⟩,⟨(R u4 Z1822 4),Z6273,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z7473 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),Z4214,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1132,Z5542,Z1132,Z1132⟩,⟨Z2050,(R Z6671 u64 64),Z2050,Z2050⟩,⟨(R u121 Z2982 121),Z7703,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z517,Z4494,Z517,Z517⟩,⟨Z1326,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1326,Z1326⟩,⟨Z2223,(R Z6981 u64 64),Z2223,Z2223⟩,Z3261⟩,⟨⟨(R u79 Z735 79),(R Z5135 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1497,(R (R Z5843 u112 112) u120 120),Z1497,Z1497⟩,⟨Z2461,(R (R Z7223 u46 46) u110 110),Z2461,Z2461⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5433 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6365,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),(R Z7566 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4330,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1176,(R (R Z5593 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2102 57),(R Z6747 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3040 121),(R (R Z7763 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4554,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1365,(R Z5708 u103 103),Z1365,Z1365⟩,⟨Z2249,Z7042,Z2249,Z2249⟩,Z3352⟩,⟨⟨(R u79 Z751 79),(R (R Z5235 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u78 Z1545 78),(R (R Z5938 u46 46) u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7264 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R (R Z5461 u103 103) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,Z6457,Z1947,Z1947⟩,⟨(R u57 Z2914 57),(R (R Z7619 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5610 u32 32) u96 96) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R (R Z6825 u46 46) u110 110),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7819 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4642,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1391,(R (R Z5736 u103 103) u112 112),Z1391,Z1391⟩,⟨(R (R Z2293 u112 112) u124 124),Z7112,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3412⟩,⟨⟨Z811,(R Z5260 u103 103),Z811,Z811⟩,⟨(R u79 Z1598 79),Z6033,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2665 u113 113),(R Z7352 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5340 u32 32) u96 96),Z935,Z935⟩,⟨Z1782,Z6201,Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z7442,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4137 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1117,Z1117⟩,⟨Z2001,(R Z6597 u64 64),Z2001,Z2001⟩,⟨Z2946,Z7676,Z2946,Z2946⟩⟩,⟨⟨(R Z465 u14 14),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1288,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1288,Z1288⟩,⟨Z2198,Z6934,Z2198,Z2198⟩,Z3242⟩,⟨⟨(R u78 Z690 78),(R (R Z5117 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1455,(R (R Z5798 u112 112) u120 120),Z1455,Z1455⟩,⟨Z2407,(R Z7172 u64 64),Z2407,Z2407⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5361,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6297,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R Z7478 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,(R Z4240 u120 120),Z264,Z264⟩,⟨Z1143,(R Z5556 u124 124),Z1143,Z1143⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6685 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3002 57),(R Z7722 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4519 u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1337,(R (R Z5659 u103 103) u120 120),Z1337,Z1337⟩,⟨Z2233,(R Z7000 u64 64),Z2233,Z2233⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u79 Z739 79),(R Z5146 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1505,Z5868,Z1505,Z1505⟩,⟨(R (R Z2477 u46 46) u64 64),Z7232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5438 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R (R Z6385 u46 46) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R Z7577 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4370 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,(R (R Z5597 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2119 121),Z6761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3073 u64 64),(R Z7781 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4577 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1370,(R Z5715 u103 103),Z1370,Z1370⟩,⟨Z2256,Z7066,Z2256,Z2256⟩,Z3359⟩,⟨⟨(R u79 Z755 79),(R (R Z5239 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1564,Z5969,Z1564,Z1564⟩,⟨Z2613,Z7280,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z5477 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,Z6473,Z1962,Z1962⟩,⟨(R u57 Z2920 57),(R Z7632 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4430 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5615 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2171,Z6850,Z2171,Z2171⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7832 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4670 u112 112),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1398,(R (R Z5749 u103 103) u120 120),Z1398,Z1398⟩,⟨(R Z2316 u46 46),(R Z7127 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3418⟩,⟨⟨(R u65 Z845 65),(R Z5266 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6049,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,(R Z7387 u64 64),Z2683,Z2683⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R (R Z5344 u32 32) u96 96),Z948,Z948⟩,⟨Z1799,Z6225,Z1799,Z1799⟩,⟨(R u117 Z2740 117),Z7455,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4173 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R (R Z5519 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2033,Z6617,Z2033,Z2033⟩,⟨(R u57 Z2952 57),(R Z7681 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z476,(R (R Z4462 u32 32) u96 96),Z476,Z476⟩,⟨Z1305,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1305,Z1305⟩,⟨Z2213,Z6953,Z2213,Z2213⟩,Z3246⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5122 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1472,(R Z5812 u120 120),Z1472,Z1472⟩,⟨Z2415,Z7190,Z2415,Z2415⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5383 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6321,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z277,(R (R Z4263 u32 32) u96 96),Z277,Z277⟩,⟨Z1157,(R (R Z5568 u112 112) u120 120),Z1157,Z1157⟩,⟨Z2083,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R (R Z7728 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4526 u103 103) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1341,(R Z5669 u124 124),Z1341,Z1341⟩,⟨Z2238,(R Z7021 u64 64),Z2238,Z2238⟩,Z3319⟩,⟨⟨(R u79 Z743 79),(R (R Z5174 u112 112) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5874,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7244 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1023,(R (R Z5442 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6413,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),(R Z7587 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4378 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1189,Z1189⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3078 u64 64),(R Z7790 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4602,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1377,(R (R Z5722 u103 103) u124 124),Z1377,Z1377⟩,⟨Z2264,Z7076,Z2264,Z2264⟩,Z3376⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1590,Z5985,Z1590,Z1590⟩,⟨Z2639,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z5486,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),Z6501,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2927 57),(R Z7642 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4437 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5620 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2182,(R (R Z6870 u46 46) u110 110),Z2182,Z2182⟩,⟨Z3199,(R (R Z7837 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z634 78),(R Z4718 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1410,Z5759,Z1410,Z1410⟩,⟨Z2321,Z7152,Z2321,Z2321⟩,Z3427⟩,⟨⟨(R Z859 u113 113),(R Z5278 u112 112),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1706 u113 113),(R (R Z6085 u46 46) u110 110),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2696 114),Z7405,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R (R (R Z5349 u32 32) u96 96) u124 124),Z961,Z961⟩,⟨Z1815,Z6241,Z1815,Z1815⟩,⟨(R u117 Z2749 117),Z7468,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z4198,Z225,Z225⟩,⟨Z1128,(R Z5528 u120 120),Z1128,Z1128⟩,⟨Z2042,Z6653,Z2042,Z2042⟩,⟨(R u121 Z2978 121),(R Z7687 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z490,(R (R Z4466 u32 32) u96 96),Z490,Z490⟩,⟨Z1312,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1312,Z1312⟩,⟨Z2219,Z6971,Z2219,Z2219⟩,Z3257⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5126 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1479,(R (R Z5819 u112 112) u120 120),Z1479,Z1479⟩,⟨(R u79 Z2443 79),Z7197,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z5414 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6348 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z7533,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4297 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1163,(R (R Z5588 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2093 57),Z6725,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3036 121),(R Z7753 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4540 u103 103) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z5689 u112 112) u120 120),Z1349,Z1349⟩,⟨Z2243,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2243,Z2243⟩,Z3331⟩,⟨⟨(R u79 Z747 79),Z5192,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1533,Z5902,Z1533,Z1533⟩,⟨(R u114 Z2599 114),(R Z7256 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R Z5455 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1919 u103 103),(R (R Z6433 u46 46) u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2878,Z7603,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4421 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5606 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2140,Z6800,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7802 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z619,Z4614,Z619,Z619⟩,⟨Z1384,(R (R Z5729 u103 103) u124 124),Z1384,Z1384⟩,⟨(R (R Z2289 u112 112) u124 124),Z7101,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3384⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5251 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1594,Z6009,Z1594,Z1594⟩,⟨Z2658,(R Z7319 u64 64),Z2658,Z2658⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R Z5506 u124 124),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R (R Z6517 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2933 121),Z7654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R Z6883 u64 64),Z2186,Z2186⟩,⟨(R Z3208 u110 110),(R Z7842 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z5075 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1441 u96 96),(R Z5780 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2345 u110 110),(R (R Z7159 u46 46) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3443⟩,⟨⟨(R Z887 u50 50),(R Z5288 u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1743,Z6145,Z1743,Z1743⟩,⟨(R u53 Z2723 53),Z7417,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z908 114),(R (R Z5314 u32 32) u96 96),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1755 114),Z6177,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u53 Z2729 53),Z7432,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3915,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1110,(R (R Z5511 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1995,Z6573,Z1995,Z1995⟩,⟨(R u121 Z2941 121),(R Z7672 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6915,Z2193,Z2193⟩,⟨(R Z3234 u64 64),(R (R Z7849 u46 46) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z5111 u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5792 u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2403,(R (R Z7168 u46 46) u110 110),Z2403,Z2403⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5358,Z969,Z969⟩,⟨(R u4 Z1825 4),(R (R Z6277 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z7474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4220,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1134,(R Z5544 u112 112),Z1134,Z1134⟩,⟨Z2053,(R (R Z6673 u46 46) u110 110),Z2053,Z2053⟩,⟨Z2999,(R Z7704 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z518 u15 15),Z4506,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1331,(R (R Z5652 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2224,Z6986,Z2224,Z2224⟩,Z3263⟩,⟨⟨(R u79 Z736 79),(R Z5138 u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1498,(R (R Z5848 u112 112) u120 120),Z1498,Z1498⟩,⟨Z2463,Z7225,Z2463,Z2463⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6373,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z7567,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4354 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1177,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z6752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3041 121),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4570,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,(R Z5712 u103 103),Z1367,Z1367⟩,⟨Z2252,Z7047,Z2252,Z2252⟩,Z3353⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u78 Z1546 78),Z5953,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7276,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5466 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),Z6465,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2916 57),Z7621,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1231 u120 120),(R (R Z5612 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2162 u46 46),(R Z6828 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3158,(R Z7822 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4646,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1392,(R (R Z5737 u103 103) u112 112),Z1392,Z1392⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7114 u46 46) u110 110),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R (R Z5261 u103 103) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),Z6037,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2666,Z7368,Z2666,Z2666⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z5341 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨Z1787,Z6205,Z1787,Z1787⟩,⟨(R u53 Z2736 53),(R Z7443 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4138 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,(R (R Z5516 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2003,Z6601,Z2003,Z2003⟩,⟨(R u57 Z2947 57),(R Z7677 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1291,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1291,Z1291⟩,⟨Z2207,Z6940,Z2207,Z2207⟩,Z3243⟩,⟨⟨(R u78 Z692 78),(R (R Z5118 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1469,(R Z5800 u112 112),Z1469,Z1469⟩,⟨Z2409,Z7176,Z2409,Z2409⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u4 Z978 4),(R Z5364 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6301,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z7481,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4258,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1146,(R Z5562 u120 120),Z1146,Z1146⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z6689 u46 46) u110 110),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3003 57),(R (R Z7723 u46 46) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z543,(R Z4520 u103 103),Z543,Z543⟩,⟨Z1338,(R (R Z5660 u103 103) u124 124),Z1338,Z1338⟩,⟨Z2235,Z7003,Z2235,Z2235⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R u79 Z740 79),Z5155,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1507,(R (R Z5870 u120 120) u124 124),Z1507,Z1507⟩,⟨(R (R Z2478 u46 46) u64 64),Z7233,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6393,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z7582,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4371 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1181,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1181,Z1181⟩,⟨(R u121 Z2121 121),Z6762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3074 u64 64),(R (R Z7783 u46 46) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4578 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,(R Z5717 u103 103),Z1372,Z1372⟩,⟨Z2258,(R Z7067 u64 64),Z2258,Z2258⟩,Z3372⟩,⟨⟨(R u79 Z756 79),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1566,Z5973,Z1566,Z1566⟩,⟨Z2623,Z7281,Z2623,Z2623⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z5478 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R (R Z6477 u46 46) u110 110),Z1963,Z1963⟩,⟨(R u57 Z2921 57),Z7637,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4432 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5616 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2176,Z6854,Z2176,Z2176⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7833 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4672 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1403,(R Z5752 u103 103),Z1403,Z1403⟩,⟨(R Z2318 u46 46),(R Z7136 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3422⟩,⟨⟨(R u65 Z849 65),Z5268,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z6057,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2684,Z2684⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R (R Z5345 u32 32) u96 96) u112 112),Z954,Z954⟩,⟨Z1805,(R Z6232 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z7460 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4174 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R (R Z5520 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2035,Z6621,Z2035,Z2035⟩,⟨(R u57 Z2953 57),(R (R Z7682 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4463 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1308,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1308,Z1308⟩,⟨Z2215,Z6964,Z2215,Z2215⟩,Z3247⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5123 u32 32) u96 96) u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1473,(R Z5813 u120 120),Z1473,Z1473⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5390 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6329,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7488 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4264 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1158,(R Z5583 u120 120),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z6708 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4534 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1344,(R Z5676 u120 120),Z1344,Z1344⟩,⟨Z2240,(R (R Z7023 u46 46) u110 110),Z2240,Z2240⟩,Z3323⟩,⟨⟨(R u79 Z744 79),(R Z5176 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5878,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7246,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z5443 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z6421,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),Z7599,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4382,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1195,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1195,Z1195⟩,⟨(R u121 Z2128 121),(R (R Z6789 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4606 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1378,(R Z5723 u103 103),Z1378,Z1378⟩,⟨Z2266,Z7080,Z2266,Z2266⟩,Z3378⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5245 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u79 Z1591 79),Z5993,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2645,(R Z7291 u64 64),Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z5490 u112 112) u120 120),Z1076,Z1076⟩,⟨Z1973,Z6505,Z1973,Z1973⟩,⟨(R u57 Z2928 57),Z7643,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4438 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u110 110),(R Z6873 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3205 u110 110),(R (R Z7838 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4720 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R Z5761 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2334,(R (R Z7154 u46 46) u110 110),Z2334,Z2334⟩,Z3428⟩,⟨⟨Z864,(R Z5281 u120 120),Z864,Z864⟩,⟨Z1712,Z6093,Z1712,Z1712⟩,⟨(R (R Z2717 u120 120) u124 124),Z7409,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R (R Z5350 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1816 u103 103),Z6245,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),Z7469,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,(R (R Z4202 u32 32) u96 96),Z228,Z228⟩,⟨Z1129,(R (R Z5535 u103 103) u112 112),Z1129,Z1129⟩,⟨Z2044,(R (R Z6657 u46 46) u110 110),Z2044,Z2044⟩,⟨(R u121 Z2979 121),(R Z7696 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z493,(R (R Z4467 u32 32) u96 96),Z493,Z493⟩,⟨Z1315,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨Z2220,Z6973,Z2220,Z2220⟩,Z3258⟩,⟨⟨(R u79 Z732 79),Z5130,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1487,(R Z5822 u112 112),Z1487,Z1487⟩,⟨(R u79 Z2446 79),Z7200,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5418 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6349,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),Z7537,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4298 u120 120),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1164,(R (R Z5589 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z6730 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),(R (R Z7755 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4550 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,(R Z5691 u112 112),Z1358,Z1358⟩,⟨Z2245,(R Z7035 u64 64),Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u79 Z748 79),(R (R Z5195 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u78 Z1534 78),Z5906,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u114 Z2602 114),Z7259,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5456 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z6441,Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R Z7604 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4422 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1209,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1209,Z1209⟩,⟨Z2151,(R Z6805 u64 64),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4618,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1388,(R Z5731 u103 103),Z1388,Z1388⟩,⟨(R Z2290 u112 112),(R (R Z7103 u46 46) u110 110),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3385⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5254 u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u79 Z1595 79),(R (R Z6013 u46 46) u110 110),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2660 u113 113),Z7330,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,(R Z5507 u124 124),Z1090,Z1090⟩,⟨Z1982,Z6525,Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R Z7659 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),Z6895,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7843 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z641 79),(R Z5084 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5781,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),Z7160,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3445⟩,⟨⟨(R Z888 u50 50),Z5290,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 Z1744 114),(R (R Z6153 u46 46) u110 110),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2724 53),Z7421,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26729 ok26729)
