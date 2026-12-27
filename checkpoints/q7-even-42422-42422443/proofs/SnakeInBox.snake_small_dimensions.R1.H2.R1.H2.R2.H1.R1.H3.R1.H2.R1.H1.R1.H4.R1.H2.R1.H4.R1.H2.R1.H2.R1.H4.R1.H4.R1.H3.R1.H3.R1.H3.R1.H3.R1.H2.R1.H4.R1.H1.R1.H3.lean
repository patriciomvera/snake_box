import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s32117 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326229) (lf 7674566188674247294990) (lf 286725)) (node (lf 3288670247) (lf 1135024762163740677) (lf 7969849227131725791292) (lf 3288670247)) (node (lf 7047159881) (lf 8486511182484352008250) (lf 7047159881) (lf 7047159881)) (node (lf 134705543946405) (lf 1022413882503069718) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403029131) (lf 3293521) (lf 7969786154746709934100) (lf 10403029131)) (node (lf 12819193999) (lf 7527091331768779194412) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 963883575995449422) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 846767996055027750) (lf 1941707) (lf 1941707))) (node (node (lf 83572884127876) (lf 819749699107340332) (lf 8191183113528157863958) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 102260621656116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 1022435876628267088) (lf 974899) (lf 974899))) (node (node (lf 499733) (lf 1026922978548154426) (lf 8560289133987883630618) (lf 499733)) (node (lf 140200551866551) (lf 9298077847537477845046) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523620447) (lf 1022395190134030348) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 6936804511016068513804) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3326247) (lf 8560136005003482988558) (lf 1597603)) (node (lf 12416589993) (lf 138547525812314) (lf 8191327255104513048646) (lf 12416589993)) (node (lf 13758980235) (lf 8855365009061525962828) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 1022408385213284378) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3490139) (lf 7231979442191768993812) (lf 918813498284261508)) (node (lf 1450129) (lf 918828887621337132) (lf 1450129) (lf 1450129)) (node (lf 132505178595473) (lf 8486529207877977800782) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389501029) (lf 1130525564072607792) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 8191327228716233981974) (lf 3825410071)) (node (lf 136901614297257) (lf 1008919572671742004) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048106303450790821912) (lf 1080987063388209242) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 6375563279) (lf 1008918475777507404) (lf 7969822190140798730272) (lf 6375563279)) (node (lf 104465954111648) (lf 1135007169977729078) (lf 104465954111648) (lf 104465954111648)) (node (lf 123160269340878) (lf 1022431474018287628) (lf 123160269340878) (lf 123160269340878)) (node (lf 2089211) (lf 8191237151226128269324) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1368199) (lf 3522871) (lf 5903651739295679725588) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1135032459349426276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936861435992506508) (lf 8855401037858544992332) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108608659625) (lf 1022408385615937568) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957261) (lf 3309929) (lf 6789095455934860443670) (lf 5435957261)) (node (lf 12550824083) (lf 963864884297777196) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 123151745499220) (lf 14430134467) (lf 14430134467)) (node (lf 9298240007367613317292) (lf 882808887701962812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563942553) (lf 139646903238708) (lf 8191093043734633545754) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 125351037190196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107586587) (lf 1144050653250650202) (lf 6107586587) (lf 6107586587)) (node (lf 2023543) (lf 8191029985643268849676) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 1026933973664432206) (lf 6936804524210208047140) (lf 11208532131)) (node (lf 97926681115943859833552900) (lf 9372080996614564446262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794657) (lf 846754801915494414) (lf 794657) (lf 794657)) (node (lf 1148555360443547838) (lf 7969660050658608447502) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1187973) (lf 3195205) (lf 7231844334202947633172) (lf 1187973)) (node (lf 130304812884109) (lf 1144046255808168048) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 9371972922318135263308) (lf 122609573945543) (lf 122609573945543)) (node (lf 9150634525732254580904) (lf 1022413883442593828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812111379) (lf 3473785) (lf 7969714098252183502870) (lf 1812111379)) (node (lf 34638307680295) (lf 9298239971626505338924) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1135032458745249876) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089199) (lf 972881979761164350) (lf 2089199) (lf 2089199))) (node (node (lf 4093911067) (lf 1080963975053443126) (lf 7674692296060883664922) (lf 4093911067)) (node (lf 16980091067) (lf 1144040757645852724) (lf 16980091067) (lf 16980091067)) (node (lf 794701) (lf 9372026978707803340900) (lf 794701) (lf 794701)) (node (lf 17114783959) (lf 7305631306099873546252) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 126452897726548) (lf 7231970450385677025328) (lf 1368103)) (node (lf 127008023109831) (lf 1035930175722389562) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 846758100450377748) (lf 811075) (lf 811075)) (node (lf 1729450434685173856) (lf 6789095451536813932558) (lf 1729450434685173856) (lf 1729450434685173856))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 6789140487533087719438) (lf 1138821)) (node (lf 3825541157) (lf 1144031962157006934) (lf 7969885255928744820796) (lf 3825541157)) (node (lf 15638012103) (lf 8855464078357723643962) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 1022420479572934678) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3424599) (lf 7010591491709087449108) (lf 11476787339)) (node (lf 1071961176731369638) (lf 8855256905078282829868) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553901350691461298487368) (lf 8855401038958056620110) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091))) (node (node (lf 5838921751) (lf 918828890909671468) (lf 7674692293861860409366) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1135009369000722484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 8486529212276024311894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 1130525566756962392) (lf 2023669) (lf 2023669))) (node (node (lf 4228128795) (lf 1080966174210916410) (lf 6936714450018637217824) (lf 4228128795)) (node (lf 12819341489) (lf 1008906378532257846) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451407) (lf 1130488178260787212) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933528) (lf 8191183108030599725068) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 303109) (lf 3522861) (lf 8191246159524894654478) (lf 303109)) (node (lf 3959791659) (lf 1026943869403299936) (lf 3959791659) (lf 3959791659)) (node (lf 5436448837) (lf 112156226519116) (lf 5436448837) (lf 5436448837)) (node (lf 66527500755045) (lf 1022420479841370138) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3375461) (lf 8560145015501272629268) (lf 1171471)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 9298239990318203011150) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389500973) (lf 1130506872911527992) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 102263641554996) (lf 6789122479731647971354) (lf 5972893717)) (node (lf 1116994424628641944) (lf 6040485940) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709622509721) (lf 1080989262411497562) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 7010429357724455305228) (lf 2007157) (lf 2007157))) (node (node (lf 6375858199) (lf 1080976069815566412) (lf 8560136014899087638560) (lf 6375858199)) (node (lf 13356277955) (lf 9298167919530025418806) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 1044959917515800588) (lf 139652943757518) (lf 139652943757518)) (node (lf 1024061) (lf 8560226075896518934540) (lf 1024061) (lf 1024061)))) (node (node (node (lf 204817) (lf 3277113) (lf 6936669407425293664276) (lf 204817)) (node (lf 90673421238059478307602444) (lf 1080990363332509798) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027648652) (lf 1080976068271882316) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835915977) (lf 1022420480244023328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956877) (lf 3457387) (lf 7305604289999667413014) (lf 9731956877)) (node (lf 33538930286613) (lf 1080958476085837868) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 136347495645268) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211023) (lf 1022425979681292348) (lf 7584211023) (lf 7584211023))) (node (node (lf 483355) (lf 837769595309211702) (lf 7674638252865355120666) (lf 483355)) (node (lf 1548349) (lf 139646433181748) (lf 1548349) (lf 1548349)) (node (lf 8389402715) (lf 9298185957018279116896) (lf 8389402715) (lf 8389402715)) (node (lf 8121147447) (lf 6789095450437302304780) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 1144027564110495822) (lf 7231970443788607258660) (lf 12013854883)) (node (lf 1026930679425286276) (lf 918836584605384762) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510223393) (lf 1022425976594284558) (lf 6510223393) (lf 6510223393)) (node (lf 8523849841) (lf 6493929531958414721038) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253521) (lf 3342661) (lf 8191075026037589147668) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1144050653854679160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 9150666036628746534988) (lf 122609573945487) (lf 122609573945487)) (node (lf 893027) (lf 1130506871569350692) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3359103) (lf 6936714444521079078934) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9372080991117006307372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1135033558256894036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584161841) (lf 1130525565012131902) (lf 7584161841) (lf 7584161841))) (node (node (lf 221205) (lf 1135007170716205110) (lf 7674701303260138422298) (lf 221205)) (node (lf 1564735) (lf 1144050653250650164) (lf 1564735) (lf 1564735)) (node (lf 1024085) (lf 9150666050922397696102) (lf 1024085) (lf 1024085)) (node (lf 16577650871) (lf 8560009903114404757516) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811120682653817520134) (lf 136348502523988) (lf 7010609525898806263864) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1144016568389894202) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 1022421578950361108) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 7305604285601620901902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 6936768483318561112078) (lf 1204359)) (node (lf 7046897705) (lf 125353386082394) (lf 8560262131081817030716) (lf 7046897705)) (node (lf 14564335817) (lf 9150666026733141884986) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 1022431474689376278) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 8560117993903508357140) (lf 7453250302387237781643)) (node (lf 1071961176328683662) (lf 837764094328520748) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461298454544) (lf 1008919572671840334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056395) (lf 1044959919260631078) (lf 2056395) (lf 2056395))) (node (node (lf 819738705199775878) (lf 94563637493767) (lf 7305766419586253045782) (lf 819738705199775878)) (node (lf 66524279119897) (lf 112156226453556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 5682236762817187397644) (lf 2007219) (lf 2007219))) (node (node (lf 6375612439) (lf 1135009369739460666) (lf 6494001599448057430048) (lf 6375612439)) (node (lf 12819243169) (lf 1135007169977679926) (lf 12819243169) (lf 12819243169)) (node (lf 6376054863) (lf 1022408384273760268) (lf 6376054863) (lf 6376054863)) (node (lf 1121531562716496056) (lf 7674692288364302270476) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1351813) (lf 3309873) (lf 5903633724897170210836) (lf 1351813)) (node (lf 1532075) (lf 1144037459580928096) (lf 1532075) (lf 1532075)) (node (lf 114912724082885) (lf 1080976068271833164) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 1022424877887946778) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927820697673220230) (lf 3359079) (lf 8191291198819703324692) (lf 927820697673220230)) (node (lf 16174686353) (lf 963864884029325356) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 9372081009808703979598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177933) (lf 1022425979412856888) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 123154228576308) (lf 7305631313796454940698) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 136347495596084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 1080990361923141722) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 8191020978444014092300) (lf 8389566565) (lf 8389566565))) (node (node (lf 1318945) (lf 1144026464464650316) (lf 8560145022098342395936) (lf 1318945)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 6510338137) (lf 1022401787338113038) (lf 6510338137) (lf 6510338137)) (node (lf 139105000063164) (lf 5682263785514463297550) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 598041) (lf 3391803) (lf 7969687075554907602964) (lf 598041)) (node (lf 103915460059277) (lf 1135033558995271782) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 8412724216084984234060) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789388457) (lf 1022424878290599968) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715085) (lf 3391859) (lf 6125039690877872898070) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 8855446056262632734764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385237) (lf 1035951066443415636) (lf 5973385237) (lf 5973385237)) (node (lf 16175194343) (lf 972880880249536572) (lf 16175194343) (lf 16175194343))) (node (node (lf 102264984453258) (lf 963870384741597238) (lf 6936804518712649908250) (lf 102264984453258)) (node (lf 4094124077) (lf 1144037459110920244) (lf 4094124077) (lf 4094124077)) (node (lf 745557) (lf 9298240000213807661152) (lf 745557) (lf 745557)) (node (lf 7986798679) (lf 7969687071156861091852) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274378863047984037892) (lf 9060434004) (lf 8560136017098110894116) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 9150503897146556252218) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 1130525561790906382) (lf 123709622460577) (lf 123709622460577)) (node (lf 8523751521) (lf 7231799294908138962958) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646745) (lf 3342663) (lf 7674584206371291693076) (lf 1646745)) (node (lf 11879669903) (lf 918828887084269612) (lf 11879669903) (lf 11879669903)) (node (lf 122609439662223) (lf 9372062994310682837068) (lf 122609439662223) (lf 122609439662223)) (node (lf 909355) (lf 1022425978070679588) (lf 909355) (lf 909355))) (node (node (lf 14161207443) (lf 3473791) (lf 6936768487716607623190) (lf 14161207443)) (node (lf 105015777091735) (lf 100061598367796) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1135043453861691476) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 1022435875822960708) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214764557) (lf 927843786745823290) (lf 7969876230037792391194) (lf 2214764557)) (node (lf 8523341879) (lf 8264979114614571089974) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034767) (lf 9372063008604333998182) (lf 53332690034767) (lf 53332690034767)) (node (lf 8121032793) (lf 7674584201973245181964) (lf 8121032793) (lf 8121032793))) (node (node (lf 15503532199) (lf 139647037456468) (lf 8560136028093227171896) (lf 15503532199)) (node (lf 5436416071) (lf 1008908577555562554) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 1022435872601735188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 6051252710184853962766) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 8191183109130111352846) (lf 1335435)) (node (lf 15637749927) (lf 136348368306266) (lf 8191291221909447508030) (lf 15637749927)) (node (lf 5302231115) (lf 9372062984415078187066) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288167) (lf 1044959918186889238) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5167521805) (lf 3342681) (lf 7674692292762348781588) (lf 5167521805)) (node (lf 1450157) (lf 8855274919476792344620) (lf 1450157) (lf 1450157)) (node (lf 123709085573321) (lf 1135020364117262414) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941613) (lf 1022425978875985968) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 1080958477495304236) (lf 7969885235038023893014) (lf 963870385950048390)) (node (lf 11511308765289616048152) (lf 1117004865827602484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 9298276023513268551766) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 7969633027961332547596) (lf 2023603) (lf 2023603))) (node (node (lf 1812127759) (lf 112159246417996) (lf 8191147090228696973344) (lf 1812127759)) (node (lf 12416589985) (lf 1008906378532306998) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 1022420478901846028) (lf 140202833862871) (lf 140202833862871)) (node (lf 1040507) (lf 7674701295563557027852) (lf 1040507) (lf 1040507)))) (node (node (node (lf 319495) (lf 3522869) (lf 6936651393026784149524) (lf 319495)) (node (lf 1417261) (lf 1080989263820882020) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 963882476483821644) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 1130525562596212762) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3506535) (lf 8560289130689348747284) (lf 3288473615)) (node (lf 3959873587) (lf 1080958476085788716) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1035945568885194836) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1044959920468590648) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780629) (lf 136348368306228) (lf 8560009910810986151962) (lf 10805780629)) (node (lf 105016045559963) (lf 1008923970718318644) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117012018962432152) (lf 1117024657037197402) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852433461) (lf 6051207673089068548108) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813465) (lf 113258623877198) (lf 8560226086891635212320) (lf 15100813465)) (node (lf 55531042086981) (lf 9298239977124063477814) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 1022407284896333838) (lf 6510288977) (lf 6510288977)) (node (lf 140204310257855) (lf 6936642382528994508814) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1187975) (lf 3522875) (lf 6493974571253223391252) (lf 1187975)) (node (lf 103915728511117) (lf 1135039056553410672) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 8486529206778466173004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803241) (lf 1022439171941974048) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027071633) (lf 3539315) (lf 7010483406417541988374) (lf 14027071633)) (node (lf 34638441930791) (lf 9371972904725949218860) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1144037459110920276) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 1044938474623098940) (lf 17114718439) (lf 17114718439))) (node (node (lf 102264984453258) (lf 1008906378532012039) (lf 8191183115727181119514) (lf 102264984453258)) (node (lf 68723570810925) (lf 1135032458745249844) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510256205) (lf 9150621013826612281444) (lf 6510256205) (lf 6510256205)) (node (lf 16712130791) (lf 6493974566855176880140) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412490009117514285188) (lf 123154362794068) (lf 6936804525309719674918) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 963872580610719802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976446263456) (lf 1022405086275698708) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8121098337) (lf 8191029986742780477454) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 7010510426915794632724) (lf 1006739467)) (node (lf 12819243151) (lf 1080958476085526572) (lf 12819243151) (lf 12819243151)) (node (lf 8781587041621250719886) (lf 1026933971449708622) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 109412288176133264657432618) (lf 1130525563267301412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 3309953) (lf 8560081966206000955414) (lf 1220629)) (node (lf 100617327796375) (lf 1144014369366392884) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1080981565830021206) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 1022435875957178438) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270349) (lf 102263507599418) (lf 8191291202118238208026) (lf 270349)) (node (lf 1564855) (lf 8265060179407863906358) (lf 1564855) (lf 1564855)) (node (lf 69825498701911) (lf 9372081028500401651824) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643491687329514818043960) (lf 7674638245168773726220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15503646887) (lf 1026938371845161046) (lf 7969930289725995352120) (lf 15503646887)) (node (lf 5973286981) (lf 1116994970223067194) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 1022405086409916438) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195149) (lf 6936696425724523053070) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 7969714093854136991758) (lf 286739)) (node (lf 3825541159) (lf 1135024762768031830) (lf 8191210156016643063868) (lf 3825541159)) (node (lf 13490512069) (lf 8855446063959214129210) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 828744801452490774) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3342673) (lf 8191147083631627206676) (lf 11476770955)) (node (lf 12819161231) (lf 819749695819005996) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 8265105228598277226574) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675))) (node (node (lf 10000416900) (lf 819749699241558060) (lf 7010609507207108591638) (lf 10000416900)) (node (lf 9076653869361651925142) (lf 1008908577555300404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 8855446079352376918102) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 1022439175163199568) (lf 811059) (lf 811059))) (node (node (lf 499725) (lf 1026922978682372154) (lf 6125057710773940551712) (lf 499725)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 1022398488668962828) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905641238713) (lf 7010591487311040937996) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7674701296663068655630) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 139646903238746) (lf 8191327260602071187536) (lf 15637815465)) (node (lf 13893198019) (lf 9150512914241415659596) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 1022413882771505178) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 7674701299961603538964) (lf 7527046280383705464964)) (node (lf 1974449) (lf 918828888023990316) (lf 1974449) (lf 1974449)) (node (lf 123709085556937) (lf 8855464089352839921742) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 1044959919931719728) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 1144008872412823596) (lf 6051252716781923729434) (lf 5972893719)) (node (lf 136901614297241) (lf 1026933971449659444) (lf 136901614297241) (lf 136901614297241)) (node (lf 103972048137830297584074776) (lf 1117015860944044122) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 6375858203) (lf 1026932874152804428) (lf 8191183119025716002848) (lf 6375858203)) (node (lf 103366442483872) (lf 1144014369366687798) (lf 103366442483872) (lf 103366442483872)) (node (lf 139653010940118) (lf 1022435872064864268) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056379) (lf 7969885229540465754124) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3178809) (lf 6051225691885624573972) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1135032459483644004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 9371909871923351961676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803303) (lf 1022413883174158368) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 3342697) (lf 6936669408524805292054) (lf 3288604689)) (node (lf 837769598262853778) (lf 8855401020266358947884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430134419) (lf 125351037190228) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1022424880169648188) (lf 1957999) (lf 1957999))) (node (node (lf 14564139161) (lf 139646432870407) (lf 8191102050933888303130) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 131948912263220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 1144052852273938522) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 5903651734897633214476) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 1080977169192976462) (lf 7010591500505180471332) (lf 11476967587)) (node (lf 125907840344261) (lf 7600977394952135344186) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510288977) (lf 1022420479036063758) (lf 6510288977) (lf 6510288977)) (node (lf 1148555359906676926) (lf 8191020979543525720078) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1253509) (lf 3227973) (lf 7305631310497920057364) (lf 1253509)) (node (lf 6936768500368374268044) (lf 1135043454465704056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 8855473095452583051340) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052579047833768) (lf 1022418281489170468) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812127763) (lf 3187075) (lf 8191075027137100775446) (lf 1812127763)) (node (lf 30239992635415) (lf 9372026947921477763116) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1144039658134208596) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958095) (lf 1022435875420307518) (lf 1958095) (lf 1958095))) (node (node (lf 270363) (lf 1116992772072472630) (lf 7969840201240773361690) (lf 270363)) (node (lf 139100906021037) (lf 1135039055815114804) (lf 139100906021037) (lf 139100906021037)) (node (lf 1024097) (lf 9298276031209849946212) (lf 1024097) (lf 1024097)) (node (lf 17114783927) (lf 7674566187574735667212) (lf 17114783927) (lf 17114783927))) (node (node (lf 56628540153895) (lf 131950321729620) (lf 7969849220534656024624) (lf 56628540153895)) (node (lf 7896134315035445444742) (lf 1080966172667183162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811043) (lf 1022420479438716948) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 6936669404126758780942) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 6936714440123032567822) (lf 1204357)) (node (lf 7046766629) (lf 123154228576346) (lf 8191246184813662093372) (lf 7046766629)) (node (lf 14027399365) (lf 9298185936127558189114) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 1130506870629826582) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3473751) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 1071953479747289230) (lf 9297978762848117375020) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 9150548944137946316878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958059) (lf 1022431475763118118) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 927836090298646572) (lf 7969840199041750106134) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1144016568389681204) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 8855464093750886432854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1044959922616074328) (lf 2056437) (lf 2056437))) (node (node (lf 6375612443) (lf 1116994971095728186) (lf 7010501426313609642016) (lf 6375612443)) (node (lf 12819341473) (lf 1026920777310175286) (lf 12819341473) (lf 12819341473)) (node (lf 6376087631) (lf 1022405085738827788) (lf 6376087631) (lf 6376087631)) (node (lf 1121531563521933496) (lf 8560117989505461846028) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 565253) (lf 3178801) (lf 8191291195521168441358) (lf 565253)) (node (lf 1417387) (lf 1035951068658057312) (lf 1417387) (lf 1417387)) (node (lf 44535388872717) (lf 1008918473160163404) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 1130506870898262042) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301723147) (lf 3424613) (lf 8560172037099036901396) (lf 5301723147)) (node (lf 16174686381) (lf 927836086876094508) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 9372026966613175435342) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315497005) (lf 855785090914435128) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 112159112134708) (lf 6936696432321592819738) (lf 3825475609)) (node (lf 1531963) (lf 123151745450036) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1117018059967332442) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 7305577262904345001996) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375858191) (lf 1117004866834595916) (lf 7674701306558673305632) (lf 6375858191)) (node (lf 13624713411) (lf 9371954895824997842998) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1022398488803180558) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 8560262104693537964044) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 335889) (lf 3309881) (lf 7010456383720266088468) (lf 335889)) (node (lf 97318390292645) (lf 1080990363466727526) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1117004865827717196) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 1130506871300915232) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715087) (lf 3285391) (lf 7674539171474529533974) (lf 10805715087)) (node (lf 31339638464533) (lf 1116987273641672748) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 138546787336276) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 936852083230507068) (lf 8523735143) (lf 8523735143))) (node (node (lf 745499) (lf 927841587722567734) (lf 7969786158045244817434) (lf 745499)) (node (lf 33539064504365) (lf 1026943867054456884) (lf 33539064504365) (lf 33539064504365)) (node (lf 794715) (lf 9371972933313251541088) (lf 794715) (lf 794715)) (node (lf 8523800679) (lf 6936669403027247153164) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 117656670355540) (lf 7674692301558441803812) (lf 1351717)) (node (lf 1026932878448541828) (lf 8265060181606887161914) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179345) (lf 1022431474152505358) (lf 123710025179345) (lf 123710025179345)) (node (lf 8523849825) (lf 6789077437138304417806) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1384593) (lf 3162439) (lf 8560009907512451268628) (lf 1384593)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 9298239989218691383372) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007725) (lf 1022421580024102948) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 3383707) (lf 8191093041535610290198) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 837769590141796404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 1117024657037197396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 1044959920871243838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4093861901) (lf 1144014369836744758) (lf 7969849208440028119066) (lf 4093861901)) (node (lf 4228341815) (lf 1144052852273938484) (lf 4228341815) (lf 4228341815)) (node (lf 1024077) (lf 9298240003512342544486) (lf 1024077) (lf 1024077)) (node (lf 9372063017957162926262) (lf 6936714439023520940044) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10847144912192706764806) (lf 138547391594580) (lf 7674692312553558081592) (lf 10847144912192706764806)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 7674539167076483022862) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 7010555459613533536270) (lf 1335431)) (node (lf 11342766245) (lf 126450683035653) (lf 8560289152679581302844) (lf 11342766245)) (node (lf 15638077641) (lf 9298239979323086733370) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 1022435872735952918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3227993) (lf 7010609506107596963860) (lf 1155085)) (node (lf 1450033) (lf 837764094731173932) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1026933971449757774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056363) (lf 846773493613166640) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 94566926204972) (lf 7674701301061115166742) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1008918473160097844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 9298194958719975735382) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 5903597691702104670220) (lf 2056439) (lf 2056439))) (node (node (lf 4228128783) (lf 1144016568860000314) (lf 6789149504627947126816) (lf 4228128783)) (node (lf 12685090993) (lf 1144014369366638646) (lf 12685090993) (lf 12685090993)) (node (lf 8523604055) (lf 1022413881831981068) (lf 8523604055) (lf 8523604055)) (node (lf 1121530463204868280) (lf 7969840193544191967244) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1613957) (lf 3375413) (lf 6051207677487115059220) (lf 1613957)) (node (lf 1400971) (lf 1144037459715145824) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 1117004865827668044) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 1022425977399590938) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3408231) (lf 8560226080294565445652) (lf 1187857)) (node (lf 1466419) (lf 94564040474668) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 117653784674388) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177901) (lf 1022431476971077688) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805780631) (lf 125353251864628) (lf 7674566195271317061658) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 138546787287092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 1117019159478976602) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566549) (lf 8559955859918876213260) (lf 8389566549) (lf 8389566549))) (node (node (lf 270353) (lf 1144026464598868044) (lf 7969876233336327274528) (lf 270353)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130488178395004942) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089087) (lf 5903624714399380570126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598057) (lf 3440955) (lf 8191048004439824875540) (lf 598057)) (node (lf 103915728511141) (lf 1144040758115811430) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104534087) (lf 8855446073854818779212) (lf 52232104534087) (lf 52232104534087)) (node (lf 136904835899593) (lf 1022425977802244128) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 3424627) (lf 6493974572352735019030) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 9298167914032467279916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1080987063388209236) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 1022435875286089788) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403070090) (lf 963870384875814966) (lf 7010591495007622332442) (lf 10403070090)) (node (lf 68723570860077) (lf 1035953265466703924) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389353549) (lf 9372026976508780085344) (lf 8389353549) (lf 8389353549)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 123151745449989) (lf 7969849213937586257956) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9371864826031473524794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958062288) (lf 1044959917650018318) (lf 123709958062288) (lf 123709958062288)) (node (lf 8389599345) (lf 7305586271203111387150) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1646761) (lf 3408207) (lf 7969732111551181389844) (lf 1646761)) (node (lf 12819243175) (lf 94563637559340) (lf 12819243175) (lf 12819243175)) (node (lf 131406606491791) (lf 9372081008709192351820) (lf 131406606491791) (lf 131406606491791)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 3506559) (lf 7010555464011580047382) (lf 12013756563)) (node (lf 101717107859607) (lf 1008906378532012084) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1144050653250650196) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 1022439174357893188) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4093911061) (lf 102263507550266) (lf 8560172040397571784730) (lf 4093911061)) (node (lf 12819325111) (lf 9297996782744185028662) (lf 12819325111) (lf 12819325111)) (node (lf 69825498701915) (lf 9372081023002843512934) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121032761) (lf 8191093036038052151308) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282290339) (lf 117656670388310) (lf 7674701319752812838968) (lf 12282290339)) (node (lf 5973286983) (lf 1026922976333479994) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 1044959918052671508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 6125039686479826386958) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 7010609502809062080526) (lf 1597579)) (node (lf 11879653541) (lf 136348502523994) (lf 8191327250706466537534) (lf 11879653541)) (node (lf 6107553867) (lf 9372080998813587701818) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 1022405086678351898) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5167751181) (lf 3391835) (lf 7969840197942238478356) (lf 5167751181)) (node (lf 11879686289) (lf 9150422824656682041388) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 1144027563506221134) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194661) (lf 1022431476434206768) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253401) (lf 1116987274648551468) (lf 8191246163922941165590) (lf 1253401)) (node (lf 12416639145) (lf 1144026463994478644) (lf 12416639145) (lf 12416639145)) (node (lf 103972048137830297584173128) (lf 9372081014206750490710) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056419) (lf 8190993956846249820172) (lf 2056419) (lf 2056419))) (node (node (lf 4228079639) (lf 963882479503720524) (lf 8560081971703559094304) (lf 4228079639)) (node (lf 104466222612656) (lf 1026920777310224438) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862863) (lf 1022421578413490188) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007707) (lf 7969849200743446724620) (lf 1007707) (lf 1007707)))) (node (node (node (lf 581639) (lf 3408183) (lf 7010438369321756573716) (lf 581639)) (node (lf 26941055082509) (lf 1080989263955099748) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 1044959918455324698) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957263) (lf 3539303) (lf 5903651740395191353366) (lf 5435957263)) (node (lf 12550856883) (lf 1116987273641623596) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 1080981565829988436) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 855787289937690684) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 138547391594548) (lf 6789140494130157486106) (lf 12416393365)) (node (lf 103916399648923) (lf 1026938369496236084) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150593986187843141784) (lf 1135039055815114842) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980582645) (lf 6936651388628737638412) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100813457) (lf 113258758094926) (lf 8191327234213792120864) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 9372026953419035902006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794713) (lf 1022408384407977998) (lf 794713) (lf 794713)) (node (lf 140203773386943) (lf 7010429358823966933006) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1253511) (lf 3350935) (lf 6789122476433113088020) (lf 1253511)) (node (lf 130304007577741) (lf 1144046255204073477) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 8855464088253328293964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 1130525562998865952) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027202705) (lf 3252619) (lf 7231844335302459260950) (lf 14027202705)) (node (lf 34638441930775) (lf 8855473077860397006892) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 1035953265466703956) (lf 48934106587159) (lf 48934106587159)) (node (lf 16040911055) (lf 1044959920737026108) (lf 16040911055) (lf 16040911055))) (node (node (lf 102264984453258) (lf 1008906381149601846) (lf 8560117997202043240474) (lf 102264984453258)) (node (lf 8389107765) (lf 1144039658134208564) (lf 8389107765) (lf 8389107765)) (node (lf 8389402709) (lf 9298194966416557129828) (lf 8389402709) (lf 8389402709)) (node (lf 16712130775) (lf 6789122472035066576908) (lf 16712130775) (lf 16712130775))) (node (node (lf 1026913085091496068) (lf 125353251864660) (lf 7010609516003201613862) (lf 1026913085091496068)) (node (lf 127007486189767) (lf 102260621869114) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709555343520) (lf 1022407285298987028) (lf 123709555343520) (lf 123709555343520)) (node (lf 14167666970339759226976) (lf 5903651735997144842254) (lf 14167666970339759226976) (lf 14167666970339759226976)))) (node (node (node (lf 1812045835) (lf 3211601) (lf 6936768486617095995412) (lf 1812045835)) (node (lf 16040583345) (lf 1135001672419278892) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 1035941170838667342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 1044959919126413348) (lf 1958125) (lf 1958125))) (node (node (lf 5704687637) (lf 3342721) (lf 6936804516513626652694) (lf 5704687637)) (node (lf 105015642742935) (lf 918836583665713204) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 1117010363385856086) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 1022439174492110918) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 499745) (lf 102263641817146) (lf 8560226083593100328986) (lf 499745)) (node (lf 17114325175) (lf 8412634131997808754742) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 9372081032898448162936) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 7969786150348663422988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486322021408760414342) (lf 1080981567373705302) (lf 8191327247407931654200) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1135009369000984634) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 1130491477466808342) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 7010483402019495477262) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548899) (lf 3211543) (lf 8191075022739054264334) (lf 548899)) (node (lf 7046766631) (lf 1135024762902249558) (lf 8560145037491505184828) (lf 7046766631)) (node (lf 14027399367) (lf 9298167921729048674362) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229092) (lf 1022418280549646358) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3359063) (lf 8560081965106489327636) (lf 13624254603)) (node (lf 16040583311) (lf 819749696221659180) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 8412679181188222074958) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958115) (lf 1022421580158320678) (lf 1958115) (lf 1958115))) (node (node (lf 10201768068) (lf 837764097616855084) (lf 7231970436092025864214) (lf 10201768068)) (node (lf 9076626847213796245654) (lf 1026922976333217844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 9298167937122211463254) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 1044959922079203408) (lf 679987) (lf 679987))) (node (node (lf 2214813719) (lf 1035930177802911802) (lf 6493992592248802672672) (lf 2214813719)) (node (lf 17114325175) (lf 9298086854736732602422) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 1022399588180606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641107641) (lf 7674674273965792755724) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 106501) (lf 3440941) (lf 7969849201842958352398) (lf 106501)) (node (lf 15637881001) (lf 139647037456474) (lf 8560289163674697580624) (lf 15637881001)) (node (lf 13893197963) (lf 9371873843126332932172) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3318163) (lf 7969849205141493235732) (lf 918828891447050372)) (node (lf 11879686313) (lf 8265060173910305767468) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579145) (lf 8855473096552094679118) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693613) (lf 846777891659677752) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 100064484048948) (lf 6125039693076896153626) (lf 2214797333)) (node (lf 16711622825) (lf 1135020364117164084) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509769) (lf 1135030259721961562) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 6789068428839538032652) (lf 1728691) (lf 1728691))) (node (node (lf 4228046863) (lf 1035940073541779532) (lf 7010609512704666730528) (lf 4228046863)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 139653010940110) (lf 1022439170599796748) (lf 139653010940110) (lf 139653010940110)) (node (lf 2072701) (lf 7969930265536739541004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204807) (lf 3211577) (lf 6493947549655459119124) (lf 204807)) (node (lf 90673421238059478307651596) (lf 1144039658604183652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697804) (lf 1008918473160212556) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789404873) (lf 1022418281220735008) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088337) (lf 3391851) (lf 7010456384819777716246) (lf 5436088337)) (node (lf 31339638579221) (lf 1008900880974168108) (lf 31339638579221) (lf 31339638579221)) (node (lf 117661905731730) (lf 126450683035732) (lf 117661905731730) (lf 117661905731730)) (node (lf 7584211047) (lf 1130511271226540092) (lf 7584211047) (lf 7584211047))) (node (node (lf 7969822190145161576596) (lf 139647037456436) (lf 6936768489915630878746) (lf 7969822190145161576596)) (node (lf 9224218816401005428890) (lf 136347495645236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305365) (lf 8486529217773582450784) (lf 6510305365) (lf 6510305365)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 1080977169327194190) (lf 7674674287159932289060) (lf 12013838499)) (node (lf 918844288368394372) (lf 918836584202731578) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332287299617) (lf 1022421578547707918) (lf 53332287299617) (lf 53332287299617)) (node (lf 9408965512754617893054) (lf 5682272792713718054926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1384581) (lf 3260741) (lf 7674566191972782178324) (lf 1384581)) (node (lf 8707709976289488486564) (lf 1135043454599921784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 9150621000632472748108) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052578913616040) (lf 846766896543399972) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3219847) (lf 8560009908611962896406) (lf 10134659219)) (node (lf 34638307581975) (lf 9298276000423524368428) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1080990361923141716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 999903577525436478) (lf 1974385) (lf 1974385))) (node (node (lf 1812111373) (lf 1116992772206690358) (lf 8191201130125690634266) (lf 1812111373)) (node (lf 16980091053) (lf 1144046255204073524) (lf 16980091053) (lf 16980091053)) (node (lf 8389304397) (lf 9372063007504822370404) (lf 8389304397) (lf 8389304397)) (node (lf 16577781975) (lf 7969714092754625363980) (lf 16577781975) (lf 16577781975))) (node (node (lf 10846928731713944436742) (lf 131950455947348) (lf 8191291214212866113584) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 1116994970223018042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 846758102060990484) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 7010456380421731205134) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 8191093037137563779086) (lf 1335429)) (node (lf 3825606697) (lf 123154362794074) (lf 8560181066288524214332) (lf 3825606697)) (node (lf 14564270277) (lf 9371972912422530613306) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 1022424877619511318) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3490135) (lf 7969822183543728963604) (lf 11476885643)) (node (lf 1071961176731369614) (lf 9371765739143089799212) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 9298122896727891165262) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859787) (lf 1022435873809694758) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 94563637493765) (lf 8191201127926667378710) (lf 118209782161559)) (node (lf 31339772813353) (lf 112155823800372) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 9150611998930776129622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 1044959923018727518) (lf 2007267) (lf 2007267))) (node (node (lf 2214780943) (lf 1116994971229945914) (lf 7231862355198526914592) (lf 2214780943)) (node (lf 12819308721) (lf 1035927976699134006) (lf 12819308721) (lf 12819308721)) (node (lf 8523604059) (lf 1130491476795719692) (lf 8523604059) (lf 8523604059)) (node (lf 1121531563521802424) (lf 7010609501709550452748) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1155205) (lf 3211569) (lf 8191327224318187470862) (lf 1155205)) (node (lf 12550774955) (lf 1080987064931844192) (lf 12550774955) (lf 12550774955)) (node (lf 5436448781) (lf 1026932871938080844) (lf 5436448781) (lf 5436448781)) (node (lf 57731273498665) (lf 1022421579353014298) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13892722831) (lf 3457381) (lf 8191246162823429537812) (lf 13892722831)) (node (lf 132503030833297) (lf 8265069181109560524844) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 9298276019115222040654) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 1022421581366280248) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 8926167092) (lf 7010483408616565243930) (lf 5972959257)) (node (lf 34638710399003) (lf 125351037141044) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 1135032458745249882) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 7674512144379207122956) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613844508694) (lf 1135019265209892940) (lf 7969849211738563002400) (lf 10551960982613844508694)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 794719) (lf 1022399588314824718) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 8560289126291302236172) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598033) (lf 3326265) (lf 7231817312605183361044) (lf 598033)) (node (lf 97318390292621) (lf 1117019160485757030) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1135019264605634636) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905372803301) (lf 1022421579755667488) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456911) (lf 3482023) (lf 7969687076654419230742) (lf 11879456911)) (node (lf 33538661720085) (lf 1135001672419590188) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 139646433181780) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927759) (lf 1022431477239513148) (lf 7449927759) (lf 7449927759))) (node (node (lf 6107389979) (lf 100064484294710) (lf 8191147086930162090010) (lf 6107389979)) (node (lf 4094124085) (lf 1080987063388209204) (lf 4094124085) (lf 4094124085)) (node (lf 6107603021) (lf 8855473106447699329120) (lf 6107603021) (lf 6107603021)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 117656804573268) (lf 7969840206738331500580) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 8412634134196832010298) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179297) (lf 1022435872199081998) (lf 123710025179297) (lf 123710025179297)) (node (lf 8523817073) (lf 6936651389728249266190) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646737) (lf 3211591) (lf 6936714443421567451156) (lf 1646737)) (node (lf 8707709976289488437388) (lf 1144052852877934716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 9372026965513663807564) (lf 122609439694991) (lf 122609439694991)) (node (lf 892971) (lf 1130507971080994852) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 3408255) (lf 6936723451720333836310) (lf 10403111059)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110882003) (lf 1135039055815114836) (lf 122610110882003) (lf 122610110882003)) (node (lf 7583965233) (lf 1022425980218163268) (lf 7583965233) (lf 7583965233))) (node (node (lf 221197) (lf 1144014369970962486) (lf 8191210137324945391642) (lf 221197)) (node (lf 69823216705591) (lf 7527109351664846848054) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 9372026979807314968678) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 10847144912192639614982) (lf 138547525812308) (lf 7969840217733447778360) (lf 10847144912192639614982)) (node (lf 1646665) (lf 8855401027962940342330) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 7969687072256372719630) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 6936804512115580141582) (lf 1597575)) (node (lf 11879653543) (lf 131950321729626) (lf 8191246185913173721150) (lf 11879653543)) (node (lf 15638143177) (lf 9372026955618059157562) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 1022439171270885398) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140957195) (lf 3277145) (lf 7231970434992514236436) (lf 1140957195)) (node (lf 1369121227708629008) (lf 8264979109117012951084) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573325) (lf 1080977167783510094) (lf 123709085573325) (lf 123709085573325)) (node (lf 1663147) (lf 1022420481317765168) (lf 1663147) (lf 1663147))) (node (node (lf 7896026202252887867526) (lf 1008900883457245228) (lf 7969849206241004863510) (lf 7896026202252887867526)) (node (lf 94300641405253634983526424) (lf 1026932871938015284) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 9298239994716249522262) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 6493893502061884063756) (lf 2023651) (lf 2023651))) (node (node (lf 6375612431) (lf 927853682484691020) (lf 6936768493214165762080) (lf 6375612431)) (node (lf 12685090977) (lf 9150548930943806783542) (lf 12685090977) (lf 12685090977)) (node (lf 8523604047) (lf 1022418279878557708) (lf 8523604047) (lf 8523604047)) (node (lf 2056315) (lf 8191201122429109239820) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 3424565) (lf 6124994653782087483412) (lf 122887)) (node (lf 12550758563) (lf 1035953267547095140) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1135019264605585484) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738601) (lf 1022431474957811738) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140973581) (lf 3424615) (lf 8191327227616722354196) (lf 1140973581)) (node (lf 3691421747) (lf 1008900880974118956) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906933904) (lf 1008923970718318676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980484325) (lf 1022435875017654328) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 125353386082356) (lf 7969714100451206758426) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 139646433132596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 1135033558256894042) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564565) (lf 5682272791614206427148) (lf 7852564565) (lf 7852564565))) (node (node (lf 794657) (lf 113258758045774) (lf 8191246169420499304480) (lf 794657)) (node (lf 8338874188302428700867) (lf 9298194941127789690934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1022405085873045518) (lf 53332689952801) (lf 53332689952801)) (node (lf 8523604031) (lf 6493920524759159963662) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 8559982885914686996500) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1144040758250029158) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 9298167931624653324364) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899561) (lf 1022431475360464928) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940557) (lf 3473779) (lf 6789122477532624715798) (lf 14026940557)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 1117015860944044116) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194319) (lf 1130522266342981692) (lf 16175194319) (lf 16175194319))) (node (node (lf 12483518610) (lf 100064484343862) (lf 7674674281662374150170) (lf 12483518610)) (node (lf 8389107771) (lf 1080989262411497524) (lf 8389107771) (lf 8389107771)) (node (lf 745549) (lf 9372081019704308629600) (lf 745549) (lf 745549)) (node (lf 7986667575) (lf 8559982881516640485388) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692598437) (lf 123154228576340) (lf 7969930278730879074340) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 8265069188806141919290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958062240) (lf 1022399588717477908) (lf 123709958062240) (lf 123709958062240)) (node (lf 8389599329) (lf 7674521152677973508110) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7379454317793767374980) (lf 3440975) (lf 8560027921910960783380) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 94564040212524) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 113255738146894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811051) (lf 1022435873675477028) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 3539327) (lf 7674638250666331865110) (lf 14161240211)) (node (lf 135802102669479) (lf 1116992771199516724) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 1144052852273938516) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 1044959921273897028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 270357) (lf 102263641767994) (lf 7969885237237047148570) (lf 270357)) (node (lf 1564859) (lf 9371783759039157452854) (lf 1564859) (lf 1564859)) (node (lf 6510338139) (lf 9298276037806919712880) (lf 6510338139) (lf 6510338139)) (node (lf 8120901689) (lf 6936768482219049484300) (lf 8120901689) (lf 8120901689))) (node (node (lf 15503515811) (lf 117656804606038) (lf 7969849224932702535736) (lf 15503515811)) (node (lf 7047028807) (lf 1035930175722438714) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 1022401787874983958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 7674692289463813898254) (lf 1335443)) (node (lf 12416524453) (lf 138546787336197) (lf 8560262132181328658494) (lf 12416524453)) (node (lf 13893214411) (lf 927853679062138956) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 1130491477735243802) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 8191201126827155750932) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 9297996777246626889772) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 8412724217184495861838) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389533805) (lf 1022435874480783408) (lf 8389533805) (lf 8389533805))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 8191291199919214952470) (lf 1677910037)) (node (lf 12416639129) (lf 113255335444532) (lf 12416639129) (lf 12416639129)) (node (lf 103971162662587912732344344) (lf 1026943867054456922) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 5682263784414951669772) (lf 2056403) (lf 2056403))) (node (node (lf 6375563287) (lf 112159112249420) (lf 6936804522011184791584) (lf 6375563287)) (node (lf 104466222612640) (lf 1080963973643976758) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202699579599) (lf 1022424876948422668) (lf 140202699579599) (lf 140202699579599)) (node (lf 1007675) (lf 8191210129628363997196) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3424567) (lf 7969669061156398088212) (lf 1171591)) (node (lf 33538393350157) (lf 1117018060839911524) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 8412679180088710447180) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835916005) (lf 1022407286104293408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 3178857) (lf 6125012669280108625942) (lf 2214731789)) (node (lf 12282388627) (lf 1135001672419541036) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1117010363385823316) (lf 6107603027) (lf 6107603027)) (node (lf 16980484269) (lf 1022421581634715708) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 138547525812276) (lf 6936714446720102334490) (lf 14563877013)) (node (lf 103916399583387) (lf 1135024762163740724) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454455960) (lf 1144046255204073562) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114405) (lf 7010438364923710062604) (lf 16712114405) (lf 16712114405))) (node (node (lf 123156108083344) (lf 1008919572671741957) (lf 6789149506826970382372) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 9298276005921082507318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288929) (lf 1022413881966198798) (lf 6510288929) (lf 6510288929)) (node (lf 1148555360443678942) (lf 7305577264003856629774) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1384583) (lf 3547567) (lf 6936696429023057936404) (lf 1384583)) (node (lf 103915460010125) (lf 1144046255673950320) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 9150611993433217990732) (lf 122609573945547) (lf 122609573945547)) (node (lf 9150666052579048063144) (lf 1044959918857977888) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1204243) (lf 3424633) (lf 7305631311597431685142) (lf 1204243)) (node (lf 31339772698647) (lf 9298194935630231552044) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 1080989262411497556) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958119) (lf 1022424880303865918) (lf 1958119) (lf 1958119))) (node (node (lf 2214813717) (lf 1026920779524898870) (lf 7010609509406131847194) (lf 2214813717)) (node (lf 8389107757) (lf 1080990361923141684) (lf 8389107757) (lf 8389107757)) (node (lf 794709) (lf 9371981942711529554020) (lf 794709) (lf 794709)) (node (lf 16712130743) (lf 6936696424625011425292) (lf 16712130743) (lf 16712130743))) (node (node (lf 1026915284114751620) (lf 125353386082388) (lf 7010591507102250238000) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 1008908577555513402) (lf 127008023060679) (lf 127008023060679)) (node (lf 827491) (lf 1022413882368851988) (lf 827491) (lf 827491)) (node (lf 1729451534465302624) (lf 6125012664882062114830) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1812062219) (lf 3244369) (lf 7010555462912068419604) (lf 1812062219)) (node (lf 16040468623) (lf 1144008871808237612) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 1080977167783460942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 83418980840614172431630340) (lf 139647037456389) (lf 7010591492808599076886) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 927843783054671924) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 1135024762163773526) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085497268139327664) (lf 1130525565549002822) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4093812749) (lf 1008908580038639674) (lf 8191327230915257237530) (lf 4093812749)) (node (lf 2089151) (lf 8486421108292781178934) (lf 2089151) (lf 2089151)) (node (lf 69825498701903) (lf 138001326563388) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905775456441) (lf 8191147079233580695564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1384489) (lf 1117010363385823237) (lf 8560289150480558047288) (lf 1384489)) (node (lf 5973352521) (lf 1144016568389943354) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 1022407285433204758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 7231844330904412749838) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 8560009904213916385294) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144031962022789206) (lf 7969876248729490063420) (lf 3288670245)) (node (lf 14564270279) (lf 9371954898024021098554) (lf 14564270279) (lf 14564270279)) (node (lf 9003056068993060733092) (lf 846759199962005526) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403045515) (lf 3408215) (lf 6936804515414115024916) (lf 10403045515)) (node (lf 855780697633505422) (lf 8264961094718503436332) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 8486466157483194499150) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 837764097751072812) (lf 7305757412386998288406) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1080966172666970164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9371954913417183887446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 1022439175700070488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813711) (lf 1080966174076698682) (lf 6789140497428692369440) (lf 2214813711)) (node (lf 12819341497) (lf 100061598613558) (lf 12819341497) (lf 12819341497)) (node (lf 6376087639) (lf 1022401787203895308) (lf 6376087639) (lf 6376087639)) (node (lf 136904835801273) (lf 7969822179145682452492) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3457325) (lf 8191210130727875624974) (lf 172037)) (node (lf 1400875) (lf 1026943869269082208) (lf 8560289168072744091736) (lf 1400875)) (node (lf 1679437) (lf 963882476215369804) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 846761398985261082) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891648401540) (lf 3514795) (lf 8191210134026410508308) (lf 918828891648401540)) (node (lf 132503030833321) (lf 8855355984270085161004) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 9298194954321929224270) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389501005) (lf 1022420481854636088) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 102263507337268) (lf 6493974574551758274586) (lf 3825410069)) (node (lf 16711622809) (lf 117653516222516) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 1144037459110920282) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 6936642381429482881036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375530511) (lf 1080976069681348684) (lf 8191201133424225517600) (lf 6375530511)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 1130525561656688652) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1024117) (lf 8191291194421656813580) (lf 1024117) (lf 1024117)))) (node (node (node (lf 204805) (lf 3227961) (lf 6789095454835348815892) (lf 204805)) (node (lf 90673421238057828838834188) (lf 1144039658738401380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 1026932871938129996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404841) (lf 846764697520144416) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219409) (lf 3441003) (lf 7231817313704694988822) (lf 5436219409)) (node (lf 33538930286629) (lf 1026915279752085548) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385299) (lf 131948912263252) (lf 5973385299) (lf 5973385299)) (node (lf 8523751535) (lf 891816086956720188) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269787) (lf 837769595174993974) (lf 7010555466210603302938) (lf 1269787)) (node (lf 9224227823600260169882) (lf 138546787336244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510305357) (lf 8855464099248444571744) (lf 6510305357) (lf 6510305357)) (node (lf 8121147479) (lf 6493947545257412608012) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 1144027563976278094) (lf 7010609514903689986084) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 7896125300132025040954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288929) (lf 1022424877082640398) (lf 6510288929) (lf 6510288929)) (node (lf 8523849849) (lf 5903633721598635327502) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646725) (lf 3293509) (lf 7969714097152671875092) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1144050653720461432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606508239) (lf 9371981929517390020684) (lf 131406606508239) (lf 131406606508239)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3416479) (lf 6789140491931134230550) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 9372062976718496792620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1117019159478976596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161873) (lf 1022439173955239998) (lf 7584161873) (lf 7584161873))) (node (node (lf 4093861909) (lf 1135007170581987382) (lf 8560136011600552755226) (lf 4093861909)) (node (lf 138551150198956) (lf 1135043453861691444) (lf 138551150198956) (lf 138551150198956)) (node (lf 696397) (lf 9372081021903331885156) (lf 696397) (lf 696397)) (node (lf 16577781943) (lf 8191075021639542636556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144904496058220550) (lf 136348368306260) (lf 8560289146082511536176) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1135009369000935482) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 1130506870495608852) (lf 1892579) (lf 1892579)) (node (lf 3293443) (lf 7231817309306648477710) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 6936723447322287325198) (lf 1138823)) (node (lf 7046832169) (lf 125353251864666) (lf 8191327249606954909756) (lf 7046832169)) (node (lf 15638012101) (lf 8855473085556978401338) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 1022425977131155478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3178841) (lf 8191183112428646236180) (lf 13624369291)) (node (lf 1071961176731336846) (lf 7527109346167288709164) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298487312) (lf 9371909873022863589454) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859755) (lf 1130525563401519142) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 94566926155820) (lf 8560136009401529499670) (lf 118209782145171)) (node (lf 66524279136309) (lf 963882476215304244) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 9298185951520720978006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 5460875833932270125068) (lf 2007251) (lf 2007251))) (node (node (lf 4228128791) (lf 1135009369605242938) (lf 8191093047033168429088) (lf 4228128791)) (node (lf 12819308705) (lf 1080963973643927606) (lf 12819308705) (lf 12819308705)) (node (lf 69825364418639) (lf 1022407284762116108) (lf 69825364418639) (lf 69825364418639)) (node (lf 9187586568371679461560) (lf 7231970430594467725324) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1220741) (lf 3244337) (lf 5682272796012252938260) (lf 1220741)) (node (lf 1400995) (lf 1135030260460388448) (lf 1400995) (lf 1400995)) (node (lf 5167947789) (lf 1035940071327039564) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642343) (lf 1130507970409906202) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892706443) (lf 3539301) (lf 7969930269934786052116) (lf 13892706443)) (node (lf 16174686377) (lf 9298086849239174463532) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 9372062995410194464846) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 1022424879901212728) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 8926216244) (lf 7231844337501482516506) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 131948912214068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 1144039658134208602) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 7969660049559096819724) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613844508686) (lf 1135019265344110668) (lf 8191210140623480274976) (lf 10551960982613844508686)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1130485979371716622) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105000128700) (lf 5534689832924518449166) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 335897) (lf 3359035) (lf 7674539170375017906196) (lf 335897)) (node (lf 95119232770189) (lf 1135033558861054054) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1144026463994593356) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388489) (lf 1130507970812559392) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940559) (lf 3359091) (lf 8191048005539336503318) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 1144008871808548908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385285) (lf 1026943867054456916) (lf 5973385285) (lf 5973385285)) (node (lf 8523735119) (lf 1130517868296405052) (lf 8523735119) (lf 8523735119))) (node (node (lf 6107389979) (lf 100064618512438) (lf 8560081968405024210970) (lf 6107389979)) (node (lf 68723570860085) (lf 1135030259721961524) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389353557) (lf 9150666047623862812768) (lf 8389353557) (lf 8389353557)) (node (lf 8523800631) (lf 7674539165976971395084) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 8926216276) (lf 8191201135623248773156) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 1022439170734014478) (lf 123710025113761) (lf 123710025113761)) (node (lf 8523817057) (lf 7010438366023221690382) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384601) (lf 3293511) (lf 7010501419716539875348) (lf 1384601)) (node (lf 11879669927) (lf 837764092583641132) (lf 11879669927) (lf 11879669927)) (node (lf 131406606491847) (lf 9298276018015710412876) (lf 131406606491847) (lf 131406606491847)) (node (lf 909387) (lf 1022424878559035428) (lf 909387) (lf 909387))) (node (node (lf 12013723795) (lf 3441023) (lf 7969741119849947774998) (lf 12013723795)) (node (lf 105015777091751) (lf 100061195714612) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1144046255204073556) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 1022431477776384068) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 499739) (lf 918836587491065914) (lf 8560145018799807512602) (lf 499739)) (node (lf 8523341883) (lf 837769591886659638) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034775) (lf 9298276032309361573990) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147481) (lf 7231862344203410636812) (lf 8121147481) (lf 8121147481))) (node (node (lf 12282306727) (lf 139646903238740) (lf 8191201146618365050936) (lf 12282306727)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022431474555158548) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 8191048001141289992206) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 7010591488410552565774) (lf 1204363)) (node (lf 12416524455) (lf 131950455947354) (lf 7969930293024530235454) (lf 12416524455)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 1130525562327777302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5167489035) (lf 3293529) (lf 7305757411287486660628) (lf 5167489035)) (node (lf 1369155862660448272) (lf 8412553061706957799468) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595533) (lf 1117005965339344974) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224444023323630321834) (lf 1022424879364341808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963870386017198214) (lf 1035922481221517356) (lf 8191210135125922136086) (lf 963870386017198214)) (node (lf 11511308765289750265880) (lf 1080976068271767604) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 6936615359831718608908) (lf 2023635) (lf 2023635))) (node (node (lf 6375858209) (lf 112159112200268) (lf 7674638256163890004000) (lf 6375858209)) (node (lf 12685025441) (lf 9298122883533751631926) (lf 12685025441) (lf 12685025441)) (node (lf 123710025162959) (lf 846753702403866636) (lf 123710025162959) (lf 123710025162959)) (node (lf 1024123) (lf 8560136003903971360780) (lf 1024123) (lf 1024123)))) (node (node (node (lf 188423) (lf 3473717) (lf 6789077440436839301140) (lf 188423)) (node (lf 12550758539) (lf 1035953267681312868) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1144026463994544204) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 1022439171539320858) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731791) (lf 3457383) (lf 8560262109091584475156) (lf 2214731791)) (node (lf 3959857203) (lf 1026915279752036396) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 1026938369496236116) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676941) (lf 1130525564609478712) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 131950321729588) (lf 8191075029336124031002) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 117653784674356) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1144040757645852762) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564533) (lf 5903633720499123699724) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830161) (lf 963883579015348302) (lf 7969930276531855818784) (lf 6509830161)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 1130491476929937422) (lf 6510338081) (lf 6510338081)) (node (lf 115457101795695841518534718) (lf 6789068429939049660430) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1106053) (lf 3506491) (lf 6051252713483388846100) (lf 1106053)) (node (lf 130304007577765) (lf 1135039056419192944) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 9371954907919625748556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 1022435873407041568) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879587985) (lf 3506547) (lf 6936696430122569564182) (lf 11879587985)) (node (lf 31339772796951) (lf 9298185928430976794668) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704818709) (lf 1135030259721961556) (lf 5704818709) (lf 5704818709)) (node (lf 1974511) (lf 999902478013808700) (lf 1974511) (lf 1974511))) (node (node (lf 12483518602) (lf 1008906378532012037) (lf 7969822186842263846938) (lf 12483518602)) (node (lf 4094074925) (lf 1117018059967332404) (lf 4094074925) (lf 4094074925)) (node (lf 1024091) (lf 8855473108646722584676) (lf 1024091) (lf 1024091)) (node (lf 17114800375) (lf 6051252709085342334988) (lf 17114800375) (lf 17114800375))) (node (node (lf 774711505958748292) (lf 123151745449991) (lf 8560289139485441769508) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 9298086856935755857978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709957996704) (lf 1022401787740766228) (lf 123709957996704) (lf 123709957996704)) (node (lf 8389533793) (lf 7969669057857863204878) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1138699) (lf 3457359) (lf 6789149498030877360148) (lf 1138699)) (node (lf 16040468647) (lf 1008900880973856812) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 1008919572671791182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 614443) (lf 1130522264732368932) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 3244417) (lf 8191147084731138834454) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1135007169977434164) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1008923970718351446) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 1022431477910601798) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093911053) (lf 963872583764852794) (lf 8191246166121964421146) (lf 4093911053)) (node (lf 17114325179) (lf 918834385179476022) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001999) (lf 9372063014101892137072) (lf 53332690001999) (lf 53332690001999)) (node (lf 66527500640313) (lf 7010555458514021908492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 127005875298467) (lf 1008923973335646294) (lf 8560145035292481929272) (lf 127005875298467)) (node (lf 5436416069) (lf 1080966172667232314) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 1130488178931875862) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 6789122473134578204686) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 8191201123528620867598) (lf 1597587)) (node (lf 15637749925) (lf 138547391594586) (lf 8191291225207982391364) (lf 15637749925)) (node (lf 13758980291) (lf 8265069198701746569292) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3473755) (lf 8560136008302017871892) (lf 774698310208405636)) (node (lf 1450153) (lf 9371783753541599313964) (lf 1450153) (lf 1450153)) (node (lf 123709085573265) (lf 9371954909019137376334) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194605) (lf 1022439173015715888) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 1135001673158066220) (lf 8560226081394077073430) (lf 2214797335)) (node (lf 16711622839) (lf 113255738097716) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297584173080) (lf 1035951066443415642) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2056371) (lf 5903624713299868942348) (lf 2056371) (lf 2056371))) (node (node (lf 4228079631) (lf 112159246467148) (lf 7010591498306157215776) (lf 4228079631)) (node (lf 104466222547104) (lf 1116992771199811638) (lf 104466222547104) (lf 104466222547104)) (node (lf 1144037465621446862) (lf 1022425976460066828) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2072827) (lf 8560145011103226118156) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1237127) (lf 3473719) (lf 8191029990041315360788) (lf 1237127)) (node (lf 33538124849165) (lf 1117018060974129252) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 8486466156383682871372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 128108608659657) (lf 1130493677161185312) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473613) (lf 3260777) (lf 6493947550754970746902) (lf 3288473613)) (node (lf 12550824099) (lf 1144008871808499756) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1135024762163740756) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 855787291548303420) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458905) (lf 139646432870405) (lf 7969732114849716273178) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 123151745499188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087579) (lf 1135043453861691482) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 7969669056758351577100) (lf 16980549861) (lf 16980549861))) (node (node (lf 2617548835) (lf 1008919572671741959) (lf 7674638258362913259556) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 9372062982216054931510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794705) (lf 1022418280012775438) (lf 794705) (lf 794705)) (node (lf 1148555360443678910) (lf 7674512145478718750734) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1646727) (lf 3178821) (lf 7010483405318030360596) (lf 1646727)) (node (lf 130303739076749) (lf 1144046255204073479) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 9298185946023162839116) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855486620552901755048) (lf 1022408385884373028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3449251) (lf 7674566193072293806102) (lf 1543675923)) (node (lf 65424767508503) (lf 9371981911925203976236) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232775720983) (lf 1117018059967332436) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718415) (lf 1022431477373730878) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214813709) (lf 1035927978779656246) (lf 7231970438291049119770) (lf 2214813709)) (node (lf 12685107373) (lf 1135033558256894004) (lf 12685107373) (lf 12685107373)) (node (lf 8389402701) (lf 9298240002412830916708) (lf 8389402701) (lf 8389402701)) (node (lf 17114783975) (lf 7010483400919983849484) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284316102788) (lf 126450682986501) (lf 7674674293757002055728) (lf 1026915284316102788)) (node (lf 118211393151171) (lf 1026922976333430842) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 1022418280415428628) (lf 843875) (lf 843875)) (node (lf 1729451534196801632) (lf 6493947546356924235790) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 9597722763) (lf 3260753) (lf 7674638249566820237332) (lf 9597722763)) (node (lf 11476983951) (lf 6863008545114027376684) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 1135020364117213262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 94566925893676) (lf 7305739397988488773654) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 102260219002932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1144031961552732246) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 1044959921408114758) (lf 974931) (lf 974931))) (node (node (lf 172045) (lf 1008908580172857402) (lf 8560262112390119358490) (lf 172045)) (node (lf 12819325111) (lf 8855355989767643299894) (lf 12819325111) (lf 12819325111)) (node (lf 6510338127) (lf 124807858315334) (lf 6510338127) (lf 6510338127)) (node (lf 136905775325369) (lf 8560081960708442816524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2751782949) (lf 1117010364258517078) (lf 7231979464182001549372) (lf 2751782949)) (node (lf 7047094345) (lf 8412724206189379584058) (lf 7047094345) (lf 7047094345)) (node (lf 130307497435301) (lf 1022408384944848918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 7305631307199385174030) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p32117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6656b870b0e261e2c32b8b591816290452182ae98174c742a7931496b3496c56b870b0e261e2c32c86570d0e1be45ac926b03620e8a5acca41148601d406c83a296970d545ac4ad79696193456b4b4b8e261c2c3c481430f152b5e92d8687261e1be456b83270e261c2c3c68531028204f415587a11696018c03787a303be302c1a78a9786b22a5a5a5cb5b0f962d2a605cea91c96379c7678e690b920b2c5a54ad78d0e496c98786f900c601bc38987a30e16302c193878d027a2d641558ad703be0d2c7348ea90596379a98bc6f107454c3e19387130e161e2c3c686f102820e8a935c70b0e261e2c32b86590f1a1e8493584af14524c9c6974a298f9628a2935c7a1262228443e5931f0a4e17442e58e5b093a4c8a92dc70b0e2649ac3c586570cb21e34987925b0f424c5c6979321264f15246a553258d0e0a8c37c53218f42291c52286870a624c4415784af0df14c5e38587130f16195c32c878d0d0e1f2c15186f9264228a42578a110a9e4c5a508ca11141e01d2991c5850b123212514ca271452347403a84ab0aa63142990c5311a3a153c667531f944e28a403a531d9422283c157531593ba276c157526ba62a195c32183270d0e0e1c1c9831f0df24c7c935931ca63f1a4c34380cf05194c76343869305114c6e91e883aa6330db45c547f380aa1fcc44a53179986333c2a984a7185921f643e87f09127124c449887d91b621f298ac68726270e4c37a5311948a291c03a530f8e261a1c385864d0dea0e4c3c5530d819e01d2985c14300e94c2615183a082af1e8c0aac15502ad496e696925b0a96352292dcd2d1486290492d855518bd055600b8154a60f1624646525b8e261a44343870b094e1be437984450446195c06980750a6206e492d42af85620abc03a5305853a4c0e36b828ca6030c2418080ed026a044a95ec7a10dc24af297fc7a10ebe1b643df52e98eaa4ba2968d2d10f7d222646f8888a5fb229c43c52fb8286088497cc0db00e94bde42e8858a5eb0a6414452f385320a32978c8cd116d4a763ce836d25394bbe3ce82b906d60cba976c3e10c3d4b963d192e4a547177c95152eb819a02c2974c10905d54b9e1e8860ea5cb0cfc38887aca5c71abc3d652e182c605d482552df8f460aec1b98346a5bb107421f52db881e01d2956c7a325594b663f98054908f236c42352d7912e212e452884aa5ab12fc27347eb8fd6208a969c6b10de514363d186d30a194b4638c833ea59f1b5c37c4d5786c2355a966c6d30f79355e3d187b10f5e1a0c3888d56a5971b5c14448a18f4608c445052c984621a5a963c06d00e206f291bc7a30f5a1c4491b52c587c248a2961c6d30f8514de07681188a6714cc03885368a1b0ddc3e145078a1a1c5c2834423884a108c01146138bbe184a960c5e70db60f843b28622a57f1d843de52bd87061efa95dc2190426181295cc2a30de922861ba83428fd31fa445052b791ce226a95ac421083e008a959c01f02a54ac695388eea55f17a42f58022a55b4ab419f87110f5d4ab63d186830f614aae2f2873f0d6a1812954c23105194a9e46f88b4918b231433c52a586ca4982951c3d10c254a8645b88cd11154a7e1558264a53b0ae4197529b826e04425a2cb450aa22cc28f3c6ed0dce479a94cc6dd03f54a5e36e926ca52b29e453e87c914f54a4e18b805510921fce46587f2a5230af439380f106054a3e1d483e4a51b00c410981c103b5027e0168259013d03ae07580e90e4d4a2e04282330d2d4a260178104a4531d9c9145287805e04ec03a52858382075a235c1c103b10ebe23583af07c54a0e2018405087d4a0636d927f883a1a5a8c1c201040e460a93ec041042e01d293dc20d062503fe073813b01fd49e62028461096949de021840900e946e637486ed237149d612e926ea4e7039c07f5271a4de028435f8264a4df00b404f481391ca204a934c04124d149b61098041038207ea935c041042e49a60fd800d00e921ae471886aa4cf1e843ab9262a4cb128c03a52638dc20df43df52618f3e1ad439f87aca4bf0c941938074a4bb1e643a783710f6d496e2ed878d0f120354192832724b3104c03a52578cd219b492ac707065e494e46988df10a549460728102a49f1e641b7924b247e1eda926c0690a69144e25d851309c94916371847ea47723ac42752398f4608b41af8342a46b1aac91d52338bba1cdc35292349ad317943014c0f8ed21c9a56dc6bb0f6129266b692391ad248cc3e58d6b0f3e1cec3d686830d6a1af492287eb109e2b6c3cf924b1492303a925c79906de05241a88229066529265248d5786ea0cfa524cce515b6355c52482bf05822d740ee810324930d5c0e6924781f641b2922c79f0e761eb435a8d570bba1af456d86bb18c61a644548ce507722d740e687350be9490e2068788a483053c19b52339ada48cc1b79242a46735b4919879f248148ce91c8d691ada48cc921cc0f0f960d846b55233a46649063e58d6aa47f23b491ec8e710a148ce1a487990e7648cc42787eb10460d9456d8b5d04521eac34c86b50d76355c63181cd2477026c1235233829248ca91cc7cf1ad948de118833ea46b07342fa523386920cc415b8b5c918b239c462523185720cd2917c3a908061cf41e4522d91d623a2915c7e911e548a62f386dd03f2188a32ec7630f89196e32d80730cb9) (ReplayFast.packedGroup 6 0x1aa44938985132625f44a381cd0d9612742f989711152165447588e924b928a6033806500ae0024030806305461b5c37c8df70c864c9c9298a289cdb08a40e682b71cda4c7a4bec97d132524569339253122a22b2514c31f06f228a2993c2a30dae08c41ba828d051249a418f83a1037a12740584a2986ce0e6a4bec7cb12f92416016803106924c9c514892706b22412993c2ab04d94c9609392928fd71fac42753158e1e13c43c64931925a24c42b2931512554c8e2ee88a9106617cc167862506161e2a48ac90f122a159498a8908a643179c71f531f8bba22a441185f30486189414986f4a63b20dc413c8cd104d4c560168033094e112271fc6430eb238fa987c6d5093a1be2983c6d10de921de4668876a54322c47ae8165225522c60ae81711e9522b66fb8643149e189401988b514821b5c929891d0546499c535930f12761b2c3a587990d4a177439b85f3115222ac45688eb11be233442788b1104a20dc950861103c20a241138231131e0adc1a59306a61f073449d5307866a091c0b282d2a56317440de52a186f20dd44b3898f04520d2c94e526b859e496e45688cd106d494e0168031053a08ac1334f0984863bf645588df10493b5634586f89d9f3fdc1658fb29d8b494c3834eb78b2e1762754c1cd1ccd3a860ff8e909d1f1b5424e86f29cf30c7c1b983009cef1b4c3df4e6d91d6213c1974e3f8da218826fdc75b0a4e1e226fbc6d7257136de18f875d0f1522d62f28db690eb22d446f88749b6f1cf432686028ab3156401680330d22111c6db8df7143e15344f54df78aca36ca6e8c8cd115936de4d6899d0a9e36ca48ac9210f962452498c9410f9624c26d9c9970aa6273a6d7c6cb0c1d1fc646d87f100a91246248887d90fa015256ec13500e915662ac9324952f2a5c6e88db30a0206146d74a97831a061c6fb85011c71260e72d8e1d1b6e14040cc8dfa9007238c40148d18a6201d22cfc6cd0ea64b9c45982e30ae7239c46887068ab3156454b89830de215cc56e859f0e261c2c92f878c8ffb23943fe4add95ba156254ac34f1529385e53e8c5f869e2a7a2b9c57315bb12bc2558c5e8ae71bc432186590d261a1c2b9893515b915ce2b98c5f8e3e317c6f3ccc10aca311262fc7a10abe1f2c627471f8a92154c2a78c2a8b3f1a4c34389348ae71a4c3438497126a1e8403a852d0b3e0fa42b98efd0e3e317c3e58cff1a6e0f4464d4c5f9a3e32441e88cf68e3f152438f854f18ed1c7e38f854f19691c7e1e8854f19a115ce3d0871f0ae3317c2b785710ae6323a62fcc5f193e160c6834c5f8b0a1624641471f8f421c7c69387959922163c67b471f8f4215e467f8577193515e62bc857d1901156654b86430cb2260c34382a30df21c7c3ca45478ab2151c62a854d19ad151e2a28547186915666928c4d0ab2332a3cac7130e161e3434386930f4224d456e87950e3a1a443d183791c2e0a2c0fd8021003200746f383e502b6169494d8c5e9c2f1c4c385878d15ba1e84372876d019e0a0c03a811b0a5a050409b85a31c7e3adc7508e171cb63a3c10680c305ba39a614b8317108e20ba71fc5ad0f4235546d3cd250b0a341262fcda70a1e317a6f3cadd094201d429685a307ce11fa6d3c7a10b4a374470b81991c712b762988aaf895e01d249ac03d00820a2a3cac7130e161e3434986870742050406c8075007a0a3238fc68705461be44c187950e3e0da43498687051a033c92f471f86d21e8438f87130f4600fc0208a6d13220c241b689688f2b2a5c3c3868705461be432186590c4a24d42f689830d260c9c18f8795155e497c93e8de6955f1a1c37c869301aa09a4133838710a34a3414447958bda077c428807501b21e52428c7a31322247c734893c8f2b17b40ef85dd0f421e5438e871300ea035425784a10956369c1f48aaf10a2041c56e8e3f16d62d2c5af4add95ba2d2c5744aaf8f4239b471f8acd15d216245574e3f9cd238fa736c7a116d62d1c2c48b249b4f1c743898da7020e21442b6850518bd214618587a10f2a1e8c73c8e3f1cd22dac5af874b10a139a61a581cd1cd20e1c7364e3f8f462c2460281cd1cee171c71f48519d5208a43d087951d8a0ba441d884111ce217442888f5065e0d2c5b586cb0f6d3b165d08ba90a8e2e02754c2b705722bda73cca9d15ba2a2c574874f05721b2c3db82e911de20f646f883c9b4f1e8438e87131d52142c2cf8e791d423c2472d8da70476171c5694ea98e3a1c4c2b6850918bd34b639b88d391be234c3834c5f8f422d646a18cb10b06346a5accb59260e33f25acc5850b1e32625a5c74b0d96142c284856d079e1edc958860e89cb1d4427292a10c1d2c1643d87f991ca1fe256bc14101ae01d254bc687257128a61a9834f11fd24d64c1871b0e261a1c3858ad7126a193437a86f30c061e2c302822101b600cc03a801304420aac0eb493593061a1c5ac89350442196437a49838e261a1c38586570de610443c4493585462d6456b925b0d261a1c3d186f90dea190c3c38c5f145224d406a826913062a5c5824983869e2d2a49ac93524be26041a78932926b260c1a7893494531a4c3438ed5063e28a49348d2d1bcf00f41454d2d9daa497c94380331bce3b1426989da94531e8406c84af1c9628a42e38d4a98bf34b45208a4300ea12bc2558d490a8e317a605c0d900e9)) (q (ReplayFast.packedGroup 6 0x198a22dc41b097e22cc45c92b725fa22342a1845b033213aa9a1c28d051e08bc0fd53418276040299fc231067d1c061b7870106654cf63849230a67744c42709134a673073446f533781d60402913c7ed10620a5a2f8c6a30be147f63ba877123f947ee91391faa66b12542eb533381ce040a8abd1570ee645fa998c75b00de14b43c888f90f194cbe39f86b50f554cb635d87aaa657021c9665329810e02c2993c6e3092a107456d86bb08f60d9422280af015a49ba991c07f01614c7e24a841d08e94c563ab87bca60b2e742a88b8ea6030a8414f8074a5db1b8494752eb86fa4b9e37087c2a5c71d8491852d186c24982942c6bb0f5949c636f928ea44f1dcc91352578dbe166c3de52418436077a73cc73b0f150aa6111865e854b0aa41528074969703b40884a97819601d24c1c5070a0a130c08848fb844623e639e865e8be30ee42f848eb81ae06f2473c2230cc5239636f87bc88ef1a2423b48e387520f9a46fc7372645167e2ef859e91bb1e645a544e58bbe139246dca971305236645b930091af00c494248d5805a49c2335c66b24ad180e2f28602919f1d4497348cb8f424b42463c79d248122fe38b9314916305cc45848a7857639e2082c02d020917c62ee85f08c1f177c30741d1805207420e9c02903a5073e01481ce878300ac1e043bd80560ef21ddc02b07750efe01583be813b009404e410b806e042a07ec02701f9079e01c81e683d300e40f441e5807207920f6c03903d907ae01c81ea87ab00ec1ea43d780760f5a1e9c03b07a50f6601d83d88c23177c30847ef91d61fba442c8eb110921964658864903b232c40e487f919622fa431c8cb10fd217646d88628fff236c3ff484190ba210241cc85d107120a642e8828901f2174407488d914e2232406c8a7101922ae46f88dc906b237c41a486991be22aa42dc85b10d1230e42d88c29133216c44c488390b6220a460c85b11f521c642d8870914b22944604831914a20c240fc8a5103d2056452881490c3229447c470591ca1c1242cc8e510c11f8e47187e29033238c40c470791b21c1a3fbc8d70e0d1fd646a87068fdf233c3834679918e19e202ac7f700a91fb63fa80548fcf1fbc02a47e58fda0152003c7e7000d1c163f280068e03216442e88f50f6d0cce2c6836f029e0cc43828799066619dc38086710f6e226e47688e71136150a197c79d065d0cde3ce833686631e7419843358f3a0cd23dbc7990f6d150e3cd85428be717742f945f58bba17d2736c03d1cd90ab635982aca53700fc94d4e778f4239da966c03d25d524c624b893089431ac425045598f3e1562961c22b26094afe3d092c2a5771e7c97152998f424b32947c7a1257d49ce0209298813f034c04f52638bca4aea929c043251d14de01f853695b71e7c56d43af80860eba235c21308d503fe01780fea4a300bc93952318f42498a0fdc04103f50f9e02183e687d7010c1f543e580860f921f1c04307c50fa602183e88f831e843e047bf8f421efa3e1c7a10f851ef63d087bc8f8b1e843e2465d8f4219720ecc03103b10d1e3d183468f5f1e7c3d740a5805a0292050c02d01410ed62f483b4820700bc08146238bce188a917c02f24a1044e01f8112822b00fc08a4119807e046208bc03f022d02c601e80b0814700b405140a7805a029a080c02f0201044601f81108c0b179430246078bca181a310c5e70c41187e2f3861e83af00c40eb41df8062077a0edc03103b5077601881dc878f00cc1e343c580660f121e5c03307950f2601983c8879b00cc1e6433f8f460cfa1a0c7a306810d0e3d18342868b1e8c1a246098bca18223d8c79f0f611eb63cf87ac8f571e7c3d5445f807a117a45ac6ad116948ae3599252a43300cc917512f86ee05523f1c7e3000d022e045869687630f9c2f483b10e4d436e79b903102ca42ea11bc68f046e08d439390b18982130c01148798f321b3c22c87b7245621e222fc0cf08be39b27fec70d0e2a1e22736c08b016138fe118837f051936be2f381f91c7d313639e864d0f1128a635281cd0485289e2c0858d1a491e4e3ad86d50bce190c97642ad855a114a191c74b0e9a344a190c3230641180e39e92430c051e463c887090f2527062ed88d18a5e23422a0c541186a1544626497d826e04d43c649318daa107423d49278a5a141a190c32100e924560ba81791e6124168c790690596468a474cf5f02fe417a466d0b11f86113c85648c9a04e48642279214916f00fc0208308915b3ff486d8199225d213e007801102a515062b385551995128636a84970df1114e36a84a10df1089e36a865709361bca02bc06700ca015c004806100c622b436b8df705461be43219327120a019c03280570012018403182a30dae1be46fb8643264e189493388ad0f2e00cc45a89150d5228a4113898112ba28d4522822906da1d4c94e85df0d96215442c88cd10ba1f2c45b88c911ea289c6d786790f6e127422989c0844f018403280631bee190c033926900ae002415186d70df24c9c3129267124e0a2411388e912fa24c439885dd0d521e5c0e682b71cda4c7c1b688eb12be213c467874b066a1c1c2a0895492fb1cc42ee86a90f2e25ac4a08a53056a1d4c0e6931f11d6213c46792310e0e150451149278e621aa46fb86430c4a0a8c36b86f924ce1e5c1b488e91cda24c2474c7310bba) (ReplayFast.packedGroup 6 0x48ec41954e5802e0282a71ce251c3e0b2c6eb54e18bde3942a6fc03b006e383a65cc5e50bce32e43148cb6a9bb1c5439085e70bd2142c284846107c9536ea6d87710ee63ad2a6dceb90eea3c2aa69d4cf29a553662f285eb043e076aa6bc469283953562f285e90791534e72a85c31cad53462f385e909e60f9aa67c5c70b923c02153c2a7044a1bd2a66c2dd1bf152ce01794b2a99739ec6f982cb1d71532609d9288a98f102c06a8439096d5316476923d0661530e72e816302ea52d471d8df300b64942a60ce630bde3abaa5ac163296952fe0fd8288a97b3c143768ea2a69f1c54386934ea97708740ed54b98e6e17bc16747958f6615c43ca54b79c8a38f41658dd89c2b3bec78384e11c2952d671d817502f237cc6d494b381ce020495754b180e201bc32f52d788261bc406d84b48fe71fcc28e4521862e4b5c290527b8fda212c93d54af8cf61a0c14654ad8d7235a2a55c3a9079121964328894a953085c0fd461d8c3618743c454a781a649baa52c2bf046a0cfaa51ce271b2e05940af8de129435164723549fa27a3dac0b2906ca93b04f4928549b8eae520aa4cd00521c606948d75497897e150aa4ac6fb07321e42a49d25f00ea19643c8536f883a125c9b754918eba0c0a37ec2af0df71bf433d86faa91f1ac425386f2a91b177c467548b8e764aeaa44c1a51ff1521e0998112a90b1b9c22b548386ee1efaa40c7610f8151fe08490e2a74f0ddc9d3547d8d7209a2a3dc36127954a062f392808ff31fe441654798da64a3a9dbc75d276d490e1e6840f248551de10f81dea8eb0ad43f754738c7a1e3aa38c87708ad51be114832ea5bb125496e546d827a14d2524ca491a9951ae32c805700e90fa625a864307d151a607780f128cd4ac606c92b0a8cf1e043bd8726a8cb03aca2c41cf8596073aa31c11528c303c40778726a8bf01fc064926f0142507420e86e3287d517636e8288a85704dca15444981be03f2220c4490d021102a2dc2bf046a0d12a2cc1390201515e30681e6a4ff0f241e286b724fd515640c81e4a8a7009406087e4a8a317dc21b83c68c2f185c27b83e6a89f1a0c34a8444a89b04fc06592daa8971ab4330544990e2202223ec2cb09a62cb223bc47708f9511e36c87c4a88b000c0f2544388120fa2a20c67b0d121112a1fc6bf276150f60a0853aa8771d9c36e81f90c410c1e219843b0d2d0bfe183871905fd50e609480df09c2042aa1bc01500e950d621c80d500360282a19d2f10fe950c60798726a85f087c00e80eb285b17ec0ed542b89f2044aa14c5fd0791509e04080a0a84b03ac081542385ba06fc0f454218752238c31e83c8a83f17e41e4541d80fe0324058541b8e461c5418254198106035405054178436076a9fdc42327f54b6e01992da89230ff42e280c509212cc62fe83cc891f1cd439b872b16611226244804d091d50561fe8f04a8273be4746860d1e155046178811691c7100c471540f837e073aa06c25503b1502e6f982cd1cf5303e3d182bb181d502609e9288a80f08b41a15405828214d403681bca8070d849e8822d0e220d1254bca970519500606880a6a7ff04cc08b53fd84624b7a9fdc6db0d2d4fe60408152a7ef021c0a953f58192029a9f9c1991ff54fc63418344a7df03ec16853ed85760c0a9f5c36127cd4fa61c18231257a1c641a353e785760dcc1a053e584620d1a9f1c5dd0e6a234a9f0cb4d1a8e073456853df81ea131400d8152a7070e0c9c14b058182124c582809ca7bb03b408953db856a0ba21c0c76307021efa9ecc68b068d4f5e35e87aca7ab0d3459753d380d204029e8c6bd279f0d943d653bf8e724efa9e6c34d06654efe9df8b2ea7970aec1b9833ea79303ec5b253c78db61d941f0861ea78b0aec1b9933ea787105433253c1839a1cdc2f953bf8e6a2d529dec2b511a54eee33b8336a70f0d7c43e538586ee0d849c293870f594ee63b19230a76f0c7c39d878ca76b1d1446953b384560a329d8c22b0d2d4ebe0e682cea75b1b841c187c4a7570ee42fa488186761c9a418c83111014ea624a841d26df1b6c9b753a78eae1f029d2c07f00454e8e1ba8299073d4e86367925c89cf042428a84e6a72f0ae49cb539f826204429cec7650c411d4e2ef875311a535de3e587d51aed4e6e1b58c149a9f353c3ea87c71aa5353e6bb87cb1a9d4e66114835325dd4ba615c92e8982330446015397856a2c1a96ac10925a94e5634a8268a72704243aa92d4a7230ae4198538f826e045a608c7d518214e369c68b63069a304a9c6c35b06aa2c1a9c5c8390e0d4e26035806f03794e1e33d868311954e1638487110f7e1a2c19f53838dc208c44655381a7020d6c1ab8ae0a7032d8c1ae8a78a6ff01a425b537d82920cc29bdc33902a94486890818d20594de609981108997132c46953778d7218229bac6b7079121f6116833e891b21f42465373810649ba9b8c13f00e94d963ac9364a6df0f8423a536d875a0f129b5c75f0db21ef29b4c375267d4d9e39c88d2a6cb18f49b1c6dd0c3d4d860e281d6a6bf0ea41f1535d911a1fda9adc6d90ebe188c30f9359843219929abc37d25fd4d563718474a6a70eec42d8054a6a31cfc3d5534f880e10243c446038ca6180a1e1c6b7078635a29a6c73b1cf24d2e20a878ca69303b49a3c13502214d1600f83e4a5fb089432f48b9844a))) (q (q (ReplayFast.packedGroup 6 0x442c21885d102ea435a931c67b0d16099221bc1951f9910c6075910707ea443c1f8910907da10c421b85f7079910c63d895aa81d703ac21890c3116205b479d48b18872559240bc0d52b2d185e11188b089df036406790d7030e3f32218c4ef207210c4ab24463811e023434b443187da0ea40758e091c1652748858401221e514423180e7008600cc21886168cab4434320c1951f9a119499446178d2e0234011823502a1180606c84b689df13bc0bf8f3a88c7185423183e48bff1bc447344ef81d60204244c0d52aa503aeab283a907da44241fe910b07fe443ca0f86171c16382407584f7207103ae1f694ab0bda13bc21e8427075244241fe910b07fe443ca0f80eb21d2010c029817521ae050413692632a521954320822321da43ec29e83e521e206fc16585ab0896074c40b86ed091113be1d483ed22120ff488583ff221e507c30b8e0b1c1213bc27bc13d266d13beae58f3a8913220c24440eb875203ac88483ff2852443a075d5c71e760ea4021803307da382c70485ff2aca10c4a5594290c02443c200910b09ee54fc9af925309de1c9c0e295c9004603acae5c17f207157267058e092b923f3404495caab93382470580a92b920234ae5c6dd0d2d57261198090aa7f0ea4a14910f0802442ca9f910d07da13dca558601008600cc7058e0908c6119493f8fcd0386572c011808d2b91572e7058e0901ea57260d090c28bff10dc2ff83c6ab8f0ea41f683c5285210e488783ff221157163588696ab87539c1684c0b8266302a175c2b905d64c6c19755c187ee133c214886590ca0eeaadfc7611ced56f633b867110ee4bc422b86e70c1d09c6358841d04e224c2addc73b265956d638787170f1922fe283875b117e1412647c40507c90a3e1478c8f0b1633fa147c5910b0e326a143c28f0d160a1a5c2cb850b362ea2ad5d5b52b56554466055b986f20c0aadbc6e106fa08c41468397119540b681684e1205156d6ad595a09aa31f346a855b38dc611e2aced59d087d56c615d8373270d4dd69ba8444ab435544ad055ab8aba56aa911c2bb06e6488aad7c5e90bca01c41e455ad81964ca2ad5c5632b554c0e1519302ab57554466555a98e220c0aad3c0d12b4b020493755a39f3a05fc85355518a965542ad0c5691a49567e35882230de24b6c21f5223863e0c0a910d02d2446113c910559d8d7e49bc22044e587a218a427255518aae154466b444d87ee0e9c2269550ab374b64accc8950a450eae1e29565075611d2acbc439014550c61f1953b07cd03d607a9430ab2b02d47ba5593849e1a5aab0c44d2ac156460df81e4ab1f0c1c050558d880e01d2ac5c3d508965072a74d4e9149156264388054ab0f1dc4291558588d2033c058558385960c62ac0c465016109b620a957c84c7098c341826caaff08ac46a5449821651241eb557d82821c7aabdc01724dd2196432851caaf3050c3c38328aaef186c0fd5575880a11841f15573881e0f22ab8c40907cd55be0eb94ad03b555b60a187872ad7105429c556981a20282ab3c0d124dd55961d484030789558e9dc86e125fe52a4144556187e20f4aaafc22500e955762d085a30dbe1d8c3df555b8c9a1ab437a5559a8c2044aaabc40707c5555603f80c90141554e21c80a0aaa3138c1e9554f81ca044aaa6c21f24ed552e11283a2aa93020446a55478016004403a55458012003c03a554380d201b429e554187560f1a309c5731166184aa9fc41108c213cc1f1553d844a1982a9dc6db0c4113de1d483c509ee238c1f18759092a14caa9cc4f524e154de208813709ea14d2a14c40f2851235e10988d6a9eb01ac03980a300360f129aac3a70c1a0f52215c07908560272938c13727b9379e064926e8e3f00b406880748abf0fbc1d383d307762164436455b883a4d522a3c59d24e115062a085471bce156c2af8c288a831c7c2a3427d8a8215a42ab856b185109c6138827d0d2d092610194f4848309043368248aa6b17ec9465533826e13d40895531903e07a2a97c46d1cd954b6076929aa49b01b4926552b83fe06fc0e95529844a0874302552788e24ca2a92c4b509621ac42235259880611c49af48b181b649620b0c8b11e3a058479353cf8d7a1c349e7552389c23862a90c087255d547e76d81611c75542e347950aaa3b00fc020941a9bbf376c7318ea7059a377aa8dc0b71b95542e135941704d1336e3178cdaa9eb0b641894c698bce542ca7a83b918d231963138c64aa1718c43148c6307723392750d50b1dea0fdc782420b84163a8473d540f859a503aa8cc12d024a37c2a8bc5e5251954569178df2aa2700c4016826aa82f17942f59416aa2310341e4550f85ba2bba6edd50f1bc60b1c6ed550f85920b2c733420b8416081472f550d805600a4737550b87fe0fec7775509aa1205cc0b08dd6aa13378c0ae8e28aa0f02f40628da0aa0b009c0158deaaa07003c02c80a0aa0353ac1324e7d9cfa3a8c1008e909cfb083c1028e7ca9a3101ca6845b58b6a395c72c85af1ca916d62da8f010b663c0a2dac5c50b6a3c1aa7fce5102ba38c2a7ecded09c23752a7dc6e525f953e60b18e36a9ef04e494454f58bca179c67594f399be189c67354f1986630bc3148c2c96bb2d543148b5ca9df02d496c54eda4a2016ca5954eb8bca17aca5d4d4da9d235143188d4ca9d318a43178d46a9cf) (ReplayFast.packedGroup 6 0x2cfc5a8858916414b2636b92c8813b01e405a809caaef1b5cabb564f8812141ab26c01b2ae509c613884a0ac971cfc30456498e1a1eb2b23d4e7295519d633a8572a77b1ac424b93bcac8b125cb21c41d088559060be8f42a8eb1d24a3a563f8db2187a9d8c6bd279e4ec2b1ec40d079958ee39f86b50c1158e601980310c1158de08784c301ed4ed62ef93b4ac37379c23c5613888a584c22347338e661e5c381c4bb2c3519d633a8703065d0ef62f783bcac6b03ec4a0563387f2566ab18cad90c4e2b7ab17c7590c3d58b6312943aac5701040218622ac531b1431787450c21589e994828cac13053cb04561b8bbe586ab12c81f000d588e2948144ac331cb4b0c562187921102b0fc1f90601577ea1d95df24515876038806f0cc9579611595e72bca4a5c132561b8ea2234ab0cc5df0e8a1fdab0bc79d113a228c46992f70cea0cdab0ac3d108b64d7a32ec031005a098a1c2c6e1070a1972b08c3ad2c21584e25183c8ac23103c1e2560f892a4ef620e84448d571d249de424581361aac1225199a332449c0ce90d2a1c343840d39002a3473fe486b81a7234d10de8d184372219468e0c8818d203d19a633491a321aa069c7fb46698cd244040ca8fcaac1b44a48d1819d21a9582e8189069034e3ecab04c4bd0b16106c2a1560784620d0a6bacd752c0b357c3148d6aac0718c46b74435886a10f434b560187064f9241dc83b05d157fe3ad8508abfb1fbc45455fb81a6029aafbc67b0d1210fa83ed5f702ea41f2afcc7590c414ace00d92b291070154441848aa0fb57dc0b491269e5341f426891e291d323a40ba81791e5157de822816320b157d606a95a4abe7189c6b954518512514414355f1826e044aa2ec1f928b957be3178d5cabdb03d40a955eb8ace57a62a88c4eabcf09a4aaa8286abcb09a4aaa93b287670ecc26255e385124b34148488d857e553c1a347f78f3612f42b946138eaa177c1e886130fee0b9444684eaabc3020405255df844a102433255dd8556576e35986f8abb30dac5c955d78572053c25f8ec527214bb62cc92ecabab30cc04d8abaaba7179c4f092aea4cb12a493255d1845a0992a2dd54f28b5573e3578e770e121eb2ae6c6af0d7a2ae2abcc7570f7d55de11586b30d2d553e00c801d02a554fe3d887af0cf654de38487beaa17026c1ab8f6aa5cb1af411692e4955f12b455754ab856e0d349be546f856e0d2ca37546b8e6e21544298dd1106a17cc3b982ce99b718c466d46138bbe184a290c12f0a414fee32b946aa3fb179c9fd48dd8bbe2372277c03309dd21961fc8864892304b4248445b8b16116a273c75509cd08de3d182368763010c1d847018b1a1c028fdd1fd23f54cc603893308cdb0ae4336548d824654fa605c03f18154d561fd9354885702ec215540f83fe503a153c6b3054d5136112944ca8af0814a2b41cf8412073aa10c40f28414e8e1af93a29aef1f5c6bb44f3843e13ca2ffc4130bfd50b610f942ca88f04c4aa7541f8b9654daa08c2252af1503610c9576a74319f4a85535f8d9a52329a8c40f283d4bbe10d940ca54b04d4a0852538b2a4e82453c75d114d041609c81049bcf01fc6f3501982724942467c4032955232e20694d48d531d7ca2346a788064d7a2acc67f0ab11a86201925288d700c4235466d84520db41974669831a064480c46678d321a846678667156a1aa49a88cd68ccf4a9466b869d19a6573466c86d30cce2f74116835f06ee232a333c66710aa4a9466b869d19a6573466c86d30cda0d54ae7832f06d21efc3b192ef1711199e9528cd70d3a334c3508ccf0d320aacae68cd90da61bd431d8cd10d4e30ac2508c770c4a19a433392f1119e4b8c65a55cf856e2caaae6d2a519ae1a7466986a1199e1a643e395cca54b1a849528cce8d431a8466b86990d4a2ad41b287b0ab9b33543268df6ab971d9c31155c9882a14f2985c2212615571e10d81d6ab83088c332451f8b72570228dc51b00a2147aacbc3fd018e1f92aa9c0d5014d552e2088538aa7f1384071810aaa531b8ca0e54518dc64ca2a1bc03702461fc296bc2050bde07460df81d0a20b033c234932896631a0423d46558a4e141a320c40f166113ce2fe81da89df129c257943707890fa606995a481d713bc075910507ee44241fc910b07d2174486b85cb221a033c21b44ef81d644141fb910907f2442c1f485d121ae172c88684ef21860fbc320910687d30fa427790c301d644141fc910b07de441c1fb910907da14f42998069028213cc32a90d687d303ac88283ef220e0fe488583fb221e0fdc88483ed28a24b5c034852d07d14b5e075910507f6443c1fc910b28a21e1c1fb910925ae0e8ca32c0d903795146075910507de441c1fb910908c211948868fcd28a2065486b545181d644141fb910901b20fe488592b1828206f2705c141256113be075910507f2442c1fd910f1c1638240b4903909de51443c0877b28c951461f680eb220a0fe48858169207204f4a28853c9a4b349c3e38d2489df03ac88283fb221e0fbc88383f9221605a481c813d09de00bc93b82232a955146075910507f2442c1fb9529221113be075910507ee13bc884535b82ca3cea218d35b0cb503aea2890c301d6441c1f8910907e6442c21895298ba2058c86b545181d6441c1f9910b28a2527481c545181d6441c1f8910907e6)) (q (ReplayFast.packedGroup 6 0x1abc396874905721e74429883517aa2fac2ee88d3097a531458f4beb96822fac591536385721e7498388d3097a159c58853078bba2d042a68b14a5e71b3c2c787b6a5cb591c5eac72d05722f526f2c2291bca20e292acee1074548de115828a9dcb0d2c9f74ee180d601a41944de58fd6091212bc6b12cf5092e12582570d2d3546115865d0d661b5cb3d8df704ca24d410f8aae9a8f129c37d43dd8c8a1d9436883dd0c3d34962cb93a89a3b1a4c14645f3845a51f2273c2a70be6139a64ec30f27b50a9e15383751a3a0a9c1b4872d06fa301c15c8c9d16a1348637193b09a3b0a9c1ba8749054e0da43968d1d05723274b428b3e9a3b15445f84c9d861e0d3407d964705a12f561878ba581f60d341684b21869a2d3a579c01117a903be077811895a31acc37a4a878da24952463c587118d0c46080806f03b50a9e2f9876d06222b4464e8ba9270a2eac3e68ba706c20a9c95d9261150e1c445798b2117493276b4c8ad186222b449c295a099231b849794bd580b604025ccc221250d2b461888ac506c24b945688b51056a0c3c1888ac506c21cb456a968b01f60d5c6f282d11bc220cca3a84bd1a4d2ce634187ac95a30c445628361294a5a2c3e692e524c2077456886af246d2b465a68ad12492351a590c0fb260d2b16aa88d2492b3353c6a88d5492af04fc0de43118be60c44273c55117310c462a895a109ce0c442f2873f12ae4984562834927a20ae43968959061e03ec168883324760daca55495985721d241b58958958b1e7c3b09425167e055407d836b0292412a4abc9571a4d2ab66b4956526c526fe2b688c6862315444df89570622139c3b68d271a3a4bfc318865b02aa0dac0a4916e937f0c446904957862217cc4ab87cd174d255e18884e72b421cb415c87cd12ae1cfc93093d106922b445a68839061e03ecae149578f9a139c1b683112b42351c4ab83652cb21a8c5a649578622139c1b687cd169a0c3c1a680fb23d25324849483986a219b23fbc2992bc90c46ad086af062239dc19bc7090f550c464ab85f32b42139c39683112b424cbc27387430e5a1fdc273836d0eda17ccad082a7066e1abc4df830f05461b5c6fb84a10df251dc41c84a5097a54f468e8ac5039a470a4dfc7430f661abc39693eb155926f631486a52ca525663b685330f3a1cb459c8a77097614541148ee0854f0d94155839f073604fc194821d24c60a9a19bd2ff066e255e2a88d26866f568427385f30e5a0cdc188cb99097a0c4231ac2ab0c690c46579895712b21b94b3a932f06920d945d28311150d0cde19b95a090731d0cad086af0dca139c3968bd517d626f44df8838955b0db415c965116425a1c59f4839993a20e45564c01803a05425f5c36d05721624b434bd589ce0ae43a1879d0e5a2cfc68e830f0bba0d34445c0fb0fde5a2219bc6af0da20a8c37c84e70e864bfc3968337092e1fdeb4287078ace311219bc36d0572169464f8ee5066e12f459f8c910ce30d34a62433786da0ae43ce870711a64bdc47787b70ce21b3c19b814f1921139e5ea92ff18025a7460192e317d6595c97584bb0bbe17cc5b887490e5a15b42738bf11116221c97887f705c258a2b2bd5a10be62dc45ea92e317d614543b685330f665a0418780fb2cad5a76ad08bd51cee5a0e384965aacab0dc45b84bd58be62dc46038371180e5a0c60385f316e21d2458182b517e22f5460086cb2c3223b45ffc58d0f6d2f565f885f316e22c0c15a87490e5a0a8c2a68bcb0da249542508bff17aa1774b2a9252ad371c2495d56998be6153c5cc56978d5a37da309c6cd0c254b4e24b92d2ad1b5a346025695aaaa099ab49c28704324d0a92ac6ad24a95a4620984b09a9f1db43e98d4e9d570e4c755568fa4da0a22b46c7c7180d5a2e999810305820d02b44c83305a15a1e25e86cf0f6e23b433a83490f615a162c688c786d60ae43ce84bd029e585c2a186738cee19cc76288c6ac2f0dac15c814f2c2d5a0e3e68c02ad032c0c9c28b50a60f0d04a529333260d17ce2a885f2acff04e40de4efd9dfa28a2ab4c0812ad159f61b09368acef03ec15b9653839a4f0492d82d28be717cc9dc9652accb159c5e554c58d9e05241b78595298a1edaa73c2b70452073419a94e705a54fae15184a08be759dc2f695a1167e03ec2f98bf128f64facad88361046a4ccc562930783ba347e0e6835720d917cead08d210d5e2cfc07d96770e5a0d342f98ac506ca3484b3a95a08be70adc11486a5039a0b4c41b8dd1104e17ccb328a290c4a347c1499306acf70a8c96756798d96493ab3bd5a1265e34729d5c6bd0f6120e61a583108d471a9431946958d2a0a3231ac6a3275617c40e5862524c61bd2319c2b7069651bc0e6946a86230adc11487430f32177435281cd0fea1c1c6e8882710724f045148247059e18d431980bf0622489ab3ac6af0f6159ce19a9671a47622a2b37c1952035495631d86f49dc33b8492a566d8ec61efc3e086df0b4159ae1518286acd31a2c1345667853209a4a0e93b2accb18a49e04d458c62351293dc20d24f5598e115829928b9598606580b0acbf1d8c1bd8e76acbb554cafd86f8acb71abc3d556598f9a2b4267bc59319ed595e8fa94c9214919d63ce923d0ce9586e24b961b277959563fb88ec993f327c2ca858d1921327e693858b193d594e3e68d26aca3) (q (ReplayFast.packedGroup 6 0x4d9e25e9366ad4b179c2f28660ad470d4c3364d238456348ab50c21f03b108d615f8235068d5a7e945809ead3b40e40c68fb8ad33406c8d2818d220558fe80a818d21f552160e691c6a5471b3495152f58e7203ec1694d238dc24bd266accd50aa2348a953c081004523161b293aa90e70dbcb1f46798d9a0f442ef8679118a4a9c439948526bd5a5684d84d7240d139636684e4ad172ee44df8c12ad1318a49af5687897e053c2a15685937e0d4c546568188120f92b31cbbb137e30522bfc57f193559661bd92feacaf2f740e58b88aca3091c05f8242ac8f146427356458f9a33b28f0c23b23c158fe2ca87b6ac7315a42b58c32918f1d544634ec58f320ae4762929cac2b1d44b0a562982920cd2b0fc37d1ced582638887092c3d556e35892c89abf1f346af54f399ba33ac3148ce499b7336ca7952fb8c5e189c6b14117822e04dc5fac07100de197c3c84be197ea15445f04c4d880e0f9a301c6ad0c9a556c62686030de64bec3c5555f8826557aaf2c31f0eba1e32ae6c14100ea101c2088476ab87104c97e55a1822e04443ad9460ab3f1abcab2c73b0f551e163c284f10e4d554612c83e8aa6f0b041a3547d9eb605fc82d53d3802e4f4aa3cc35724d551d636b822b053a5a541454d6b8d6235aa3bcc4db0ef151ae95588d70c414b263d192c8877b0fec1de488d846a2232979c74d25e551361bc9662a7d71ac4b2245f18e6a17c29e0c6a527814f5601e944c838b0714a5d476b85321daa9ddc06b0cc949ae35293c1039a49aa99ec6b10de94b963148d60a51f4cf49e84915922a41a40bf8f66a3e719ec94749bf8ace26fc8f992e5162126fe9dd872d0e9226fc97553bba3e6072caf553918a9e1594624537d8f821f0c384867b0f594d8e35886d3094e2b6c99686f9071254da99ac75f2c7d47ce8f992e586d64b92983c4a7088a1104a20841f2ae6523a91fc6e91d2547ce2b48551168e37942a881cb16913a3e25085a09bcb48c4384932c9ad7129c37c4d258d621bccacf86f89a43159c2a88b10996f159c58d4c7b86962ba263cc55119f92ffe2a88d4297d7129c5eac6d32bb92d56317862916a92c7e35a9638963b1fac91a4aab85720dac9be4007914a001a543c59928f124463b2946a8e5348f495b8728921b1b5423c47f98ff20a52394d3bb0a8518d615586b3261d16163448446854f1e7c69041cb83961f1c3e78585054e335a2c2c1cb0f8e1f341b6832b0c6a34ec0a6855518d616149c693908b0b1f1c3e6874925ee161447a8d150b1232a46928d6b0d962ffa31ac257039609f2198c6b30c69072e19887cd0e524f540e587cd06621ca456d834d162e15345a148ab86a20d3453c4729839659d2198c7cd0f9e072c19882a72cea334a198c8ab03961f3419895cd0f6118d6155826324c61ca2198c331121a0db4a55433191561f341b68749057218d45398b2f16520aac0a682e7066248fc58e463583962b6c45592610f9a0db43a482b90f3a1cb49838beb10aa214c6e888d3097a498453a8b1116822d0c35e8634915719b40e5926105722b6c45593eb122230b42aa8cc2922319b4486c853106a2f52455c8ab161a155459448ab8cda4d8c429476b84560992394c26528325772337d2bb19a5072e3e781ca8cd71b8c9d946678b2633f22c2d2f711ea215c3f484bf0b0a1edc33785428c6745ac3ba915284af129c12b46058dae0a2a0e5c1cb163e1f1c66b86050f9a33b458f81cb06921d2415c8abd05561acc98794c518fd18160e5832b092308e41b342e98c5e4d7a173c6af261d072e3e681cb0e521cac397932f0f561abc5aa41cb963e1f3c1b281cb16560db455a86670c65072e3e68b1f03962cbc3e68b1f06920ae455c866d27d63aaa0e5c66b0f9a2c7c1a4836d0e920ae43578a87061e072c559890d12220534198885325ee20d441e88ab11ea0b3c173858903fe2aac24e930f1d1e0e241c983970c4a47cc8cf84910ef1072e3a48b1f0cd62a1c18786af09721e7c1a4836d0f661db415c832b05aa19b442992f727d620d441e88ab11ea0b3c17481cb020e51d425f858918f2179439f86050c124cb4312863b0c9e55943bc83c50a22007c01082c30e4e1dac283856d0b2e1edc3658c7a98f30ae41a4866d27d61abc58f8c79196e4c3c2cb8293072e4cd46f28c2ca8eb4cbc6614a878d5e0d241b68a73165219b425f92f7164e23d458e930f0b2e0a4c1cb93351bca2c32335cb1f0f9e2a1c595874906920ae41b6866b0f9e2c7c55a86338c664ed69978cce950f1f3458f8a87165e1d241a482b906da19ac3e68b1f157218cc755d32f19b92a1e35793a906920ae41b687490cea23b458f8b1d150e16249978c78950f0c3c3a4834905720db43358b1f0f3a2acc336863310a6330c46993b51d562a1c6624b1d963a16245944eab87123aaa63ccb1f06920ae45558c7927d619b2a35c3e10a1d4fae0e686a528d52c7e58f87cf054d4b4e36a92d2a7631abc6fb4b1fa7622c7c2a887c70f9a34ea9d8cb1f06921f1c1b6832b06ce0aac359930f17d6214c42b88350fd22f545a3960916492c7e1a48365163e4ec22c4c6cf0b121eda9d8d3b110a620d45ea87cd27b715445a153b186da4e44336814d0f9a2b2258fc6af163e4ea624e967a963f0d2458f53638e5a1d2441a8bd526c52c7e1b68b1f17d705249c84b1fa65e) (ReplayFast.packedGroup 6 0xcfc13297031c2e39cc2e18e74ae073b4c2e18eccad0b2b9c54f9685157d5c062f385e5044a09ac330807106515bde1a8835d183509ae13596e18e1a19f43d552b98d0a19f495c54eda78259c4a3754c3aa8a49ba9e5c4151cd54d2e11296d49cd7088cb524ad98bca179ca618ad8865b17942f596e084d739ac1358225065a19f418f96d52cf54c4e342867d07261be2135ce6b26960cb413593cb26265c0476d53cb9cd64d2c196868f29da4c4c76d93cb18bd53b6735832d0d1e19f415593132a0109ae735832d04d64c4e342867d262509ae735934b065a1a3c39185e51db653ac73d826b29da0d1494f8e1798be5bdc5b54c5f98be385a94fc68f0cfa4a7a62fc35906a62c2a135d34b1cd653ac73d8edb0d1e19f46d4826b047e2ba453e93cb18bd5c06a75940b16d55bfe9158920adfb2dac2ab8b48adf737d46d8818d1c35547671e8e45058e3922735c32d05460de4b7d951d065a1c543918303060204cc34285e50cfa179c37c86f50826036410c93fb0cc137a67358ead059637a2b7dc32d2df30de498456f588720f1ab76c5e70bd213e41f356eb9cbe17bc74355f394a618a4533534b8c4a0cb4342867d26961bd2a70c3591d51530e573862915bd4d2e151832c9d471c54391830304e6506a52dd4e11c790cb63868a5b065a1894b764a97abe6359a196c32d0e2a1c8c2f285eb1d462a5c9a593cf03ba5baa9a5c32d152e3a8c38a87230bca4d2c1818301251a48bca65534ba69629ac54b837318365bd41c594c2adeb2a5c751834d1db55456b7b8ae90696399a751cea3152f0cb454b4ea3865a547438a87232df23a8c1cb83891cba0c0cb7a95149d4717acb7d93cf0bca077473d8a7d0d0a1a3c751823b1b520de46f3828cadf74d2c5b556f9a69622dc5b5564980fe4aba45bc67d2c910cb69a58a5b0bca19f42f3870d063e196c6b8832d16d61eb49e78a7d29d639ec3868393297a3a8c11d8da9265a554a196ca5b063e35c42f385e50cb64d2c38a8723065a0e541c38e5d116e5be49e78a6b29695be6a758e7b0bca19f438687ab2ded0cb62f385e5063e196c52d8d7129d639ec9a5868f0cfa1c349e58edb28160cb43d696f79ace0734574432d9db61a3c33e93cf04ca09ac5368c1b071a52cc775832d1c755bc62f285e72ded5bb66db8d70a6975bc4b768a978e2a1c8c9a58a96ade35bc43868db6adef2d6c3138b60adeb17ac2f4815d02e238ec6d4808101da00b401156f3869205cca8f949d1be55bc652d87d30aae3502b76ca5b0bca179c18f865b1ae25324b7656ef8292055471d56ed9be61f4cb6956eba99648bcadc56e98fa633cab73cddd09a63a5ab72c06d00d6197ab40c5e70bd25a02b18c65b0e2a1c34a904d718bce35c2af7c5e50bce58c26b8d5ef0c62189c6b855ef8bca179caf78d64adc717942f582532dc3086c0ec56df839a2b8a167c2b70e6e08a40e68a29263a0b3ab6ec68d0bca19f42f4840b2db711141e556a18bce179432d87150e1a0e8ca90c78d082a0aa252dc3790bce179452d865b063e1c54391934b0601296e52d85e51ac229742f38d6d2a420c7c6758629298554861bc8a5b0bca35845308a5d0bce35b438a87230e1a0c0c6db8ceb0c52397477581930312374c71d93a181da548254bc3790601296e2f28d6114c229742f38d6d0e2a1c8c38681b12db64e841c5839706060c04099934b0f1633ac31494db1d72296c0f786850d1e2a5a52fc0cb0519296e1cb85e71ada17946b086291d46083452d8a5f07da104478280c7244e049c6f994470a4a4b1a9a5c7150bca179c386865b04324d2a9d0c1b12db61a3c9e58c152dba4e84b50534ba696197a9d0d4d916ca4e840828ddead4318942f28d610bd62b8cb5086a516ca1cdc6ef82b7069603e4b2956dd83625b6cb6e8ceb0e2a1c343c556dd8d1e4f2c60a85e51ac2179c6b6867d0e1a1db4314865b1db61eb41aa8d78adb717946b085e71ada1a3c33e831f0cb633aca758b650c5239ec72e81cd072a0e641328ae2ad975b2c66a53c9a79233bab6cd24912415b5e5338a6b0faa28c2b6ac4132d495b4e5b480fb19e55816b028ceb0fae4bec6b756058faa1f64b0256d196d22d6c3148b608d171a0c34586f4ad9f2dac3e98b68ac8b1f1c3e48cea9c7f59146784d778dae38fa4accd4f12b233543e88cea92b31f3c4ac4d4f9aee5b2c6a787d91af135de66a8d771af55b363e784e70f8e335ab65c4e719b14c36208930cad93101403a56c789ce3352598c67b16615b163e796c4a493018c030802f0062019c4a09311249227bab62c4e713a9465683d81752329196632b865900e95b0e384870f2d6d5b0636f841d08fd1b6636c875f2c555afe02d805f0a715af6203841108e95aee2cd92e6ad73190cb17554d80625532b5bc03f0086143a4e1c9c51386008a47cc8f90f21594614c8266ab1b1afc96e548585ba07a29cfc0e5273d4c96021958c9cd30834734529d86ae521269cc13527b917d6476923d11de20d447888271ba21a9411482b706961cdc0e693c1253a090c167965105a617d41fd820f264933ae67585511a715ad60798152ad67166c97556b186ca2b6a445c79b097a1ce4445436386c61ec2b57c5990f814ba61b592e8ad5b061c81356ab8f963352b54c40507cd5a9e1be9308a5471d4495155cb8e961eda0fbc1f72b95))))) (q (q (q (ReplayFast.packedGroup 6 0x76409e8ddf15f1136e135870d0cfa1eb45e085e7176e17945d881e3177e18a426d811705562a341ac8af8822f09ac5df87d3177503f62f285e701fa045c6ae8389054623dc45b47319d5a1dcc3984d5d822e078c1518d418e2a17942f3870d2a421e2a52ac5e70bd608540fd4a47948e391208bd6e1022e5bf24a1cdf9033236d208bc94314aa045c1ba8c5f82962ff24a1c26b11ee250a52ac68f0d0a24d40f1826b0bce17ac62f922f14aa0a2c0fd884700de494447b8e3a94ab34dc716828314a934de01785eb0bd2021c073802298f7078c13586850d1e179c145926d108e23dca654c5f822e078c13587150d0a1a3c2f3870d18be49b4a6c828906ea23dc3c58eb9061e306262fc0fd03c637a49bd94e2822f5b8408b8e6092871a143478289108e3baa08bc26b06565b8407e836712861a3c342893503c61c5439087230bca19f42f3870d18be1e343c5852f0a4e5024a6c884702aa197c08b80f72ca20a2c032964898bf09ac4a188f7065617942f3865b2ddd250e342867d0dea35aca6c884728e924fe1878cea91ef078c38a867d0e1a18946fb878b25c922de32d8eea908f179c2f587ff843207ea07ec70d0cfa23dc45b8ebd0f5a547c63d8d371c1209ac5858d5d1d2a03f40618e49026604440768c5f1c5103f60f18ea718f634dc7048d5d1d2a08345b585e516b62c2c38a870d01fa20bc14b86e50c4e3b6c37696cf0fae5a84766878d0ba22d4207ec1e31d4e357474a820d04d64e7c6f18127128624fc2f288470ffe35043f883191db60fb43b689bf2d4a03f403780dd022135762f28b5b03c60e4415196a1286e2d926a0c93f16b618ac3f84d3798f6078c753826b0e2a17942f385eb0e1a0b7474181fb04323b6c3c596d098f7078c13585e70bd631ec74181fb050649b40378dc31bbe34dc704819924a238a269bc0e5022131ee0f18ea7061e09ac2f285eb05ba382463d811100de04c40ed8dda98f7078c75387150bca17ac38680e501da376c71494d903b63b6c039860d1d925bb43c78d41029e306245bc723116e4da45b0cb6116d60d545854c5f829e2d225b0c35b069a306a56fcc5f183631ec5b54a5b9bfe38643068e0e94ab38846fa82dd1c49291ea668e4091ef179c45b8d7311ee291c2f38adf0bca35742f581dd1d522d82523c5e703c63a9c391936917c2294c52a826b0d0a1a3c33e85eb0bd20a64132826924da3a0c14582dd00fe382401180ed1c52053c69b48f78bce1c8c9b4835517c11cc67568eeb0eea39ac20a8ee289b73a9c76d87751cd6105476941e38e62078c26d8edb148e23dc1cc96f31cb923de0f184db0e623b6c386867d0f5a1a3c39185e529d639ec13293691c2d136e52d88f70e461cc4347838d067e0a4c386867d0f5a0c2c2f2941709b64ae46b08c1516ca0a641a782cf15c523de52d870d0cfa1cc43d6826b1ce2078c342868f0bca17ac37a92e52d0a0c94ae181db16ca3054132834f11ee399a52dc70d0cfa1cc43d68a47028609ac738868f0bca17ac6b88a5b064a076cae1931104ca317c3748e94a6235bc42f585e503b61c3433e87ad14b60a6415095ef18be399c37381cd1d9a1044988568594b635e2ae1c6850d1e1c8c9b4837507260a22523ca470e62547e3919368948f078c38687150f124ae4972826b148e3bd4a6a951580e201cc1944a47a9d6291aa69ccf52dd233ba523c1e30e1a1c543c492b925ca3c2c347867d0e62291c09d94d304ca0e64928951f1cb9534ea69873184d639c4342868f07261cc2a69c70d0e2a078c3c492b925ca09ac33e87ad1db65bdcb428ae8a573078c95c54378c4e3b6aa05d40b1ded4c4e9898e52a5cb35c42f285e719d64b946b65415a82a10041ff8f00a82b5054785540b9e0a183474553139c82183472e4e7587f610047784e718bce17aca544e619cc233642b48d549cc3158c2ae8cf49aff3bb42f78e70952f36746d184d31b05296e2f285e7152d291e76d940b1be6134c59a48fd89a637ca3edca5b1cb9167eb738e9c83c7179c13585eb044a07ec342868f0b3e078c398c3870511078e2cf970129b217942f381e325fa104c73a87870d1e19f438687ad04ca1cc43ed8e951d9a399c37688f79ac25b7c5b247db8bca385c62f8e731cc21bb46bc47318d1e1c8c19f838f0bb5167e0f197010bca179c97e84131cea1e1c1cc85da89b717945b58c1b053254520f1ce750b565c043c3876d0bce09ac2f5822503f6189433e870d0dca570ca6981e3064e0ac4989970283c709ac38a86850d1a1c842f285e7007e00f402188fd12da291c52a84790a16272450483d11afe3bdc7448dc91df2383c1fe81e30176136ca1b859f11ee1cc43ed55c39cea1a1433e97010df212bc2f3826b0bd608940fd868f0e1a24d41448327070e5c0a73ad5c306d2179473a8d4b0c4a1a3c33e838d070e0dd4a6c8b51180e0994a768ad4ab871a1434785e704d617ac11281fb051239d45d585e51a96189418587230cfa1c341c9829916a21eb419f8ad5056a1cdc6aa8c5f24d5534e2f285e72b8539d6b8087870bce09ac2f5822503f61a1434785e50cfa1c341938e75071a0e1c1c7893505161eb4a6980cf08264fec97e4e758bce09ac2f5822503f61a1434785e5051239d4ae1c2a32b855c0e3d693fa9ceb5c04a6c87870d1e1c8c2f2867d0e1a534c1ca83990f5a) (ReplayFast.packedGroup 6 0x136406591052a4e3bbc77680c728721f9c778820f2ada3bd2002ce87105a383408e8319004e00e44a187e715ea00147774af5818e031418a8e96800b20b44a18e0d1d0e206c4368af5082210142098ef11dda3bd427094570c1a00141eb4af59d0e20b4706811d0632009c01c880512861f9c38a87230e36179c3868af51de253741d88eed1a8250e257ace87105a383408e8319004e00e440289430fce050c6ed84d915ea3bcc2e585349bb7037c08e810b1a830b9476e838d1a823a5a4a1ce0d0bce17a41f68bb7128635cc77a83f51dda0f9423084651de6069c6e34d73844a1e1cb6a494387da1c54391871b0bce1c3477883f329ba250a5dbc5e50bce35cc777482d976e3b74416838d1d2d20b65db8edd105a35060618dda905b3a1c1008bb71dba00e441680271a8237a43f34d418bca179c1f68d711a823bd26f4c1251bb70e3c7284d7387fa3a8477887872a7935761c68edc852f031c3768296976f2edc342868f06d20a226a0d4fb052d2ede1cc83931ca22e8e0b98ec2863317942f581ff040239bc74b96e325de0c646ce4af589b2179c2f484df09c63bc46268eec95b308842f385eb03f609cc17982751dba3834421c1a51b8d18ae01c80371d0e0bcc706431982fa3b0a18ac3991ca107ae7378deb05962bd20f2c22301ae179433e85e70e1a5a9415493fb072e1eb2000c203007217942f58319005e18ac6a08ad91aba35cc72880d702722edc0f58ba3062a38344218849100620640f28001037e4b64737821b25de367405a8dc7007a34dc98680751c623bc4202948d1dd935ce18c8d411aba2b643158203007217942f583171086212440c81e5000206fc96c8e6f017a4bbc6ce41eb863204c401f8d411aba2b64017820301ae2edc5d183150c2e210c77a881903ca07ac0df860d1cde3bb410d96c89abb04ac0908e511c1a0394a2c4d4186320b5416e939f1c1918ae18c830b03c21c542f285e70e1a2b646a08e0d28360b746ae8ef50f162ebc3158bb29abb0c2c18c8d411c1a0b741f685e50bce0aa43788ba29a830fb401787150e1a00fc0988d711dea39ac30b8d5d0f190c6618587150bca179c38694171a820b74706831907da35c477a8e6b05521e343788d5dadda3bbc1f88eec8633505c6a082d91dba35747288d731bd639bc16581272a0a080c01c92d910922b6418c4d73816e09e46e34d7187da39d41fa8d5fadda3bb26aed4171a820b641c88edc9a8337ac09382031cde06fc16581e51032210c1894ba38406505c73781bf03ca20644218ba31ca22edc6a08deb024e0c4a6a0d4171cde2e8c7288bb7040606fc0f28819108648bc706812118f72b6418a4ba39dde03140958e6f037e5434101803903ca206442187e51d422e8c18b4bb7a82e39bc1638bb1872e3b0a56ccad917471db473584150eea3bc25adc07f294d2b663b98ef4951b01fc04f484786d2211a4a1c3b11dd923de10182dd03c9211e3e287318f6a03f226dc0b7018636f2135d6451abe358a0f1c31f1ce10766314862719d5045e4a18185030e36b207ec0fd06d2078c13587310bca03f408b84db11ee0da40f1826b0d0a1a3c33e85e706d62c2c5f08a8d03b20a6413393b32aaa507442392d30c4e30520ecc26b01fa0da426d811706d62a3458585e511ee078c0ec8a9e91ef0dac60644db822e03f41b481e30d1e1c8c2f285eb067e0d7c0ee8ad909b62d6c47b884695b303f41b481e304d61cc226dcba301fa045c347872306d20d1c19f835f03c609ac34285e50bce2b6416d8bb112822514b6884db1c3229549d0828c9763045c07e82d905b62e8c347872306d20d1c2f585e5067e0d7c0ee826b061e299c5348ae7039a37f472f939f2742295463d4ad98bd617940ee81e30bce398c75c96d1039a2b625d1c0fd06d2078c13587150e1a1cc43c54b93807a01041484a8d8d0a1a3c2f3926d282e0a22423ceb929960b6c9178e188e631a1434785e50bce211c14482a32c6107660e688f703b117261728e0489b73ae416c8e9083b3398c73d82d9108e397a08bc26b0bca2ec42e493cf151a1a940ec8117052619f438687ad06920d8426d8af916ea4f041148f088caf1c54386878b0f1a04f432c45c984d61cc45e041d984d6179c5db85e51762078c38a870d0c4a18a43c58bbe822f078c07e836904d61c54342868f0cfa179c38688f7051249b4423878b0dea39ec08b84db178103f613585e501fa2ec40f187150e1a07642e4878b0c4a195c5c993cf06c22a3457c94ed16e92e4e07e826b178203f439848b78fae2eaa398c26b1726153c5d146578e2a1c340f1878b0f1a1054135896d0bca2ec4347867d0bce1eb41d18bc102821cc432b865e8e631a1433e86f901b24fea2e4c1d904d6179407e8bb10d0a1a3c33e870d0b921eb45e081170dea1be4b6a8657843e099454694e115f1172613580fd177e195c08b85c91781195e13580fd177e0764342867d0cae1be226dc26b0bca136c5d846578b922f043ea8bab094e2e0c2b28b928b9309ac2f280fd17624f3c1b08a8d15f21a8c5ba44dba79e2a340e68af883b303f40f1826b03b20e2426d8731177d136e07e81d9072e0e24726826b12d625b40f187150e1a1e2c3c68d410de2088c1588edf11a217245d541d984d625ac4b681e30e2a17942f5870d09b61e2c3c68d410446195c15582b100ea)) (q (ReplayFast.packedGroup 6 0x537c9e78d5f197215a46878d13140218b4314959a9abf35740ba94fc9abb05d46f84cb98e2a1c3465c8789197935362f285e70c6218bc51b4d379a6e4a226a0c1631a810bbe01f82ee9a8305ec7144d37ab5e000252fca5f0001329639b96529947030c05e8d928fe713843f94c7999a61f4c66b4bb1818a546a417c7150e46179c2f581fb05060c0a350cf0b2a463bfa2e4ce7f0b923ab2246c56918f10c267268e3d04ea39040df8dd90e2a1c8434787231bf203dc18482e52aa25154724833f10220b34a07835115d500160028001091a2b6435046f7844a4a1a246c0011762232c2f285e9091a55cc417448dab5e1a143468723007a032c246955514be379c69286f702aa32361af93688def0a647fe86850d1e19f437b8c8d19d6536c1c783950512545c1324c8d8dce52f2246c67d0d1a1232641c7c9175131ee2e18cd4862b0c5466a4bb7826606f25d8cad900012d662f285e704d659145ac8f071e1a1dc40ec8d6e905f374c33e86850de63ff46e6882f1b952e8e3b88cea96b71c5434283910f7d254e782844f1dfd0c662e7831892871c542f285e70e1a129c2e8865b25fa1e32471c5e50bce1bc4154484385e639c23d4c59903791236222848c8f2b1ea472443cb8df2196a002c001000a0f2c2bc84510d43232c42145799c3605b46c543cb80020f2c2bc45ff8bfe1a840b381651b311a866c1816b1bc517fe38a868507161efa23dc2dd12a50f2e05480010d0a1a342f380d108a20f2c35088e308f6165cad781bc8797001400088cb07961a342288685015211e4347867d0e1a297c3d58ffd0bfe536c1cc838f051917fe6568557192d0f2e2f285e90bfe0f2c37bc4511c6a034438a870d02de05a47668def119604e44a18f05081e1bdc3c6879492873c0434286250ee218aca478ffd19d61ba41cb8e9a8bff179c22586a1089e38cc0b781691d9237b409c85ff29a91e5634285e50cfa179c32d8e6b0df11bde1129547268117fe4658ef908a21c54342867d0e1a103c77f81012992005c3c78eb1013e1ddc37b8e98891b17942f483ca88a317942f4840b2de9001605480010d0a1a342f3848d08a217fc040848908f61a8400287150bfe2bd439085e700021a1434680a90102122423d86a10a1e569c9e787950bce000435088cb0bb11e56342868d015211ec6408557191917fe0008579adba53522b8c5710af21e52002c0051e06113c77d45d99c2a176426e84df1c1d176677c84e31c2516d609993dc88a312342ff80a900021c54342868d0e42179c72c8dd9128611ec72a86a108a2394c4658e570b6a141426e85d919052bd601f80ed0fe1250e2f285e908160f1c21c8942891b00042468ad9881653524a1c17f1b1512362ff80010bca250c4678ad9091a4b1ca6a448d8d1a1a140548479006a179433e85e90b9a53541e5957300be0fb4b6e84270de61fc40768dd51c32383c7088e13004e04a4373844f0176123256cc68d0d0a02a423c87150e42041c465850b0e2a1a142d4948302a9250e00088cb1285297e2f285e92ae5250e000884390865352246c5e50bce328c652862d0919210e2078e5d1cae395438a86850cfa1c3442145ff8002039c2ff4847a73e142a2ffd4d500e20402002c45108aa3bda000c0011bd617fc0738e3102c600122ffc0011bd648bc70694590bfe3942421c7890de620be3b886e719d520b638a8721007e010c285481d807a4e92402c4110a6918ae06881bc8bff00046f58185031a38c40f58dc6863304e4a3243158bca179c6a642ef81ca4aba11fc2ab1bcd083e40e884883d700f469b40f98bce17a4b544005a9ee3942000c23f000206040b48ec326f638c2000c00102fe3674068868d0cfa3b74107843f062900060bf8d9d01a200040028eaf01f21c542f285eb0e1a4e240de82ef026605047438e0d28363bc43c681db05ba1dd40f542ef8d0a1a3c2f385eb03f60bbc1bc8a5e85df1c5439181bd026656e2000c0011b3a05c40be8bb11ca100060028eaf0bce17ac06985ff00023a1c139821503f60bbc76e8ea3063204cc777820f037917fe72894ff02e6554476142ef85de001475794171cde0b2c4028127004e179c2f58041042a07ec16a8ea30bfe4b644248c7a8bff034c01687150bce1c341f68d710c5601d477a8eef12fa17fa177c039006a0bba402c0051d5e08341048e97282e39ba3f8c5eb0bd200b49534319800a3abc06380bb06310bbe1778dc68def1bdc3758cea8c570fb41fe83f11abe3bc218cce971b8e0004177c2751d0d0016002823f82ea3942002c00501b20e3c76e8957041f1c5434285cf108e3bca002c0051026009c1078e8700720c6411f8e97040218ac72881251dde1bb417792268c5708fc107838f0d0a1a3c144431582d205fc71894271b3908fe18a823f1b8e064c6ae423f8732394411f8a8d174508fe1078e87000a204ca758e6f1b3a08fc1c98ec2847f08fca0743199dde17942f580c70176030474b8dc71b3a2a349778b5b1d8639bc11c940e841f0bbc777820f018e02ec74b82751b8d0bbe1f68bb6841f083c73882f31c1a047431580270fe220bc56c82971d2d083e73882ef1dba0bcc706820f1d2e09d4421420f840e53ac7374005804e1a143478805000a39c417982ef15b20b543158e0d12863b7474b828d023a037c0d4818f0336042c7798e511c62) (ReplayFast.packedGroup 6 0x3c0478284711e06137c0ce8e3503d637bc2698cb8826300146c581311b3e0bbc1e98da101760c646c043d38ba20f4a18ccd850262367c177831900020edc38a86850d1a179433e85e70bd21c3423284431b42031c6c98451080e0f9c3de87ab0a4e03f47358da909371bcc23ecc6904d5114600083b71b4a361438a87210bce17a46d1850909be55c46d4819d1b0e07ac54b8cb8863300146c580b30b9e368405d8d812a4e0c646c343d381f20ef620294dc85df04c46cf85e70bd20bbc6d283d301f20ef41f543d38262367c1778da529a200146c585e70bd24b1c1f294dd077b11c46d080bb1b010c660cd81991b3636042328da1018e09e46c942ef8262367c0028d8b01661c54390856d05de4ac428442ef8e2a1c8c38d85e70e1a4b1c1d841319b0a04c46c180df05de0c641de81a71b010ef62718001074e00146c58049009a02cc994844b07a606a44388d9b10120a0c0858d9105ba0e3c6ca4319833a361a177c13100020e9c6c280051b1601241db8da505de360418c8da1018e364c13a8d9108a20ef42d585cd152e368c21484e110c911466c18d8500020edc09f8141282e36547518a971b1e0b2ca8743bd800a362c05981bc863336940028d8b05de360409880b30b9e44142348d8725620f3c38a87210a1617fc2d342ef9b4a04c46c18001000a362c1db868d0cfa02ec05c8da11b26173c4658da9088e0bbc2f794171b1d0bbe00084d70bca333c2b08c2c826336140028d8b027204c426c84e309c236946d185cd05de360405d88051b410bbe26c80051b160ef46d080c71b262d6c2d1413180020e9c6c283b70d1a19f409884431b4202ec6c081eb1b0e0bbc0ce8da485df02ec6c080c71b2609d46c880051b16361402480010a3e10a46d185cd0732365475185bf05ba2de2098c0051b1602cc1778d810172364c09888cb1b52360401783cf00021c54342868d0e4217942f3856d08aa143c23f8c85136e321c2f786270c5211446448c8b0616195a177c0051b1636140f58d87033a04c618c8da4800b02f405b81312a0e36040028d8505de06146c343bd88ca367c26c84e309c236946d185cb082251b2177d10503223692002c0bd02620014a8388cb1b5202dc6c082751b2211946cf860d077a00f49d082ee877b00042f285e7006228d42f78d8e85df02f40988005016e36046c3818904f2366a098c005018a04c45d88a8d007a09d47668e8b05de0ef471a827903123b7a1dec5eb0bca4bbc73994b31bde503c11c83e885df031409885eb000a17949778e73176209d474581bf00fe2a34025881105de3844a2a83bd05ba3b7c1c68eb285df00b457a82ef2a110ef602582e528a904c600280b709b604c41398dc5077a2bd40c48db0877b37140c78dac826302dc26d81311b9a16cc6e48001000a232c6e985eb0bca4bbc6dc85ef0e2a179c3868dbb0c1a0ef43c48d58877b232c3b88dd2862b1ddc6ac4131816e136c2d98dc9000200144658dd30bd617949778db90bde00b405985e7082204c46d68a011b76183451b930b1d4636fc16e8bac826310440988001016e136c2d98dc9074e00144658dd30bd617949778db90bde00b402680b30e2a179c01f8137261601d46df82151b76183465081b710ce0ef421384b3283e4a644378dcf01fa163c1eb41b7837e0134025881f102a22940f4952b061e18e2098c0b709b616cc00285eb0bca4bbc6dc802d0d0a1a3423f8a5f283e00b426d85eb000a179497780b71b7216cc52f803f0896372400088cb1ba617bc02680b31b9a06dc18a8dbb042a210c03a8dbf026211f46d5431580020e9c2f7935510da216456c83be836f00b426d85eb000a179497780b71b7216cc52f8af50896372400088cb1ba617bc34787230bce126424d81b710860e4c6dd8dc3068a4d54306886d17c2204ca95834b25ad06de05b84db000a232c6e987150e1a1e3c0db831494bf112c05b8dc9000200144658dd30bde1c5439085e51b5a297c20884991b9a142c27081b71a01297e05b8dad00020e9c00288cb1ba617bc02680b30bca179c52f8dcd29ba13841e98d0913f221b430688591b760efc52a821509a63a8c03a813b1b55297e05b8dad000217bc002804b016617942f38a011b764d54306886f146e207c98594231b7d28060208a5526163a8a2d9c0b709b61cc42308a01016e001426d80011196374c2f585e525de36e42f784050e6211846e796ed1b9a16cc6e68dd30002297c56cc4d3245e36aa52fc5e50bce333c24e8cdd1ffa336a500cdcf032236b2232c4650e61136e26d800505320fa23e2c001076e35fc30696ea89b701fc00284db25991cc62f385e9191d136e00288cb0e2a1a1423484db140209e43e287311dd528062f580050bca4bbc225846908ca136c0c582750002388470f8e3326aa06fc437881f28ad136e00284db1c6d232e20988e289b7062413c8ee6800b030c26d8ca3018a3a6c0028191283a11a474f40059c022bd4a6b8e2303163a7a000c00111960012105c5e50bd639f4977820a800b000456c80048c5b089496d44519b1e53ac6ca4005800217942f4867d000a1a34b6d4005800a0004228862d018a030c5d88e9b00fe027c0bd8ecc8c5b000469b94d500da017c2f288cf14be11440028033296a18b40b181751bad18b66ae95190e425054a6787150bca179c57a95a50a16))) (q (q (ReplayFast.packedGroup 6 0x9762b68385007a010c12e83151392491420e8319944a26cc2a689f0862b15b41c281e504bb097417743098b2616544db42ef8b1a16544dd425d84ba15b4021803d08ee00fc2c68581141a127432a8a170f9a286a12ec59303d716344fa41e58b162892098c2190812186c32f40f9804a00d4a77404da4e64eca025c76324ad0126165909e800b0decb574003813200140248df92dc2013470c800307a6173c2e883bd0bb2123465c40038092000c00083b70d1a19f4025404d800a01246fc800300020edc346867d0262012e70880bb1b5a10fcaaa40498cfa1c34024804b009a02641e985cf0f5617442ec80f90263104c4a1827c81f31c3439087150f1a142ca6d848d1979026633e870d0f5656aa026c049009a1a3c33e8399072a5402026d6e12b56000c02595530d0a012438a87210e1a0f4c2e785d1092a129c251850b0f7a250c07e878916b1012e024800300020edc346867d087e50049e7827c8093000c00287210d1e1c8c2f285eb009a012c04c8e550176031c6da8e4304ea01249778a8d01ee0d14a648e491d465474523835515d50266002804b009a000c05987210e4603e4008801701ee49bc0f2813108261bdc0028003009a012c70d80f90e421c8c07b80b3002e49bc04c8e43017236d40f28e3d002204c40f58e41037e11947298e45148e23dc40f8807291a502472b4131800a00041db87db026107ae2098219250e20ba0f2c25d0f2904c62f285690aae330a04cc0171c36027c04c40f9800a386c0018049022d012e001800500020edc2f285e70bd6012c72a80f90fe2012402080431b6a02e472192ef11961f6c9898a3681f3001400180e7026236d405c80f91c8504c60008005009639540738dd909ae1c84026871508ca44147298e590a1e138c2ab8cb281f33764aa881811c91012e0018005009617942f58130809b000c002804b0bca17ac02680f91caa04c605d80c71b6a390c02481eb25de09e418440f9800602cc02695a5279e001400083b70bca04c40738dd909ae03e467081811c9209743ed8d73296e2cca098c0050bce1fc4024805f0082010c5288db5262602e44718e42809b000c002804d0092045c70d404d809a001400180b30e421c8c00b80f724de4f3ca0480f98002395c1de84cf01f232fc2708e52813305bc724404d800a000c39087230bca17ac72a80bb018e36d472182750092379c9778a8d01ee4f3ca648ea3148e547457b4049805a17ac2f4881c800704c405f82ef03ca0c641de80f900063a6470080bf1d3a13840028e43016659fc05f80b51b7a02cc00083b71bba167c0b280991c46157c2259328800704c405a8005062a000c16a8a55073237e46da8e4105ca09e47264003862a04c405a8005000609d41cc8db480070c5418c88cb03ca0ef407c8005009201340258001065a0e6472b8e412626394c1d384e107ae512443780032a610cb618a8005073237e218ac31903ca0bbc00283151d46295438a88cb0e1a1e3c1de80f9282e536c2f285e7175e2ecc5ca87c50d410c567518a550e2a232c386878f077a03e4523847d062a0cb4a6d8cd507ce0b7416d83911d090f9e9e785e50bce38641559604862b1c54386878f0bca179c2218e131c32296c1f3831488871c54386878f08a2110a23ecea314aa0e442e4445180020edc2f282dd1d123a44b7584e10eee34321dec7150e420ef428544439d6a0b74746431983ca0bbc09880bf016a03040028e551c22372c74d82751d160e647598ea305ba3acc78087150cfa1c341cb8b5b0f1a1eb407e87752d562ef20f2c131017e030400283191caa3a6c1cc87150e1a1144203813101820c6405f8e9b016a372c13a8e8b007a001472a81411c221a142f2867d1d663a8c16e81e51e0a110c3c586f30ee607645d74451826202d406083191b9600f40028e55028202fc74d839908a210540f24451826202fc0608e9b016a372c13a940b088704c406080bf1d3602d46e582751d16384400083b70d1a19f422185e71d663a8c16e809916f90c6617780b325620c621f3c001076e17bcb7594c105ba37f218cc411026202fc05a8005016600041db85e50bce36d4721803d08ca232c13a8e4126260c6498580310fb628d218cce5d1bf21c542f3870d1c8a3a8c3c582dd0ee62eca177c131017e02d4060800500020edc346867d0bce0bbc18c83e70ba203e42e58df91b6a390c7298e59119609d4271842f2626111c61f43e7817e030400287150d0a395474d85cd1e061ef407e87b507223b7a18cc001076e1a3433e83e708860c621f3c7150e4217442e58db508ca143a18cc5250a4e000438a86850bca19f43868e551d36173473587bd0f561bcc782847d01f90bbe09880c100020edc38a86850d1a1c842f2867d0bce17a438682ef0a1614242cc859701fa1cc41f2968108863c143d5934f09350bbe09880bf016a001400082ef07ce163c2d98451063237e22d9c0010bce395c6e68e9d0b9e232c13a85d9282610bc61f458f80020edc26dc68d0cfa111a228c5ab017e02d40028049009a00042f285e708a236d47218e53119609d41d384e126260f5c61f8d0910d60ee4447851c88a3000418cc5cf0bb20c621f3c2ef0262030400083b70d1a19f42218e111dee3c042708f0100020c6621784cf184d0bbe09880b5018200042f385e901f255c41f58e111b96) (ReplayFast.packedGroup 6 0x2842122c34908fa045412287f1101256ec48e480984ba1cd42ee811506da1d3c114866d1d8a215425e8827125e201611494ed0dd228a23f8c36d12562424114866d29da1ba442a8827145109161a4811506da09741dc87db100a22a441185f10fe223fc11486e90489201612e87350bba0ae408a874f0f3248ec3f7866d097a244a3f8c47d04ba0ee40178033246617c4312862701f6245c8508759070e39e23edc91d127619b4b38923284cf097423e802f005a002c0048031006608ac18a8299079e2904133893b01f61afc4d683b902a2052482644e9806200cc35b860888cb11f4915959f12390f3e018803308c9097623e825d100a278a12ec7db13b6045412e894d0e9e11f4031802d001600c436387c913d60c54add890f132e026c49681cd079e542c1ba838b12e604447ab924f03223ce21e7c09b005a00c40e6950b1eda0d841b6897284bb11f408a806300c20194033825d125a1f6c4ed87f113d61cec40489e30fa227549db8379062a36dc1e98511121e189432f89cb278248a424d874d11520f3c083888509d1202623e88058fe2567c4f547f1822a1f243e589e313aa095c6d947db88fa04540198443116a27ac3e489e28f8b1894313943b149d0cb649d8349278a263c1a5832d12391e3e0198a41116a295a398c6af2cf5151632193b088fb045423e87c708fa15144f3447d88fa1cc418a890f0aa2244a23ec1150e622474915847c8e63201408a878f14c626b4b6282570e611e3e22188050f1e276c2a88a0e8f1f1e3c3e28adb12551f163c7802f005a00c40e68d1f06ae05fc7b5478f8f1e202408a81cd12561fc412b87da8f1f202440a892d12561f140bf8443005e00c40328067103a19943c79074903b20bc08a481586c22024221811500ca019c40a897312de03ec40e8665105f095cb62481d805e00c49d890750c62261a40ac36106921cac016800b001200c440a881d02fe05a40ac8f44903b14644e74815856e1cac35280fb0aa2594c312863127622852404c9e70e6a24e40e6880906c2262c07d85191431202649c835713ce00bc0189246900f00b40188033239247fc7c7838d23c120162b38555139d1fc6b6281148fb71f3449b47c5805e00b401880331e42135c7b74795851a49cc143478f926618c449b47318f9a1f1c52b4729a7fa0aec96281f90ece236238dd4b9246519761f08660855307e415446578bba34b2306c1cd2a1517fe25f935d272517be8338f6502ca44d22f5c1a10332438a2e4d005033a3f1a2cfd187059a4672170d12d27e6436208ac11524ce0b822c7c57b28fd15be31294ec85c30b842b78315124115be4f79635088629144a0873900ca4924511851906c2264a28cc357029a539a232c73d26ed0b86535856913dd04562cf81151326250415b82e10b1e299c4f7851914d615bcb7f84648adf04544f78a670b3e163c170899312820adc248851992820d24396844306ca2914b1a89210d4a26f4b29962d14a50b8608a859f13260b84032832d1242299c4f7802f005a58d4b6c8f270886026c53596d713621f4c12b8a5c8a2f3c9c82e815f20911396095908c85c30d2419689410696248208ac59f022a002c0048150822b167c1708973022a275403180670a7a4ee44a6836b09ca4b8c4e544e5a772018c0058111129a279c28b810906fa445208ad3b9129a0ae44f3874900c6002c03392ed022a14e44e5836b0212273c25f814f0b0e4334394877510750b869dc82e109ca262c4b18cd525da27fc28c8a630a8b153c50c4519888628f450c8735118d139617093b900c600bc019806709ce4bb429c84e5137e254428a8955029e45c426b905089cb018c0058115005e00b44a389770a2a042481e8f3f02ca4332170d3b900c6019c2d5853d0a8a0b842b785c9137e252c272935712bd13962bb84bb0a3213922e4c4bb0a324ee44b8857706fa4bfc4c284e589ca1f542e4456f8ade4b8c4bb456fa77226fc971895085c315149dc854705c225444df897685c3151428c85eb12f215bc9dc89470e8e018c0058547022a0184032806706fa4bfc934898525aa0424443911521de0b84b0c45eb8a324ee40318061005a00c40328067137e25541be92ff24d2348c0a789011ea244fc11d87d922960a8c4b045458a8a28622e4c5b3137e2604221898e8b67257422189668b3f167c9f4859f0b660e0c11886e100c60184032806725fe49a42e482908bb30a4497f81fa8b93002c9fb45b38dc20e022cfc9ef0b6608c4a3d859e8b6725ac53389ef12820c3c0328063065200bc01696351e4a16cc0c190868b670d842cfc56914d5163e4b589ef14ce26fc4c9455fa95e59ea24dd43b03f21e1c17f448da7820d2c77e447d94ae1f3453144658fa62972228c31f07410cb614c865c84bb097403a856d070a0cb4228858d13de16342b683850a9e29aa228c56d070a097403a832d08ca16342ba858b146211444e344658b1a161c503445184ba01d4aa3954508a2056c196856d070a16344c9814f070a110c52289ef258a00cc99383d313621984af983b922e5110e39f8b1e865b15b41c28a230b2616542c089f31372282c221832c88a3054c9fe444387a628643e68a1507cf0a8c17343d38a4e4eda18ac36506290cb61c28a23143e0cb43e38a18865b0e145118527143e1f2450a849d0ba50c5611586bd2a25)) (q (ReplayFast.packedGroup 6 0xa324cec7590c7a1cf43c5499786ae2c1a4c9c361160d263e36595ca93170d8456d46198c3249b24c3c0a527a6029a4c2c7570f191cce20584b289d70f442c8902885c7222425d873305c613aa326c64d2d2d260636589798b2649724bbca130aa2277a4b9d31d048d25c636b95dc801300249864659801219624b7c0092649180e00486028dfb002437e496b801257324b3c00924c9258e00495d292c30024557495f8012302a4aec0092615185e004861692ab0024a494951801252d24a6c00923f9252e00490b0928f00249804237801208da152c0090549250e00489c08643002419048d1801223424a0c00915ad0abe00482ae88470024211493b80124ad249cc009255d24de004927c9267002493b40238012008a03ac00900e91fce09187f2926315ac2aa8acc925f1c643c6492d8012104497c41d580e610e4a7a81d507991e163ad878492571e6c9b345198e6e1462024c229009124962738c789243591471f491d89ce595a48cc73728f1245e2b48bfe92271a9465248878daa221a002c76100091236114848c859f0d2c16748738d9e21ca487c6cd2c29219639c886490770d2c41d4425819e5602048c42501211ca61bf8728921307fcac849018ec25aba47fc37d1a4520be1be882e857b0af4b1b48f7827604f43c848e38f3a575a46cc22b2ccd234e11595e6916b1ac498348a9853a3542443c41d2c352216a6a927e90eb1cdc9354865856e2e92421c73927dd20ee39b94e68d571cbc35544ef895a13ba41ccc69000120be1158c908c37002420a822315ad0ec630d83b0904709541f4481d96d25b4c5738d1f1ac920561aa8aaa90131f2451748078f9a33523edc7d714d91f1633d868108f11e3e33d868305151cd60c981a521bd183e384870f0a15182688d844f2239125e0c9818f1fb108fe96984a1092e107436a85e90bce0004ab883b708f208fc9f5460780124b4c2508223092e1b5420e893108ea09c4066840924ee1c3439087152d4a14b44be85088bf711cc23686968b670fc41fe8fa28adf002492f44b188be02c425a84b101121b5cae244e98012557a266d6391a7e155463744ab9436155c5324313824e0b2c18944a5874e0fbc1df41f7843a1c9ca1685fb0cca54f436881f688fb01b4035866288af183c43a845688cb002438b87892b6a08949b844518ad615846aa444385324ecc143929724c502be67181cd0e6e1a9415b8229069602bc9e0965305a722a4121c8af247620a419a8165048d02be1a58229056e338c0e687370d4a02bc1698443066a2154413817f048d02be3528625069608a40e688371ba2209c9198243048e0edc14986e9012610bc6778c37015e1bec2508d47094a1a24255952488870d2c15b81cd0e6e05a416940af869608a40e686a5106e374441392330486091c149842f267a30da048c233015e02421e7c73b0c4a189c3c4832d8eb22f8218ac37f0dae099e118828884bb1af413182690386076a122c00900ea4c2c111878a82b3002401f8adc822b3d0c033cf35031a3c42032c7d70faa33aa031c737275d00be01791f1059a4242030c6af0da61bd202bc6af0df101261a881cd163a51ba019c2cd05963e02018c73b0f5900be1638048801b1cec9e8400b8da25ae2004c009005e002c12e800d0a9e2852017c02f0012153c12e402f801209742b2899c801700243d2800b08f900b6151837908a1003600487c90229002e35880568013002412e8551143d002600683611142002c0048152801b00344c7847d04ba159cadd896e801b097423e802f005a00c4019806500ce00340308967065a24ec07d8063123a08ac91583cf289a594452b8a410cbe1afc3e289ad077242aa031c93b005e00b4018823906ce347c7938a4101361cf427489ac80c3003418a80610dca0564031890082b3003403086e504ba018c2d989250e6a03ec28c895480c711f439d84430016019403393b706f236dc32f92292856126a030c47d0e76110c12e80610692018c0ac893714724efc4b082b70d4a36dc07d86252ca50566acf847c829b1cd4352967680c70c540a64061862a11f439d80632576056448c400d88fa099c0068061048a2474a458918848b097403187350bba04543a7802f006208a40ac893b0696073476287db099a41b20acc25d08fa00c4019873b0f5a4aec35d8937134e0d2c0e683b92391018e23e878f08861cec95d8a3880c3003408a82670572097423e879900c601840328067069205643368853048a1e3c2218a391266151439c8a350ea612f4508424586920454336885305720db43a7825d08fa1e642ee873511a612f41228a5700ae1ac44d683b90fb5091650a892f0ade4ec20acc00d04ce05362328918801b091413382d504ba00bc0058009001a0b0c30388ff02b2244c07d834d029a4122303c11505720db412e847d0f3200c401986090616202449d8739069651bc403885510a6209c41a880505a22904266873d0c0e18f43a98a4e901311f439d87ad0d760ae412e880910a620d440a87391dc9205612e892b0a9a24ba404c83902291826304847d0fe31cec3d74609822a0ae41b6825d08fa1e640178031006624ec39c834b28de377c42a8853104e2014520873d0c0e182431e867f149e1d4c25c84bb0e4e1d6c501424584ce09141b3825d08fa018c030806500ce110cadd89a30a9a) (q (ReplayFast.packedGroup 6 0xe1c3c685270aee298c2898b2a8aef1d6c39d87f1070e1e3429383cf06c2567c0068a530aee295c5ee45778eb61cec3f883870f1a149c1e7959f0aee2cbc3e88b2a8aef08dc2b085138fe208dc1b480490eb61cec1c3878d0a4e0f3c9da42378a2656ec1e7875b0fe20d841a4800d0e7608dc1e98dfb0a4e18943c68bc515422ddc1858387056e08a4b14836b10ea240497b8c2d186e30a447a85770b1a263c61742378a2656ec1e787f106c22f1411b8865a4ce30da383c41d0db611e235ad26719b1144eadd83cf1619132600681df28ee0c9473c43cf8aba56ec3f883610e0e5994add8d210a4e1fc43ad873b0f1a0e541c3890129920c2c6fd862507a656ec26483610692567c00680fb2aca1ad41e785db2aa623a42b385131416244a383d5bb09921d6c3f883490e761c1c293878d1a420c2c4328833247629d611482b72c5128a606794ae90872c4c2a68b3e8e0f56ec2a88706906f010410c8074899356ec26485671451132654b800d265e280453a875b0fe20d841a4873b265a37ec29392430c4a1e341858387299224042648a7f151e0ad42f8925b1085132607d85dd0e721e7415b8865106e20cc6e885f115522a04159874f214a428426487ee952f0f4c2b395bb14512a369c592f494eb003439d932d14e2153453a4a6b95721f44533d267157d298e9338be894bf1d6473c4a5d81f620ea52dcd57015d295e3e88be294ab2b2469494ed17ed294e55a87d11571293e25f84bd156129360be817720d1291e1608152893f127c24c8074948b1a0433d803d008611fa520c58d19ed1c6e1a5871a846f0adc11b4a3d9f2a42740b891a691bf0dbc46f45ff86e217fa51cca8306da2a42159c2b315012556630836d16f50b3e19580af06da0b3a1e7cc151616303454f8955079e24624cbc997153128de0d490c2946328c437686e922f528c68a486e7229d288e37491e4815f2cd455f80af17d128363e88bdc859f2dbc5c58a83059e2bba4efcd572bb22fa24d0cd571829237e46f8baa91cb16042bd857519fd237e1b58c0691131d6cb278788900b1a0c33d8b928c7b00ac01480251edd17fe9828b750fa22dc2289cbcd13420dc45bd4237846e0db4acf85131452567c39d8db7265e17fa303c2290696090a2ffc73b0f561a642ff8c4918b6181c61845ff8c4a1d74114834b0c7a090e0e688df2782090c48945138a262dfa196c69f039a237c4ff832c85670db45114237846e23b450f823711e2374439d85ff05660ad4402967d16da36dc31293c1104f4cbc5e64805801a2a3c4d08a808bff00345188d570bfd18f63e88c508bff08dc2ff8bcb0fa228da2ffd59f179e0d842ff871926d117fe9308c5b245a1cec1ab8a348aef1d6439d86b50c7a2ab2289c7d116f108deacf800d145208dc2898d570aee1d6436d89df100a2f4c5e78bcd11ca151c97f85dd0e6e15b45e48bc706f61e6c25f8a0b16da1d542ff87f50a2237441e793c0900b003436d89df0eb21cec15b834b28de48ec51a8a0c8aef144c51b82b70a2628a4acf873b069651bc91d857718ce318c3ab869f26724cbc62c45778a26567c4448a290a26499c2bb857d8c4e53b2289ca292b3e144c1a5946f10aa209c2be8c53100a28f251ac6a52671277e3ac8a3493431cec1b089de8a27144c2bed59f1471144eacf873b18a62f2c36383610f5a1a0ca3d8b790e9e1edc2c68c44846f144c60f89a10afa4bcc61d875b14822f2c11b925316f129062898c1f145215f49798c3b0eb6567c629869f0e760adc1a5946f24764ce451ed32f18a115f69338c568a27144c2be9267184915f6acf87d11841144e514959f0afa144c51cc7d10a963122289d59f0a2622269338c6c8a2751bc91d834b056e1cec34f85130eb64ce49338577a65e3182289c69f28de2154978923b06960adc39d85130eba36dc99c92670c4a310c630935f0c7a319a289c69f28de214c444923b06960adc00692671706310c3aa85131472319a289c57707a2144c61b4a398e761b743ac933918c228d631e946a8afb28d42be8a379aae499c5e9457dab3e4bcc367857d0fa21edc4d48bcf18821d043a7823716fd28d66ab8bc2945300345148aa49463355c5474a29801a567c55387d11447499c554471b856e53b4a37862510aa214c3c88dd1106a0c2c38d4a1fa47a52aa50dd19f23160b2c82f4a1987e6566a50ac01f00420b0a509c18522b12846867818d1fdd15c62b8828e941f46bc88b818522d928369338c6094172db415a8afa940f2bfc15a8b6e92ab2dd415a8b0a8c0f03ec28c42718c4a244a11fc607047e09c224dc2ff0936086432f46fda38e47a41659092895b06ec0dc84ad0cb214bc2e886fc895b06ec0dc89550cb212b4a4a4a0194022b1a501c377120128062a88ab6913f51c444f42d39a9618946ab800d180e2b5411482b706961a940e693c105a6244a4ffc627278127ce3ec8b6493df0d84b3a49eba13a0b2c8e749e78fb22eaa4f1c7af0f621c449f847f7ab620dd43fb49df967251ea394c6dd04620dfc0fc93fd0e52276eaf1808705212756038937e939f1f5c5b249cbac562932247c48f16ae1ce466f49c78442087413149c188720f124ded28b2b1d26e601280bf25b126c6065952689271bb40638492935b179439e8726846f0aec39d823728f5269e013812501861f924d1c23106ea) (ReplayFast.packedGroup 6 0x1d749a682370a6a04dc39d8db72b3e0de4997849a8093090c11b87f106c200340248aff166a2c9c1618a728093003416785ed14b6012411b800d05a6293c55942d3801a08dc558874d0fe20d8454882b70f32195c429836f2955012600687f1059e17b452d824301ea0d8439d81cd009225d416993b70eba36dc3e8841509922f741bc932d0a622f14b1e8947074250042e883d285a71fc41b0823717b21b1c1a4873b16de281c4bc88f1245a37441964049ab7603d412182cf001a1fc42f68a5b05a61d643ae8229039a0d2402489ff0afa22bc5358829246901265c68049185d0b4e34d873b1cf218941e742cf8fe20d84167932f17bd0b3e12182370fe20d2400682cf15622afc55986c70e9a1c02167c2430fe20d8400682cf265e02ba167c237058632cc2aa95bb184d0b0e36382718e9a164c92742438fe20d24acf800d0e7609c416182cf171e2cbc55c875d1b6e18947558229056e1a9412142cfab3e0b3c2b395bb162d0b3eacf873b059e159c3d5932f0d76316a167c2c3056e1e7413882370fe20d24acf800d0e7603ec1698db70c4a244c1678ae285a72a2428c8b9c859f03ec2ee873912262b0c25d874d0fea37442f895bb154d0b0e39d959f0fe20d845f18567265a2f3a138c0f5046e1fc41b083492b3e00349cb82c313422f8c4c98bed15321e643a780fb0e7212ec1388be10bbe1fbc41992f5039a4cbc60442718eb2267473c827118110b0eacf82c327b62cba161c7f106c2567c9cb80f5046e0d2400682d305862b0c68b82cf0e9e214c41a92f5039a342c4ce8d110bbe24ac67c42c3801a567c3f88349046e03d41b0939705a60db457193c9058635b43ac899d1cf209c46b042c389761ce43ce875305850db63aa800d2b3e1fc41a4823701ea0d849cb82d309761ce41b6867511da0f8c4c085511a610f8e1b68759133a39e4312855114a90b4e39d8ab919de19b497b923b11ea0b4c6728759133a28d466e42d3930232ea167cac30cda345a161c85315550aceade867881eb295c07a871709721fc41c3873b0f5619ecabc8699265e0c7c185823706c20d24acf800d0566159c52d83e314720b4c1b682cf15dd0ace3f8873b0f561aec00682c3028e295c1c3867b2af24cbc18f836114d615445e482b312aa0dbc52e8cb68587295c3f883870e761eac33d95790d764cbc18f836105860f8c2b38c6106de2f321f1c7f106c2003452d931917bd0b0e52b80f50e2e12e43f883870e761eac33d9579001a4cbc34c831f046e0d841a482c30ace296c51c836f05a71e642ee8a0715fe2f6499c87370e9a1fba161c7f107260e54a64907d063e4cbc39d87ab0d760e1c33d957914ae0b0c006830b06c20f8c57d8a0b05a62a3a1f1c31f265e1cec3d586bb0fe20e1c33d957914ae29ac1c98395299241f4161800d06160acc1b785ff196e0b4e374891885871fc41b0959f0586159c5bf8c6d06da2f3a161c7f106c2567c0068a5b171e0db45f140f58fe20e1c39d87ab0cf60c94341867d07260c7c19382370f3e03d43bf87870e4e0b4c3f8873b0f560d8418f879f0cfa03d43bf8727142a0c943c383870cf61a0c1c98327046e14bc161867b0c42187c49b83e3015a52ba1e9c09b1ee210a47b742d38a6a101c30f82c3851207260e481fa81eb0c7c3f8838707261cec3d586270f3e19f43be87270cf61a0c07a828903921ffa07ad59f0fe20d8411b8327063e0e1c1c983950e761eac33d95790c4e1df43cf867d07a64cbc51482d30c9258ac2b7867d0e4e1a0c33d94af051207d405682c30b4e03d42b885c685a71e7c39d87ab0cfa1c9c341867b265e0a240e482c301ea0b4a514c77d0cf6176c20992fd2c5628a427446278fe20e1c39d87ab0cf655e435d932f063e0c2c1b083492b3e00343c4875914ae299c53f82b30c4e17fc58d8c6718da298c6304a7f95f62f845e78a0b179a298c5474627863e0c2c1b682b316fa2dfc5768b7b0c4e0adc48c4a6b8fe20d840068a5b178a0db45bb4a6794ae1cec3c487590fe20e1c3d5867b2af24cbc18f830b06c20d24acf800d0ace296c5338aff06da2bba533ca39059e2f845038bdf17c6298e3138874859f0b3c1b682b7171e2e2c374887494af1cec3f883870f561aeca6483950726003447493f5295d294e8ac9053059645022ffc2b705722be2169c6070bfe0b4a520caed05722bea169c2d316a117fe2d186b522da237c2ff4a0d819a01d2472c8e51e5a02fc83f48e58182031c79146df8b46168436f95788b8f23942e39137235e277e0cd90e291cb486c8be818923751ad60a4814b17e1181e4728a411a0e161c69345779e623e241658f728a27144c79881691ea5144e0b6817f20a50f4e193877d28c501261b68048879f0adc3034237879e1fc41b0873b0a2615dc11b8be92af219ec3d54237879e1fc41b085772b3e2f8c5068237079e1fc41b0800d0aee2a4404d83d316de0dc4529814b17b515de11b8561029208dc2bb809b0a260f3c52b86b507a624044ef8a5294af05242bb823701360f3c1b78a53165601249da4a538a2608dc213875b0fe20d84006873b0f3e0f4c293878d064e0e540aa8f4d225a38b49fa95a11fca063486245778a260f3c3f883492b3e003455c8a6b156a0f4c4808a83157e1d3c36387011565144e1e7800d0aee299c11b85610fe20d841e7875b0e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x664878467590522ea437286748d331a6413e837d2a7d2aae884901d0332458248cd07d0dda2aaa122c0d3048922e637689188d33499c45c813d0d3214cc2cd85cd288e040400b92cd15b92bae0b181791ea92b9e0bc8f4e8d3322e409e86e524ce14ec57185cd2ad6210c0b18a30817b02f4374869895c7499c2994a5f8dd2447a33ac7d90ce922e637292670a7622e429989a10b9a2bbc13e932f2786297a56ec38905c1297e55586e714bd17669dc86e10bb122e613e9267265e1b9429d89a1278628c429985cd02c6210a29dc4110b96275429d474da5fe22e41d0466d8e9a1ba433649ff98523074613890f185d22b645689ff030e06147e847f180922bac5718ae70fe12aae56e8aab20c92bbe12c95fa95d71bb40244ae7830e06143768fd495c71bb4571404980922b9c0c381851f912b9e7fa819921a52b8e86f9001033244ca375c74d0dd619b256ec17502c6413a56aca3110862b540ae86e921652b660cd902295af192c03a4ad5a29241fc0ae9196908746e44214acd831e064c7e64ac782ea05ec0b190488147020405144218882006c210937495874084227920c953f05ec54f4ab782de060c7a14a5594aa02c2558d167213e05947cb4aaf8cfa1a3421f4aad8f4257b207bc7230e4203da555c1692265268603989a0955301b40348538954f105433189a180de14e22b8c9a1032206148a6451782860ca20b0c1610a2e15c4b209040954b3d240b89046953f05e40b18f4a9277088c49d4a9982fe3d8a54bce4902de386a548c1750d3d2a260bc8f2c950700640ed424d849a096c34b4a7fab3a0282539ca7302f605d484f4a73a35206048354a6b8d024e52533c67b2cd1298e5338a630302060c78f4a6782f605d40bc8f2694c73d740bf905c92ab18c43178c5891c7238c4aa4a5f94ae41ac7b4816522711aa635486e1070a5a3a52dc6bf0889295e0ba81791e6507760bf8f688387070c0ee4a5580320224a5f4a4f8dc24d0a520d0fb23d20b948ec425f84be564a51cc6e516aa18c45a94485890a33522cfc59f20ae416c163905c945328e451490990596472a51cca2905920b1c838402f805e474250dd07f23be0b2c8df4905943624140d58ecf1fe128d697d96031ab528a68e2908b059a47aa4aac9552062048482d4a15804e00a40128f20941b401c87281a5236114d6818905f034a3eca170c53505c124e61068201232503de07b893893ff3f9c0c690c689d306547e242e185c213a47ed81a52175268685f818b21ed26760c2818f032245b24c9d10103164302471c12511c5260640981d292e700dc4b949798082085403a497592ea439c16690fa8b3f167c16482cb231125d616482cb21d124ae4959147034a42fa495c19f033243ca403c92b100d25ce01a8fc689cb04b427248098fa22022457c8af19a925560938125023a435249fc3f7077d24ee01e8a0c925724ac0c381851f5d24ae81881991f6514d627485350326063c7e249198dce43e205ecf7f0dce3de205ac0bd1fea02d47ac4735a0021cd48d548e38256047c81b48af8c5e3512421d1970dce466a3a6d0850dce41fa34fc74d0d3e3eba39dc40b0e7502f605e80b71e2920ce3aa88e2902f205c53287cd14d920a63e987d719a91cee06a873a902f1b94b2287d314d1201e7d89041031a40ba045c23301160a2a3fac6630db201d23f9c043080601d23f8cfeb031a432a3f7c0b9017e3c4a3ccc0370fe51dfe0ca818d207d1d4e0c68f408e9b06340c9903a8e77551440b469f831e3eea34dc50102311a663768fa88ceb33540328bbc8bff1b946a785ff100d19b637690b28caf1ae439e8d688c4f00ac9a946218f461e7c3e587d10f9e305c2ac8c128aff15d42bf461f8f42168a301c2c9059a470a2ffc5ab0fa2353a2f8c2092b0517ae3e88cd48b935b1c66941618a2e05dc0b0448599d6121c2428c228b8f1d94285457d9ff244ac0cc90d68ae3059c0b58f1e8a2f4a8428b4535a18a44b40c68fe489d313a40cf818903363f1a274c2e1030e06147e740f5899203d40c2818b1fb1132626480f50b9113267ed90bb034e44da25cd3890745126e37087be88f31cf430143e3827e036427443d38456179435c8696801300f4004424f849e070c0eb412d825204b4097905a879f1a343428478811b021c046828c86db036c378841309650cb60e082770082103c2fe846b049624ecaa042d3a8c2521a161c1410a69090e49f930481eb061c2f5400da4ce0032024cfdf224e063485f400dab76003402487f106c203d411bc567179103d62a88048801b0b0c02480fb048608dc3f883490e760adc996800d0d3e08a42b3932f01ea30f40e6883b25ea05b44b940f5848603d43638271001b012439d932d001a159c2a88aa281eb1cec9968049001a03d42b38aa881eb1cec99682c30092090c07a87f106920cb4169932f0e764cb42b38c6085a712ec15b80fb0e72159c48982d30c4a297c633432d8e764cb402482370ace310a169c5dd056e1e743a895fd13fd0b3e15083a085871cec996800d0fe20d241b0823700920b0c1698799065a0b3c5768afb14e2290425d874d0cda214c99793e316290cb62b3804885a715445a442cfa65a2c3a161c79f0e76567c11b80f500924edc3ae934d05864cbc3d5867d0d7636dc3ae88430a620de424d929102250b0e2d593b701ea) (ReplayFast.packedGroup 6 0x347c428911503324092428c19b033e3f5a328cd111a1e066c7ec43d387a608ac428464f8ca2193c03a4cb7996e34848d64d2388164db2690ccb7226a067c8014d1f9fda45ac0d290cc9a23067c6874937926e50c267bc07f03e6008a4efccf713bd343e813916d0332445a182c75d0f1a1c441824d0d881e20da4a7c94f02122732685cd0b03125ab2685d16d03263fba67bccf7133a433c0cb90c49a131e0c3be87269a0306740d190d899ef06240c291169973061c0c28fcc847b3d448b1823d229532de65b916b030e409265bc18903263fb2653c77f1f8532961b88ba88ea73d9c3a98f1a9947409c88b818d235d2b165628cd499433354b6587cd0b9126864d0835506b62c0a64fcf5d02da44aa46fc8df2caa301a228c45118ad2a563ae922294ef2d3c5a887c916990d6653b8c9f06b22a5253bcb4f16060d4c53b4c9f95a60d2c6024c91ad2a133c2689094860f03541839552991f331c3e68cc8860f4dcc18349df93be44da4cbd00d21d606348c748ab9156265a624cc4919d532169998a629907320c6424c8b869a2f5a60fc563183d322606a9426990f01b49dd4c85a7364c12641c371260931e60fc82fe98d30c7c3c84c67a20a31961188375260531861b7837116e50c7618e831b00e929be1ae8a6e98bb17743ce82b72bfa48ca629c7c719a917062df85c10b7646da2d6c5ad18a5226e20d889b0b11314e2dd85c123751fa63f4854298a340140d290e29893598c6774c45839626fc6774c439aa6300c0e58ba698831b5402b4a71859608ec5384c3f97520c3c5a744b1819e12c261ec6d72d261bd261dd0c11fc206348944c2b80020fec1f78efe984b00f4021847698471a0434486f898431ac437c4c018032300260fc55d19d928b65168a610f962962606c21b26c1107e8f987aa84f709ec22243df87be008a13dc41f2c4109ce13d82730c45302e0d08ffa93cf279c5df4bc7a2d23e640b290a2925724ac5e3470787c21c1a604ccd509ce30aa5ffc3a707de0f5a508c4c91ffe13a686e8199226113262648fe9031a4322264c187030a3f4a07ac0f5099228440c884e897e31074736457182ba15c25f6c7d90fa25b4a45cc16514611cd645c8734975f2ebc72d8e1d0346393a5f4c0d125612f664928cd497a703b49fc4437886e468a272c12509c903d60a380f48be3049c2f8431384120c4a5e6c1ff2845112608e844894af034452b4bcb827218aa4e0c40b138107460ff81d088af1b3422b4bc7a0263f240cd8fde97671f443e48cd697630ce41d04baf975e062c0cb8e2e975f3ba40c48e38916f22dc3e88c82916f22dc5e04bad910205525d2c00d2b5515fe64f85810afd2e56343869108fd2e4e06c84b4923b335448e96ca91031e8c4404b8d9e6e05fc8184b839e2605fc7d9480987e24a4a3edc8090fb628ca511d1e7144648925acd32f081a2c9cb1e46958dc61a54ad94b1d8fde15a42ab8c7494bf19b40bf80bc92ab05d458e443592aa297a153d41d2aaa379c20e82a6850b0edc0008285050210d25abcb59158e2d5ca2f4b7daaaa56346f34b7b96f63e842148fa696f710b4217921e96eb19ec3418288958f2b1c0b181791ea52b1e89b816d1ecd1a665ba8699158e05bc8204b758d322b1c82e4b6f96de44dc0b4906896df058c0ba905296b353e472c4b579cb6058c71c4b55a4724dcc1a34b3f82f6058c7154b2187d2298a4a8c9511cb92c760bc8f2a95332c7454c8f4302fe410254cc16d02d23c7a544ca8915324192544c17515112c6e0b48b1a838f00640e388d4955b48e49b9834295533d0c79b819d1ecd2a9e10e8516954b05240a58bfa80cf05e40334a5f98ca317252bd4e528b1283620a88e693432c8460247ef98fe154464c47c38cda05a451841dd94ae0774835438187024baa3a6c7c10f861c649ec45f7994e106c69a457182e2019a05ac7ef016914ee552815f02ba3c92210c57123310e061c0949d08410e061c09267084214ec55495a48a772b8c2e68421070202040aa815301e614ecaa8837710f914ee1bb835f073d0e06210912f08420e04571859b02aa553c5064431a77207ea1c0c53b24ce10843d086e515c6166c2e592b328821104aab83b7081a00041c08aa708624d442fb874c87032b8c2cd84212566555c99a85cb0a7651040aa8381289e553c93389a103f60ddc148474d8ebe118c556473594be43d229dc53b02aa108229dc6e524ce2b8c2e683770e9a166c29d84212a72553c50687348e9b4bfc20a88e70e991cd61bb8a910e69283697f9329265601ac9dc86e1046252fa39aca0d0dce1cd256acad507392ce606080c701763c5215fc2bf00452b56aa883a088430df4210469983022b1c0b4912a8843499c34c8ae30b3617342e5842115522684a0e8ad505c1293e97f93b9149d2b56a998137271e551c3b1840d15a9108657185cb0b9a166c34c8441081a10849338aa90a7202c409b8b3586fa0b82593c4410d764cbc222841f07912c7e39e83c895ab57dc3df46eb908628c456a815d0dd5045e08b96fa963b05d40b181791e391fbe06187ee81ef00f4a2f807f01ed2c6e0bf81811e952c5e82a817d1ea92c4e35f82688b0b19ec2c24ad995b2432c7f581a522d12b665898ad91fa92c4e0cf819922252c3e80391390332439257dcc0515f31f6460b4af58332413a56ed011228a)) (q (ReplayFast.packedGroup 6 0x2f415385c8817b59fc1d0837d01791bae0aa8cd50eea12e205ed67f07420da415683a306ce48bc15381550b4a168c6ed94091bd21bac5a6932f1b22196c45780bd0dd211a45758b0e915f29246758c431bba1da46a988af11b92d362d1922f1bb616941b394091bd21aec20e81032512007c00e807100de198c0eb92ab0792111a375c5a3245e376c2d282ad2cfe0e8c1b394090d5e310423083370a1515261218b43169a15245b142ad854e0ab22e4c15515310ab615695aa80d301a494444b989723d440bc91348973058c0b68f64855b0d9425c825c854f05541568bcb054e379c6fd8def072a0e1c97f86eb1dc20354b2f966d057a11f417095330b911bae6fd8def070e0a9c156926f26e60064ab145c98b821bac2e443e5a5060f926f7c2a71bf6379c1568def27120e2c52742a7855a56ac153882e8a5b33ac2968dfd1c03052c0a48bf69bfb455c2e1877522a937ee6fd8dfd1bff03444ab4dfd9796055434c4dfb855a37e61be839a9ab7052c0a48d5b17f52f2ea648bca9beb56fc7474bcb979637be1568ab786fa0e82156c5a50b460ab49c492c7179603444ab92b1176e37bca009373094225643cf86bb156e4a043318ca117da19b46d1cceb1783368c3ba8bc09bdf23146f785a4855b16946fa82ad06ce37e42aec55d194137e662084a12aa537d615685a506ca37be4ac84a10a81373e00b8102855b055415688c5130f371c34c42ad8b4a05541568699130e12844ac42ad82aa1a641d185a52682005c4ac82ad09420282507cdcf141d37b69e392610cc937ae4558d209bd30f842e34de3850217ea55bc3bd08ce0c1a444c243260a14261b58b0688cb1d6c2838ab70a12010c44484648d7b4f3c35e92632515224e1fe88931b51377e45c8a2c97db2fb467587cf27910976930825c9b9b42247c1816522a5368e84687712121349e6d1816f0302411a62bc7750a45290611693728bd71f342f5460d948233545a287d10c1a15546384485890a28a2520c7d90f9a349c2aa8c56945b33ac4558ddd27c2527a45fcdcd1482440c16e91da8fb71f6c51645ef917e24cc3c8415d82ba17ba621cceb188637763e78d3d0aaa31b24f9cceb13e6310a25ac4b5251127ce4f987cf061e2eea624cceb189259146d54ddb8e1e1c7438b8721284937663b981dc9baf1d6cada850a97831dcc85b4bbf97822efc3ea8baa9bab1a0c76a4d999f36478c11d91d28abb36643e7855c9ba30d946e34dcf9b9e05ac0be90469b9f3c940b38f48962f2c5c0b3816b1e65373652082db05b243b26e4d08902fe3e0a6e3d289020601a4abd4dc5a10e05fc7c04dc382f205d4787404d842e01324dec0d5137936fe81b907705ca4222645c7a31916574264fc12f024e426a645d4d904bd2c968c1919103fe461257ecafd19162c9255bc7090e1e142254fca9f02da05a47924a9f9e9205fc8234a9d953a2e1c2ab8b90953b15a42a88ba0951f2a7c55b8c9e8a5b139c66944e5a25a05a482f415f889e2c720aec15d1e5e057c828415d82e205747a8412d89ca04b42964355804e00a4836435186a22a741aa448794520d5c1a68487151d14b68d081270256419a295c52d0a5601d26dec037006a3f3256bc64915ad36ee8b18f9302ca426a6dcc3fd07ee481a6dbc039006a403a6dad03926b6430a301c60320de0b1c8444db3a2c242640b28f90838f07040e34db19b4a47b26d6c21f03ad36aeb458cec9b530ff42914b2595fa2c926d2d09b059647326d1d15102d2421a6d0d69b2531367e90784e122192d765ae8cea9b3b04a481c46a5a0f63dd40b29144848f073435282469b3707347b9455d8a9615746664af196522c044df8af093e71f3c4f94d998a9615746644b699eca05fc8334b678f9e30ca537cb690f961f3c5b3460d959634ac3068c4a86ab0d545374b6996d61f545b44351953a0d445844a9d86ae0d341ad8a9c9aff1f443e58d1494fb1f2c5b1435d9afe0d741ad8a7c89c71cf432983c289bb1374271910a939f273c5b54d95a11e05fc7c44d379a6e420a6c9d12d02da3d7a6c8cd9102f2058c7a34d91a24e05b47ac4d859b0a05e40b18f489b0b36148944d8f9b1e05d40b190469b1f44a40b4905a9b1751f40ba81791e4936160b68f5a9b072a6419c88e89b0331ac3e68c6e85670f441594a7b8e720d5c53d4445894e1ac42224d7f96d60d5c5744d758dba0a326b9ccc903962e1a6b8cf7702da451a546c7cd19f529ee2ee81cd151928d651a8d7486a30d341a88a7a87b71b6c1ed86492c5d35b60f8864b2bf135a646887889acb1f1c67d4d618f8e33226afd20b2412137c883461389760ad439c86129abb32a43e68cac995f21fc31c4cab99561f4c6574afd86b60d5457e4d5b86b60d545804d598c624f0222bc3d108ad35460068ca09a9f1dc43b991f49a970a8c951935f03c218945ba8df6947b1d6439e94728a7714ec51e4d45810a10fa601c1e111fd13de3d184f6949b1f2460149eb93d647ba51ed05b1eb605948944843947a29347b381731e6102f6518884302be02f269bc17f1ef934c6909877323dd1a2634086890de534b61b089589a43457484981651f19283e7c0908702ca4542457ccd5115e53a245cc66d117202f24efc9df141d347e680912d035242ea57acaf51f7d34461558ad0896b01c403484b480673c9c0198f6a90a3) (ReplayFast.packedGroup 6 0x114435246b59baa0d1a352c14300c22a6415183a126821a5616093e488a30dd403041879876061c7fb819921a9061e0c381851f95023e0478152828711440a187230d1e018419f856186c256aa228c0610672050c342867d190a4b1c9c483910ac25a9437a41438286018422886638ac24ab42ecd38312b116fe06c92788ac30ddc6ab895888a3050cb3a95aa8287050c1cb938900c20ce419e85612b5a11cc144845125fe553c218456182861144adb806088a31144696806088a3050c1cb9389258e018419c84510da64bfc15691052b6d11460a18395072e4e24963901900c20ce419e836106be1e8c2ce9105019626c4ad684730bf60ab437d92b1110e1ab4914947702fb05f42df8cd508a217643e38c3f1b9105f60be85d914de16ec2b08a1b215e47e47d28a7123a9176666a84510f8e32922cecc6500c105f67cc817f2145050e0be925101ce4fdcaa7814300c20ce419e836100de17644ac417d80c20d840a189592a9e0ce419e92ff0cc62a2434a83931b1605f4352932b0b3a1ad42e08bd88d6b0e045068dd919d51a96474855f0c1a064ca9c8b688d2b2564ab183a08cc72564882860d25c64ee429b414380c20ce41b0866305460e8437d8695158a17040a195c88d2b1bec112965f0da64bfca8a82ac8cc7319c030460d8abe23a40c981a51719157e6e18b828a931ba45d1452d896a1dd48f844b58ee61dc48f64487ac7e46720e2c711295a071223ed0c3031a3f8a1efc0cb0abd0af63b8877523ed0ab637d944b0df10a9e80d91030332457212ec775025e39a2117d16b1f360594852417d8eea31ea0b0cb1b1e4e05b48244119aa864ac2069c6d10cc102f64aa906302fe3d82042c379123901a61068207238101860aa806100d20e641c9808529920582042c06101a601a41c9839902aa08bc937801726821a62034c06102aa02f412e82ad02324b1c1cb80d72562021450782a725fe239c9dc817d24621c240349261250a49043008889057a33542968bc0857b1f645a28a29090e170c6d2406986a201a4690417d82320184153825d277202f40428397055a4eac0aa80691a42356c825817d1e990a9e042811900c2035c9588bb7072e0ab405e81550b4a168c153895924c2233c920860d14590a9e0308119072e02f4153408580c2046406b938904ba02143d092ff16b6517c117926f26e60064370825b88620a42042c11900c2035c1cb80bd0b4a096c9379373014e021437189590f3e4a1435d870d0d2d096e12d87b112b1046615681551532018412e839d057a027c00b815507be4b8c9dc811887bf0e7404f807f05c10af6577825906ce1aec3cf85a52dc21b8cb4f42ad80c20ab406b967e855b097405e806102aa0e7415e8d852812055491786eb0b820ab425a42bd84b2371a12ec06102aa0e441c4869900c20e241b480bd04ba502414c837d245e16942d189591bb6233c9308de92482183445742a7a756256212ecdc7045f0a6403040bd85460182034c0690cea20a41b58afa80d34c141b58c1118250186153806902aa018405e8395153102f605e806900c20a9c0aa816112ae0e3c06c8ee12aba1da411792ff0f7e11f453388b919d622ac55887712a8636ea117c05902aa058406580d9271216944ac825d24c2321c45c822f1bd502f60348061054e055405e8a98855b11a417040bda712255c09f80bd2cbe0ca2034d4c900c30a9c156806100d2198c2a482bd156e03641c592ff08fa0f7a296c7730eea45fc0b28faa87bf550c29642bd855a0a9c03080690cc615241b3805902aa16942d186a501b2032c1c582bd265e321a15ec8b9045e33ac6e6877321523e7c0b2916e845f22e43718c8301220a3434a822f057a0f7a352c2a700d217222a4c15507460e6c50780d90d4a321c930895906f61522352c8b919d622ac3b98ab08cc70184156866306ce1abc22985a125c61692331c06107460e6c38b80d9017a1eec610406980d2018232ec92b0dda2b6205ec0d90df6308c065806b00da16942d18453121a1ab432e4061855a0a9c05e86b511ba4e2496392b10d4a018425b87c507164bfc331852c911333ac44487750ee648723e2c4b702aa283c2a092610cca22e467588ab0eea36ea030c6a511ba1ad4156965f0da61c5c1b3838b00c2015c97f969108d25a4a38bd6750a811a9646e92b1258e4e2435a80bd054e1c5c352838b25fe198c2968b9308d2293a296c1550a591a966fc86b48a5b22e4296454982aa0d443528db30dda152238bc6b506fa37d2383c357069a2a6a35ac0bd055a0a9c0aa85a50b4623749c492c7176e4ac40de8a4915d61c1c25b8b4d07161ad423887c50e4a1c5c1818c43265e199445c47c59bd22f2c28586631b9a1da445c89f28d6b29243e281550cc622e456c885119d61dc42e187750d6a456a5e5cde90a16198c3b488b919051f169e392c11bd20f84b0e88d726da1f14b254b4d949205546f692610cc6077c6ef4707854e0ab42d28a49258e4e242d186bb0e0e118430787aa8e0f169452486bb0f3e168c0aa8ca117da2d343319281258209fc3834b4d9172368a467c6bb0f5a4984384870f0a161184467964295d70a9c15680bd0b4a23749588a49176e168c3578c4108d211843d8838b15d61c3c3d54aeb94921abc6f4850b0ed230f2524c15506ce0d445078dbb12b21dd425084cc91bb))) (q (q (ReplayFast.packedGroup 6 0x444047378002556212fc00104bd022e000808a85a70004169432d80020cb22fdc0010bf51c9e000955a8497000412544b1800212c20fbc00103ed1c8e000969e8e430004ad0471580021e12386c0012591118e00084628de70004abb46eb80024a2a36ec00128c11ad6000945e8d430004a1f4697800251a2347c00128cd1a36000942e8d0b0004607467d80024a4233ac0010d2d199e000872688b302a422c4651a7722e1a2f4c7c9198d096e12d92a88bcf21fcacc45799b5633aa26dc4db0af1179669e85871a2d16763e98c708a7705743ba853a8af3346c2c38d428a5b164c64042bd857a353c90e44b5896a14b490842b38ea20aca09dc00102764cda287cca72c15136e2c6866689532e3c6228be288bb1174870819503223f5a22ed121237509ae4ef826b1a3e267486244298f9231821f2c1971a3d0f3e1e783e50346065c0d58fda87cb0f3c6859137033e40121e7c3cf07ca302c89643e5831606547f243cf9a1646ba1e5c711125d0ef601e8cf68773051c32842e38e6e3172135c18b1a01094e36e8d6c848b094c606420b8eaa0b8a0f1cb7511a507661b5883281fb2c8434c409986be1fda000c0010131000e6048c330faa30d2000c6b5000600041db87150d0a19f43868aaf0ba2173c3d584a70f7a0ef407e41178f8e30d2001c09903c61c54390811703b2000c2e596b72d7d000e0f18675008600fc2d580010bca1c344168003094e091422e86a1041615941dc965b1485082e008800f03c617944b189e90c522772001c1e30cea010c020803f00020edc38a868511ba233c26d820b00061f146a684cf2826272a001cc2b000600040158f0b1c321e6477f41d983c6045c33a86850cfa1bcc0ec4245808600fc0f18675105a117435080410bce26ac4d285790a2a504a0ecc11700020edc557803f007a09140ec84291caa38440c68dca848b00f402183cf00020edc55781e30cea3c146e9842912a6265208bd6e109520f2c08b88fd00020edc346867d0bce17a413592dd07ca172c34287150f7a03f40f180010e42091426b859d027a143caa5459d83c617942f388891be509ae34287150b961ef407e81e300021794122826b110d12a60f185e70bca196c08b93cb0d0a16720ecc1e30bce179421a8c5b03b2318a1e5c5d707961a1433e81170de600041db8aaf03c612a478284290e46221c07e859907010f2e08b81e30d0a179433e85e727960f2a2bcc1e30bca179ca7844a983c617942f38a350f8a20e42b2854f188d0ef60f185e70bca196c0008245099e2224785424583c6248208bc117048a176c33e8df703c6232a122c1170d1a179433e85e9077a09f4b0994b304890ef60f185e70bca196c37587c512a1045e2ea85db0e2a1a141de859924ae1efc9bd868f299248bc47e85db12aa045c2bc84a926451a3e2ed88fd03c61a342f2867d0bce17a432d827d2c26507408b92a529b61bac58e8cc90f8a32f44878ce6877b17542ed868f299248bc1de890d12aa12742d4495583c617942f3865b29b61332486c001076e19f496e85a88d1f03f42ed868f11fb129c13e48dd807e010c0f18675105a117435085e5119e353441c8a3e919f20b40f18675008600fc2f285e713f628ec52581d90d41143e917850e91974d2c98b48afa45e03d2347c1e32c8a179c2f2865b0002248451a868e9113591451a4887ac8a3602135c3b904d51f160f185e50bce336c3e2487d80e24a223e2c1e30bca179ca794799899e1e62375c6eb00011c8e618939118d51c5e2938ba48dd7133c26b8df08d1f23f4785445d800217944cd89cd077227e2223cccb18fe33a44878cbe848b350454b4031806256aa0f1cba503c600041db868d0cfa111c38687ab04f9078e0f1940903c61c8c38b86eb0a5e14c438a870d0bae0354427824508ba15bc3c5445d82aa1174342868d0cfa1a3a391c1e300020edc33e85d10e451c5e3758b6f0dd600041db86850cfa4c54ab280fd04fa165496e8b1c8d1f0d7c64541e38e2a1a14347870d0f1a1c5c1cc81e3071e0a22391d5650e451bae3758001076e19f4ab287170b961c8e557827c8e2f19f4ab287150d0a17942f3870d0f12176c3c6841311964bf42cecd6b04f915e62ce85788dd700041db85cf155e1ad6b70827c896f017c02c84b68d4b2cfc70e816f1c9519d602f805d2d4916760b181791b0d1586a578c3c855b1b4c156425b853e096a1b1cbbf0f961f3c5de417d8cea4c120a1c7d5183101860a1817d0e461a3c0308363068a11740be806106c61c8c347833f06ee4f3c4ac8685253e0aaca6c8ad088bb00041db95e12bea2aba1b1c56100c105f60be836306c201820bec17d08b90d8e030859d27d205f60a1806102fa55a4ad386bf06c601840a1817d2b4e0d7c040859d06ee5ad443e417d8286018435286b506c223140be46b58d4a050c030859d06ee2b5477095a5270e03cc9fc46a5828601843d1945f2b620dcc1f495a500d6293c0308373028656c41f4839f06c216764ac806102861e8ca2f859c82fb0fa492a95a48287050c03088a10d4a01841b0895902fa1a960a193e900c105f60be814308bb228403044518daa1a5c22e86f882fb050c03084510d4a0e5c0be81390202519416086b482fb16943528397094201841b0814308a24e241ca93fd046a0d7c0eb8c65015a11a4958817c8d4b) (ReplayFast.packedGroup 6 0x26ac00589a90f9a1f4c4d989af07025b0c20f4309861200344cc8569135d0d3e01e803f069d0c2601f803d06120d3e42780f48613003c02c80a10016016c0218015007a00fc02f81bd0ba219540068477078a2dec1848475069e13ae52c856913c911d62b58a6c866f0c244e4859114110afe0d290ce801713ac02d8059037a213c005429d820200440078151007a00fc3a9850f108605c419c949882b7158c4d8411583223fea005c2bf00b2003c01e803f0016056c05089b3053a248c04d8a25029604520adc2bf001611d412b8a32801711d419b800b09d6256a005c03d007e11d4170836901ea15b40ad804309d601840058a2b131e23b491e881518ca25fa275c2570aa6056a23ac56302b50cde01e803f06f20b82145c041007a00fc14590bd031a3f72145c041007a00fc294415b807a31940ad41d78f9e258a0adc05b00b20044007805d057e11d414e837924de05440eb815b13222524006898d02020ca4494830f153d075e491891f12060034275415b88ea0de415f815b14da25b40068a69137e27c20adc47506f2010c0eb828b0eda0034005815b145e29443a785812cf10a2e02d805903ae06f401e8011001e054401f806101e9075e01e82a300821b5c145868308ea0a741bc805b0086004c02e805f2cf61a2c337869109de075cb1d8661066e188a35bc7cb01091a464b4899103962992294d0d11fe6066489244eb920e072c48d429d84560a7436b89348987010c01f9215222e138490d415b92ca00344b4414f93121b6452580430022003c2cc89fb142e056c1e8890f029e1dc48ba447f808600f427544798b363092085c803103251140854475808200f4b354423808600f401f8a10857f597c36986d9007a0174151837d268503ce07982bf02a110762ca858b1a8509fe6ae8cb083eb58344c981911425002629481f5122204dc9e395c90db64f1c960821903ea244409b92c50f0209fc0048b9508f109fe23a86910e4107d69e381f50e2e57220fac4f109864b043b286db2c5609fc23a81f5084509fe493870f04fe4dbcb2d854084ff1c749e392c10db658744ea841d0d6e11fc13f86748a534f1c20a92c104321d9436d962b0a52127c03a80ad08ed12de01e8043184a5b0425b48d998262d8c1a58ae08e071ce4381482faa6a199a354c7a10dc20df4417822b053223642fd86a904c9208e4118a62908f068c0ce91028dd71b8c4d140918dd6024227dc0cb2cfd022e04580b089ef13dc4234177a2a643f40cc901682e744dc8b2817302ee414c7a9922f0d6a03d223cc47909f64e3a4d8c56901092696369949b00c214324cec06125d5258e00681e092af03b49bc492581ca4d02237c46f0d4d2476aa187172499185630a846f288523fe23484b091c31c5c16148b3843a52ec39e832887a7098c5338a6b07a51e9620988368f2710e4ab4474188c21a9a39bc0e727ed1b7611289328c1318247ec46d5837606e403a45658b1a06b22a9c6d50aa615944e846d59332153c4cf466f84ae567c13e454d93e21534512463b8d62107436a84a10dd60934a534611879217d600d95668a3b134428e45478fae331a273ccbb0a8e31f223cc6dd25350d3e293838083c33354273808483b325f439b4085ab5602145ee836103b233640428bdd001a4da466a87110f9a19ba0ecc08517ba499c9c28cd700c214344148cd2810b2cac0ec834f03c2021466841e183b2336423c8cb50bea335c36b8ac50c864c846d78d1103c22e2455a92e926365a8a2fac1d919b20dbc195800d123a184466887670be911e60ec8cd906de184466887650e82334c23c8cd70beb17d44628ab48beb003466a82390c761a8c667447991661844668874119a61b443b281d919b227644e989d70f4a2b14b6684790c861e4c6678d1118ee2ad42fa887291671844668874119a6076466c874f0e862e246d78cd48e830764492461183b202141a7c92519a5021666081d919b21d2c365832b0e020d3c1a58cd7156a1e7c00680850de5076697181d919a6597c5c48cb506d60764669965f171204244598ab528de214c41e9267110233522b9c75f2c3d076693381d911c20dac5c441d999aa1cbc15b879d24624b8c9dc87410ebe32d45c48cd10bbe1b1431785730c22078447f8ab519820d2c0ec492599b21b946a88bb291c333543728841124922ee61c8551184d22ce3d0837d0de51c36632967b08be1c32420c00d00c20e123bcd32d094e35ac39f88b52bee1bec3689573081e006c330806b24dd18ee368863b28d51c8e357879f265a2b6c6b5873f0e4622d22b9d2f111c222ec42088b30e5e0c3c44087790ae52556317890e92a75a0c9184951982e1f3c60d492f86de1a8a486c14918bd23f6371931e91bb56945aa48d3842e5142467c37528220e823c2c83d110117962f2858d0b2633e21f2c711060109ae4ef83e504d514b69ef8784851f0a3c296858d051d1bce4b886f308be4b0a465ccc717ee33ac4df8b9c91131f4c66448818e9232722cecc730b3a31b243fcd7317b512a62548cea90732bb44df8b1890673d340c78f34905b4ea463a44dd9abe13746cf474d86ee1d32296c5950a591fde0768b4b268e4cc23e2c0cf26511efe5d883a2800300046f147bd800226f2228c00108a113de00084f68f330004684424d80020932183c001060d1e160008bac8ea3)) (q (ReplayFast.packedGroup 6 0x165c00441ef8da2191c0f8939c80130f840044013952a229c18f875d06e60aec3d1801303de0e8410a83c50f2256d404f86f1135a07e4a5841ef81b204cc3d28c69082217444704013802607bc0dd891d063e07bc3d182a90eba0aec3c895b5135a1ca4b7241ef952a004c09988a7063e0034ad893fd03de569c5db803f0f220ac6686844104f90aa61b98a9500260abc5db82b107bd07ce1a38341072e3752009c01318d21c5c54a927127f9004e1548a950f46004c38b86970225004e18f83730742229cad882a907c62a543ae800d05761e8cada89ad059e34349fe827703e603b4ad284410d82118c9598012859f0c7c1b982ce87c70ac40f242a9914e0c7c1b983a1152a1d74038813712fa1e4439e96f905510f1609b829c81e70dd414c84430d6a0f4a005c00b01e50dfe00586d4869f002c1f1433980162b5a19bc00b0a550c860058d68863b002c327431980162e62184c00b06390bbe005849e855f002c25642a5801618b214ec00b12590a2e005957c84db002c30d41eb80161bda0f2c00b0cb1073e005896a837f002c692416b8016259a0afc00b12c10576005895c82a3002c38f414f801609b204fc00b0c2d026600592da80eb002c4a6405f8016252a02ec00b128d016e00582a480b3002c4a1404380160c8201fc00b11a100f600589408047002c157401580164a1a009c00b004500460058074801f15bc005c00b00b6016400a81bd007a00fc427837505c1002e00a800b0026003c00687da801f00440078151007a016c02c8015037a0262009c01500c2004a020c4670f790056427804300ba010426c801500b60164008800f007a00fc211805f28060404937815c8087017402084d9002a016c02c8011001e054402f85db00861254050815e80bf016c02f8af30a722a64add950280bb00540098011001e00f401f814f0b9605ac02e815115e6079434c809f0fe101760b5805900be016c02e94c3002a4e8a0b5c01500b600440afc1010022003c54c815f02a10576403815d0ae2138486d414f802a010426c814f002616a42ed849504f90106427801500b60044080803d007e0b8402d80590082003c02e805f100e2a6434c816902ea530c04f9275070e0a2c85d9123164a08e44718d8f05ba06fc0e7810b1021057e01e803f1532298c19c860c8087004c2e5814f00160164021803f00be12cc996860f0b51053e00a800f0022054c01e8099807e2cd200ac0130016016c02c8011001e005402f85cd0b9e2bcc0a9815f0db21ea4262814f03ca05ac1cc80990f2223ec4c2416b8db21e84009800b00b6016401e803f00ba017c32e87c3071e1ee43fa865f079626b204cc00f0022054c01e803f06fa0e5c1cc88510132349a0a7c0130b9e057c007801102a6016402d800b00ba017c00693850fea0d3c0a78a3106fa0e5ca9f414f8026173c0af9385001a11e4005814f19d5057e007805900be07ac00688c502d649bc593856702bd07ae0f281eb13da154451041eb8ad21f244f8416b801627944f887cd13d1057e00589a913661f344d5414f80261734005814f138902663ba84aa8027004c04c805b00b206f41774013801e0164021801311fa028404c805b0022054c08085128133004c5228043007a00fc0af85070022003c04c88fd02d6054c07a92572d761c241c587ad03d6161c4cf856b144107ae4cd855513e905ae021803f02be141c0b581eb141105ae0218013013223f42c983188133004c021803f02be141c00584b70132164c2bd8a32813327dc2c08a088027016c02c8011001e00f401f830901420cdc009829d01e9004e184805f001601642598337078a0dfc4ca800f0142057c008803d007e004c1dc84c302d6433c7a081510136242c402809882d7057c021803d034a40b2009c059078a0cdc00783090142057c021803d007e0e2c26e801302d63d040cc8f1a80270f1419b805907220054009800f0022002c02f830909660dfc4e1837502a2107e8bc86ed22990dfe0af80430022003c01e803f244218242709029033206948bb837f09850f1619b805f0016016418484b3008600fc0af85070022003c01e899b136e27ec3048483205606640d2917911920dfe1ba8150866f010c01f815f0a0e4bac19b4309808600fc0af850706120dfc2c3859113750dfe4db858b13e90c2601f803d001e00440a980f50086057c283804106120d3c8be90cf22ee450c7f784e1034a343c1c7837908f645621a7c14b029225ea184c00f0022054c4c5837f0e9a0d3c3ac830886ff016c01f803d01ea057c00893ad069e0404289805900b6017402f94c314820d7ca038345868a0e3c1e5434f8016205c1e28a6085df2bcc021803f02be141c01e845d0a1e05d426882ee86132bcc021803f02be141c184834f215a40fc85a84e10ad228121a7c30901f64e9c0f2893d0f922512184c043007e057c28389cd136a278423f83d1223606944a7837f24290bbe4e691b509c2438a0f2c00b09d5057e9758043001e0c2402c805b007e00f4008815301ea06f447e85d102be0bbc0f289c882bf2bcc02c805b007a003c00881530086017402f8513069e530c8bb91791fde23140af434f808600f40a58169119a26ea184c05b00b2003c0508309069e06f42e892eb001e00440a9803d008611dc579851305de15321e2c00b2c8a205c52c43098612) (q (ReplayFast.packedGroup 6 0x1ad2072c2d50bc6177c01e8e8103d2208443885e109b213d408784f91dae3b1cab083d91d96112c22a8dc1283a1f14a51404785aa178c2ef803d1d0207a441088711afa178402384d909ea13e40728ed71d8e3b64ab083d9082a3b2c22584550ba212c46e0404785aa178c2ef803d1d0207a440d8039245e37840138d7d0bc216d471380e108b500f69178de1026e0b5402282f305f20bec17e8ea51d76049472380470252103401e82c30a723a4c2d585cd0ba21db476b8ecb062e1ed4376884d11821f7a094cec10b6a35f4094870f05a504a671381290b9a3b5c26b853f03e104a60228d7d0bbe177429982c30eda1a3c1f683171db232bc4244047824a391c1798ea505fa0be49178de105aa35f42f085df09b213c427c86671d8e04a476083ef07ae21b442c84d7008d04a627881371afa10340948ed90d1e08642fc95c926b20a2c45a963c807b085401e4129804e04dc072812910de02cc42580110626084c732412989f23b1c01d804501ca0fd4ac44125826e0bec75d812503124f74713412589ea065c76b411f9afa080c10882091d023b6473282f905fa20ba072c5e10bbe136427c8ec707ea0f5a027c201040a3a4c1368ed8808f04dc2f085dd077e0f0449f84a507da0fec2138ecb1d8e3b642e880d90c0213e40f2943c808b0114723811f1c0e04946f0812b124a3a92022c0e5008a255c703811d20323782022c0e5008a3a9409381211bc24e7c70340459c4e011c0228d7d0bc61784a648de102520384768804f117a014617b87e2809f0394a088ed900a2013c2ef85dd0c7218dc3b68517044248fa072c0e51da204a40918de1245e381a22dc70505ef01f403d8dc103cf1ad46cb40e581ca381c08e94091bc1039616a8047008a013c2f185e10bbe079c6e082f701ba03b40728e271bc201f409387051d4a206c17981e91d010bde16a8051009e178c2f085df290e50ac26c8ec707ae21bc40f81e905ed079e028804f0bc2177c06581e7290e50ac26c8ec707ae21bc40f845b05ef3a041798ea5245e049c6f041e780a2013c08d85e30bc2177c00f8017021e03940588de10896049c75282f305ee3a040f3882110e20f5476384070dba24da22dc5e30bbe079a22cd03b02ca3cf222bcd0f0343115c0d0819d1f9d115e7f281a72189108e5d281e087c7499c0f0437f8d8e1b24658405b8f161e3410f853106fe016c1d143e1a81253dc2ed4113a8761d9caef8c79258a5874b04867d02250f760068c18878b273c5a843618aa20d842f683c5015e155cb588cf4878b355c2ab8cf486c315542a88c368613161cb4342e9a0fa36449178de700910b9e3e88084859f1cb4397872b16590aae2b3855503e10aa63b08061253109c63b9905483df2d5c4578b6e83971c24ad441c3a5c2139208bd5e90005002651c8b448007002461b800324ce0df461981170fb24bfc0428c2f2d6618bc4ff411780124b8c61b400980061f243e68c35001a30ca001c003186200244a98c36801330c400186af00120dbc08b400983962ddc0e18bc5001207bc6164009801230bc3658003001a30cc3a2926106921c040f841ef9862000c58681cb16ee070c5e28009185e0034619862929da2a8415587cf1862000c58682b7001230bc0068c330e8a021417386711839070e0018b0d25a20dccad8836128f630b455081c32539072e001800d186630c435781cb022f1c345e24003801230bc08b8c330e8a30c400181ef186e0df454396b3184e307436683d11a96116c0f841ef986a0b3c08bc0030cde30c2001cc35000602143e58864801330c41748c3704e20f741548c33078a02140f7837f001230743678595022e1204257830916ee072c92e8bc511e207c4632887708361162184c3092df1045e15182a918661b4402b81168013002424e8eb6878b0ba461b82a916cd0ba613887652c3d09c61388573186d09c61548c33022e309c15482e9118a2a84398849d183a1b3c13889ef17890ba61f08c32859f1f1c61942a990ca151461a87cb0cde02120f8c1f9059e0ba40f88ccd010a332c1548b872cbe151a174c1f905d2333416782a90ca10ba61678ccb0bd2095c13e82cf859e2ca41e2876d133a00b41a481f917b60d945598a7510aa4bc41e296b324624b8c4a98c750ebe32cc1748cc6878b00b41a481f917b633343a187cf0f9a021466386af16520adca62882c805b0f140fc83e3005a4ee4666402d83f20f140f8802d07c50f1600696751992331c1e29675198e00346649261198618c40fc8bdb2a7e23141b48b2929da2aca1f1c2a9170d0f7e1be95ce878b1f3466641f99aae332c1e28ccd0706223411881f9198e143463282a3134a4fa497f859b26524b2c035843083f30f140fc8ccc85d30ba466243c587be331c21193690e220f141f1442386c20f8e3e48cca87bf0f7c1b0870d0d6209f21f0c7cf01090f7e1ef82c126d10f7e36b837511420a8c0468152878b003495d8c8e859f0034664402d999617a46658d61055e00b2154cccb17b60b541548ccd10fe07c43e4866f198d0aa65948ccb078a0dac1678ab328de214c41e82a9150e32cc084888124ce3322167c2cf03f230a46638a870da60aac3598bd51a2232cc98784810c4a1d5463a84190b22115c9ab8cc4878b332c04292670faa3322167cbeb0553331c0fcd267111107c635b8cca8013) (ReplayFast.packedGroup 6 0x3c601c8e07030a063471387371b81025e0278ec10072381c26c84e124b23b1a027c0971da217742f0804f07f2133c1df40e180a6391a04bc04f0bc21774a048de1012e135c1df409781c23b2c20880f71c8e050406c801103fa50246f083fb07de025c76c8ec710360d3caa688131d4a03c473240f781c2014c76540e1a812378402785e10bba135c49f40cd83223b5a061ce4700fb061471340538072381c0c2818d0322389c6e091051dad013e01580391c0e219c42f881f009e391c03e83ed00a60fe41fb83fb07de3b447658ed91d8e030c6f08095019e0142061c0391c0e00dc2f185e101be1f8c0c68077084a370204ac0391c0e178c2ef813d03d620dc75294851d0101f60278e4710b600ac02ac0391c0e00dc022818d031e370475d82791d26030c02a820105063a02028c18d1b81013e433881f0056025c03e804f1da2134c6f0813924a20144713404f90ce207c04b885d0ff6216c01580391c0e00dc02280951d96033405980d70196034402a8e931b82365c027820708563a04732823911ad033604a8ecb0282219c40f809710be21ac01580391c0e17842ef80cd1d8e11345ff83d51dae136422585cd15c6169a066c85b10ce00e47038037008a177c2ee840712de07f402a80bb018e3704749893b12f2057410d8ed91d023a940db8e64812b0504433881f012e217c43588a50072381c2ef85dd01b210442e880110a7a0b0c0fe876d09b218e45ff8ed91d8e0d3c41b8094812f00e470385df07f20fdc1fd83ef1da23b2c76c8ec7028203643d2834f012b55347408ea5179a399203ec85910f6217c435802b0072381c01b85e30bc2177c0668de101be1f8c03b807d1c4e03846cb8079012e02546e095ad0196112c1ea8ec72a4e109476b8ecb091616ac2d792b11da10386066885b100200e47038de10bc200ac42f80370bc6037c3f1844900fa389c0228d7d0d6a569c6e080e1027e3a941658e6504aa3a4c10680b900a903861db807d1c4e569c31595692d6235f435a8dc12b1a02ac58e407d9bc200e46be814702ca01f46cb80f71b81033642f802b0072381c01b8d7d0bc61784a2c80dd01ce1f8c17b8e2680a3217c01c8e07006e35f42f185e101c6014201ec1691bc100e601e803912ae4e7c6f080b782d2389a04cc0450a39011e3bb84010bce031201ece47245e05d46f04039808e3a04087813505e23aec05b8ec1007207f410282011db23a4c04c80d7019a047c7234039a45e378401380b71d82043c09a80471d0200e401e8ed105aa01142f185e10bbe07a44108819103e21c4070821d024a3a4c0948ecb07fa514c3f68d97016602ec3f98dc12b163b1a094c40b01b60562092c10f01c2087416a85e30bbe011c74081e9103248bc6f08027016e3b041788ebb007200f476880452b2e3b2c205895f02b2391c067811f83263702070c2d50bc6177c0238e8103d2206c40980b71d82043c09a803d1da2177473281d1047203841fe84011d963b6404f82251d261cec11d8d9681c30b542f185df008e3a040f485dd021e48bc41088c3103e378401380b71d8204d401c803d1da201143f680b3054a3b643b88638816f038401e8ed107f2011c74082d50bc6177c05b8867103e07b2087c0471d0200f476882d50bc6177c752820303d2206c42c922f1bc2043c76083f9016d043e16a8ea5008e3a0410185e30bbe07a440d803d1da2208446180c51db248bc6f0881301e2399420785fd09e600841e440f18bc6177416581d281cb088c04c40c58bbe17743bb8211080218e2023c2f31d4a00f476882d5008a177c2ee80471db21ddc10884010c72230c4268316816f17842ee84d3077d011e1798ea505fa0be416a8d7d0bc6177402380f105fa0be46be870f021e031405b8e93008e08641798ea5007a3b4416a804500760fcc08f8ecb018e039476083ad2852399491780291bc20b2c93d411f8826257c72380c301ca3b04b08843902f2365a087c0b71d26011c10c803d1da201142f085df09b213fc763803b07e60f5c435922f1bc2009c4d395971c8e3b2c209895e816f02dc087810d013e3b2c09284ff09823b1c08f80bb018237041de8d96824b011c1798ea505fa0be416a8d7d0bc6177407840b7808e0bcc75282fd05f20b546be85e30bba02dc078c6672a6a48bc7328de10596074c4098845062502de17e82f91afa1c3c07880b7023e03167638409076102de17e8d7d016e3b2c06282d31c8d02de10c841312be391c05b82751b81047e01e8ed107e600ec02382f31d4a01146be85e30bba0394760832d1cca48bc0148de10fce0b2c4c040e5807a3b441f9803b008a17842ee802b00aa216c1df84d301c348bc6f0404785e63a946be811f041208340788e651d260cb413b8ec101c2011c46b40e1807a3b4402285e109b2043404f851f1d95011e1d9824a807b04dc01e80471d020bcc75282110412083476c8e651d26105441b829b11ad011e01e8d7d040607fc10280471d4a399476c876909e213e41768715082a07da023c203040a3a94ab68ed8807b48bc6f08027026e0b5402285e30bbe00f4740803903d220640238e4701ca03846e080b70fca0fb429c81251d960fdc1f883ff1d823b1ca108ed8824b507c0ca8ed681c3039416a85e30bbe00f474081e9103600e49178de1004e17849388e2701c21c1403d8d971afa))))) (q (q (q (ReplayFast.packedGroup 6 0xe441cc8397016e02cc01780d7018a40dc06192b124c2003481e928d0eea40cc1638b44818b0e441cc8397016e02cc01782db0186003403081a9211d030e01780d7256209bc1cb8399072202ec19f83cb0546176205dc29906a102de843909305b640e2059cdbf016641e416e903a81670b6c16c9034815709b404f85d28147025c5a2409986a250040b040978c061bf203ec70907c901e69c68b612c8a1f345a2834d182d011e0a5814917f100ce4868047154900be0198397005e0a6456d800d05460e44a9f92ad1156498403c87cd2bd602ba03cc707168900ce0dc8397005e4a2414c8adb28020a7c93081df001a01741cc839100f214942e6826d2a7e4ab43d880330cf61a0469896bd051d01e61cb81b9005e4a2414c8adb28020a7c93081df001a0a8c06b8399072254fc9568033096a0394499865b192248a405787cd095100ce5a2881d00661bf4aea836f0ace2f42017d4f700f2035c0dc802f01ca09b43128299054601741cb839907220a4c03e96bb12024bfc64884470aae07c203ecc91012a0f2c9b4807c812b2484a69407d8c4a01f44908653012a1f245f18cdd165e2ae41b7871a812b33845f38b33091a2af203ec0af19ea33bc32996e880f701ec88691650336480a03dc847146e457203cc02f04da0a64151839707320d449b49383079601e2017c29905460a7c1cb80d7005e0d449b493830e221c641908079a7020d743e687c9168a0d5c572402f85320a8c14f81b900ba0e5c06b8399072201ec292803f053a1734a0480790b6a569c6e2802f1a621dcc90281a9221d00be675802f168901ee1cb829905460a7c0dc805d01ae0e641c88791096a33ac5a28079203200bc2e792e702d612643998c91124233ca017d01900f65294017407ba0323004017d5c7005d01e60dc928905320a8c14f805d072e035c1cc839111420d440b094012ace379c25180790032571c03d8791096a33ac5a2802f94521b9c017407b8a4a1734af892e7039e0a3c1dc916480f322841a881b92512005c02ad56702c1014e1298339007e1e42028c75505d5013e4188296808f1f24700404590fa23fa01ed4090bb500e63ad87170f1900de20a8836806304e434a81008053005cac2402785b209241078908803f0bd430c4015874e0fbc1dd4007a86a2702000c04f1d8200040038de100a6391c00a8d970f2602da00ac00702fe3782003d4091da200540038d96802b00040278ec10072381c21c8a571912030a003d4c9005239940278ec11d4a001c00a8ed9285217f40108310802b009c02280470b7a5282003c015009e3b0401c8e07006e178c2f0801f01ba039ca148e271db201ec00380c48053013c7608001081600a410382091d263a9406d8318805300c42de8e47203200a47134031804e01140188ed90802011c752803d112a561a01ec015009e3b04000840b0072381c01b804525b226e405983191d2500c600a8001009e3b0401c8e07006e178c2f085df00623a9401e8e4701b204e480c8d0d1c4e3a04071807b2c4a2f3201ec053000100c6000834f01c100a60278ec10002102c01c8e071afa0614723819d03323b5c6e085cf11fd009e26c8001009e3b0401c8e0709be138476b87411d8d00560278ec10002009c6f080291cca00946cb80311da2035421c85df12ee102c01c8e071162075469183cd0c823b1c00a85c71db213847528a3d0eee27f2018c0d5081604f40ea8010800300046cb80550062391c01e8ed1293a05c46f0400180aa01440188e47007a3b440278ec10072381c6be80c9031e0644a0e8ebb1dae0a1400080a30d7258f2028c0311c8e00e40288e0680ab00c4723803900fa381a018c04f1d8200f4768840d0282015471380311b2e02546e080cb002201e40b28de0812b00e40cc8e0680f317842f180391c0e015471380e30062365c012803700f61c1440d8ecb0182013c760803d1da21034022806b03fa1f9c04a83ff1db100c60278ec1007a3b4402a8e27006258f493085410b9a01e2018c04f1d8200f4768840d00aa389c0a0843d00f21734018853c80f300e4703819d1dad015602a804f1d8200f4768840d0072381c6be8ed7034e06a46e08ebb2b5a0a04371888507560ea42ad4055807a3b4480c8de102821734315810e807b00e470380551c8e00f406f80e301e2378201ec0551c8e03dc76583fd0072381c01b85e30bc2025c0668de1007a389c08f8dc10176170c04c888f112a1f8c43180ab00f2122c6cb84272ad1047e76580551c8e025c0668de11afa1ad4087c17f1b2d00f601e80cd81ee0ff40278ec10072381c02285b92032389c0cc8dc1021e223c6d48c570199043e01c8e07006e35f42f185e1021e1f8a07bc0391c0e35f401380251bc2365c35a8dc1033203c204bc0551c8e3b2c0278ec10072381c26c84df09c2025c76b8ec71b82100c353846f075e06640d2844b1c4e3aec08f802701ee378208fc5b901760ff401c8e07006e01146be90191bc205fc6cb95692b4e0e3c213825f049a220c0348e92821f01ec0f340978072381c26f80971dad03de02a8e47004a365c06880291cca04e4288804f1d8200e470384e11d8e1fccaa6821b043a3b6437d87910a923a4a078d0191c4d03363b88ea527aa3b6202acecb07fa00e470385c501e2378406680391c0e009c0228055113206346e080970a39) (ReplayFast.packedGroup 6 0x14bc0df826314ce057414441bf80fe5074a9488d507b65a3a02ac055036f532434c405586520034450835100020e3c02a94c902c2559c6f3801903f60a1a02ac001071e01546ba8de72512058202ac233251201520cfc001071e52940fd8231114235d4ad680cb07b600420bec17d045a016c0cf81b701a25524ab48375294a02eca5d84e3001d06de1a28342833f22840be80d1045a55240c795b1027e0874194405bab6205f4068822d00b6063c1c79407154e55220c7c3750175016e9b4817d01a208b402d8787001e0e3c2069407038a552202dc7190e2200340c7852f00b6574435f827c831f2fa40be418984fe5914655417d84c617cc116928d16260dd40f1400980122d720b8d60b0efe3ebc0c8850e82cb345c68a87cb1a0503a607f934101d20d020aed28d038222cc936861d26c90566165823b14f1050eafb81be81830304404413da03203fc3df409d817e1fe404e4137910e1672095c07900664592094c6af259d0496a0095670d763512087d32f16b217d4a884103a5660faa07cc087001502be05780eb09b502be14786070ada4c9c05785930556313a057c28f0ada03e42f280af19fa1e7c11f81f10ace22ea07cc0f9015e136a07cccff001a2a32057ccff015e1f242f240af99fe0a3c303856d093a175c1578d64812718ec9de40718dae1c8a02fc05f0a15018e0dc81bb00020c7437d401f803e1a349a040298556000c35d87b11aae23140f8814b02aa1eac38483492b764cbc09480010716018c01481251689018e55d806300e22afa031c7c125fe39dc07b865b14622ae2014c2ab00061aec3d88d57118a04a41c58395005207c40a581550f564cbc0578bdf039a018c503807d08d6410c162913a80c7355c99780af17be073415580032b762f9435d87b1118a04a41ca802902aa1eac384834900c620940818093153e1dcc0bf8912815f0aac00186bb0f62355c46281290716000499795bb069207c40a581550f561c2406b82b710a6043c03180f9015e1f0497f8e7701ee196c5188cdc821f337c087817f0a3104a699782ab000656ec35d87b10692355c462802902aa2a640498129168a2aec66f810f17c904a66ab932f0556000cadd86bb118a1eac38480f9246202ba07cc7cf03c2095c07c412595fe48c405787cf03c203e43a187010d861c8a081c241052648c405780718f9e07843bc80f880c721a441a93c10ee6018a014c2ab00061aec3d88d57118a0554add932f29ee371ca049289024a17542ed807100de22d43328103002e5614a7b922f05c200a425c8389161e1524174412583c201842d6411f823e3214547411fabc2261a014d22f2666040c014806782c6019a087c22901ae1fac12340f98f9a2cbc55c8cdd125e2f8a07bc5cf00c1034eaa995fb014e597437d806d00d6034a078cd3b01d715a40f840e180260c7c006837901c21564072c3790de5038e07180b92b29038e80880bf1e2d03861b380ba81bf360c53140dd950e0aa2048c4630121035e1a58a74819b173c2df40c5859e123a05dc39b00020e72059c3370bdd025e358843e80030a8c000402f92a21f2c0a1400187220e5c0178001012e02cc9dc817d00c24df2059c3910732025c97f80c50e7a02ec0a08bf4812f000401780d707320e4404b800d01c202ca05bca7d16c902ce0de81332922028e45b9304812f00040178097005e0e5c4ac926101ae0e641c881bd256259fc099961d278a072c17f87ad250a4f5c946827513aa07840308b31014612145a240a38fb222ac25a4097812e2e9c67587cf1775025e2f589e680cb0d8c5d48c53175500060008139017500060328397000200bc151866280cb0e64070839726d20006151802f07224b1c051806500021db447392ff12b101961cb9261001a5702000c0d7005e06f409992b105320a8c03280b3072e0e641c880df24ce0d4400091e91d7e22fc9009103016e0b7c16b8097238e4a5406685f10452211419787fd10a6037422440df81ae00bc0de81330532019406f40a381ae00bc0de813325620a64032839707320e443c882bd0146498406fc39707320e445a28351012e02dc45f40a3a482028a06ec4d5099503365818b090f962c2a062c75701be2612032c0cd05aa0e5c1cc839100ca0dac06e90fb12ae4ffc45080c481bb041c0d288bf04ea4052032c0cd01660dc406e82cd05320b541cb839906d601949308d57018a4ffc920897505ca06948de82752011019614c82a3005e0e5c071895927060d640328af911b1038e14c83970732499c56f936901c30f2c388871901bf09b43c540dd86e20e5c151802f01be03745a8836b27062c0a06fcb652706142206ec7d90fae2d14006926716d50336059802f072e0a8c06682c901ba4e0c1b88d570789037605980cd05920a8c01780dd24ce2d141b58b030fb22c1a06ec0b3019a0b241b8836b1615033616a8397019a255c9ff88a106d60312066c397053202cc09382db07320e4445f80eb04ea3f3405b90e904120334ad38f3b01f221242f887730eea443c136910a819b067c86140c5805e0a8c97188df1906030e3eb87d90fa20f7460d40b3816604cc05dc02f11d502de14c88d681670e441cc8397016e02cc061839107324224137802f072e035c95890a50eea031406683cb067e02ea066c06119aa16c485340c5a4c2003494680a28187)) (q (ReplayFast.packedGroup 6 0x2e5c97f8bb512aa2e8208bc1130f9a000c3e992e306fa5acc97f811717c22f5c5f7895517f5045e1be92ff25c60e0408992eb05aa15b4b5987cd00061f4c9c193e9046222341a481470a6e4acc1f581170fde1d243e981371a262cf467e85df056a0c3c4458cbe826f042409b83d11a6a17dc5af879b097e525c187889d1c061aaa09bd1190eea43fa08bc37d0726558a089c7d903c103a64ce85fe818b1d543cb87a70189037626784d720cd03664ab952d0ba9035e20980d90021031615c836b097e19cc18484bf2c2d01c620d83d10b06227ca4b406f8772115c15f8fee80af3e2c0bf909080ab00fc2ea404b809a02ea004c12b03ae000a002c1911e69000e1558d5700aa01c40018005265e00a42a88bf2800b04ac00289bf005100160378adb06ca0d24095800d018a015c0748a0110820dec1c28229265a1664025965900520554089865b000a2d0459d8b530012243c5914005856e03ec19a8853106a0b4418581cb245e09c2001c82700064cbc09589bf01ba0d943ce8b15140203a415b80d710825964002885318b21c0c45d40dd8256498400189bf01d20deca9f4071822e0154038932f0aa2338a038d32d0e7e34ba037c73f265901566ab805500de0d845fe406f9bca04ac0378bc900e2597c0259659000a2f3c5e18be1117618c448740719bca01bc5e4879b02561cac2ee8a0b16da1d241be890125fe5aec45d8be1178612fca19968880df00344ce40559aae04ac006807100de037402a96b1005204dc7008551027f2d0c52e8ac8826f05542f68631026e5964002865b070205248bf85510a2a133c263876f166e0b8c5604137937e05242a88a85026e2bc202ac5ed02560034420806103c24dac32d81550fb24dac9828e01137e0154672862923010376037800d01ba4ee441c800281bb0374095928f25d6166445d80030e8e0adc3ce84bb0aa229ec55140dd825600340f08841027d01be2f680570d5e0a8c36986f50c4a597c095800d07be000c1a48365137e20e40a68a8080af0a8c36980570d5e1bd4209800d01ba04ac3cf93630a6601849b58da1257e1984a9e836526f60e2c0378307251214ea038cd57025600340a1814f06c201c41518061094215fc0a4815503e22d24b2380fb22fa5024829414f86c2313a0a1c11702860d8469e414386c204acb588acf1692052409b413f800626fc3ec8b7e826f0adc6ac8229069659ca095c12b0d761ec41b28d57001a011c5a2932f005203ec2a8800d168a04dc695883b159504de0068d5717f104ae155812b001a312a095c551005104a63438d1c81231b8c0484113829605245f941058a4e1752074cb9b0aa22e2a068d105010e109428340a19e521bb485184d1242d013609f804c81173c540bf8fb4810705fc845407b834206a40d581a31f8901560f885870b16139a027c5cf28c9013600f8395033e4f140aa401f80aa0344027834f054a007c03f955517e229fa00fc001071e0a1c00f805501a2013c15280e90116053c0418151072a0e3c5568001038e028419493b9009a01ea050c31f0c9252a203dc39501a202849a080172afe559a026c351009a0c7c03c401f80aa034402782a501d2022c0a7808302a20e541c78aad0002093c03d928d038218fc3298431051a1a1c00f80790143324404a407b871e0004143404f81060154074808b02a20e541c78dff000204ac0278137072a03446ff838f155a0284127811311ae4a340828129088619ac18f82f3012a062403d8ad91256173464888510806152456141298d6a555438583c282270a1ca9482888107022c1ca92610225013e000805501d2022c1c783951bfe04ac04180d1155a04a40508143084e05441f685ab0066458489e9145040e013c2494143871e04de3d086b5149d0286a64813681070154068838f072a0004a0095550142498c041828c826f4e343368167146104ae0a880d1155a0004705816b05de102c2e7840528025554a0c80a1118a006409594af04c904ae0ed956f0cae1c2438787c10a0a0a3c09540e980aa37fc1ca800101d21bec6a3815f2802087419840e980aa00040688395044a0d3c18e82a5184603a2089c05501a20e5456d812915060282074c0d114fe050c00c940103b60cc202ac08b02260e5402a408b863603a4035821d011604a61ca80010f3e04a456d94010d7a0282074c3950636067a045c32500d60e541c780e9155a022a074c329072a0e3c4e3813702c203a40454137ac0e0d42094c113072a0004006951506523b8410b8225138e2b6c94481612cea04a445c8d57115504a693084b313c61ebc0e687092a75044e1ca81c502260e549f3838f00020574a5781b682270e549f3831f06360e3c00080cb037a04dc0ae835124c22b6c94481132cc208cca2e81cd02be04a20e6c8ab0cb62c5c155843482270d443cf82ef188222ac089865b11710716a648160826f53241ca816081170e541c7800100d608749c48217044a0c941438b751bee1dac0db81370f424b9c370859b011504de6f381372cc2005c0808160836f1ec41a841378f62379cb078033026e3d2c04d893080ab01540cfc38f0002055411881bf065206dc0cf8286837f01ac46941b780020e3c06581b700aa51441188154836f0ca40cf815500a9057611582690cfe0f4a02ac32900aa08ac14c81b7071e110c06581bd0022) (q (ReplayFast.packedGroup 6 0xc13e805104ae03c201dc0030076005427a850309fa173c041815702aa4acc5e980ed01be298c047833b032607c413e856901ba128c22283c91a7626b40284083953207c400380dd02ea058c03bd051099e413201dc01509ea165c01d85cf00ee2a64a0e81f1000e020c0ba80dc81073ecc0b18fb080ef2f4c3e2855e8077005428084f50b2e13642d585db0002020c04e80bd00ee2f4cad6895701163efc7878fbd05aa0134012803b1f6e1dd4097820d018101de0018001209e3ec482283fd283a598404486ed1e3a005c03b8183085a4de48248b0525be124205ec59709ea16ac26c85010106027426881f0813b02740bf80bd1e322f4c7f640bda83a56b47a8409da0a256b47e04083800205b40b4809d01063cbca0e8fc0813b2394a0e8fbf018e3ed2041c16902da05bc0a3800101063c3c0b08f2d1e4659843768017072a4de454f82d504b9020e001816902de0004a0e8fbf1f723ed47de83fd0dda00ec1ca8fb70eea04bc10688932b3615ac50e4057800616642cb8c9919361f243e38c950cde325a00ac01517a6041c2cc85970ada155c2a880570362052c0018b1d19ea020c1b8836f17224ff45f3408388361594405880f256e23d42a186ff0b11015e00185510aae00545e984f50b32165c2ed869901aa0d2413e8b1d19ea128c2538057012a070c007879101061d3c3a58b9119d2043419c408380061b3c380837517cd015e00185990aa2155c27a80150bb633d406a8bd30b2e50741b48cb700ae363c09a808306e22a7202bc00306160da45e984f509b216ac3ba851b112e21843ee87e106de01441e58b5517cd005628084f50a0613f42cb84d90b56015c2ed80bd1532298c3e281552a9e4acc3a8855f01be02746c5812d0aae15542a8810f0eea0fcc081851b0a42225c448819304220824430885903ba1f8400a8413285a014458f918c821f2da40ba81791e5d040e26c85ab0eea0fcc291889710c20dc43ee409d80ae2a6427a85db269204d4041c00304fa0c6c0b54057809a015c09985cf09ea140c2cb84d902962a7c2d581bb0aae1544041905102fe3d42041c00300021dd428d889710c21f840288a310f1a1cf413e84411a1a55cc207801b04f659843c74057826600042e7850109ea13f42cb815501da56b44ab808f0d0a01340dd80132b620dcc03e88d7000601442d5855501d2020c04e87710eea0ac402b409d813a3e1c0bf908c813b2ce450a809d0b663c647978f7b1f4600d42278127041a220a04ec17f210241cc7e0820d04760272041c0830eea42bc0bf8fa48107020c7c240e9800613342228cea81a7000c5458557150900b6933805080471b5c0f280230de900a600180291aaa15ec68d4029800616046d34009ab56000e0018008803f1d5c3b188ca801b014467540038052154400688c51aae000c0748d5705461de411b81f0800704ac0018743118a4cbc00f8a0124964bdc47a87cd10e634a41f38c92803f000c1b7801f022600b401e8d570b9100b6006812b003e000c3e68d5702aa23140818dd101a61a8c15581c3154600b45644103918a2b6c08f40d39aae055400688c5022600f434c82ab03862d0c588802d87121de200fc12b118a044c997801f021e0aac0928d5700061104081401f8256007c016838f01a500b66ab838b15b608dc01640d3803e2314195814902aa00041c58adb005a5004a7b8a0f01a61dd411e40d38ace2a8a00fc8c51aae04ac00181b902aa007c0698a9306de04fa069c003025600344628113265e034c3e6800306de1cc45fb40d38372055400f800102560af4a3b811700a205748a991dd1c0208ec357877901a63e0a0aec15500a21dd48b58d991c021de4a004117857a51dc08b877523a504fe0a48632822f470ca3b82bc82274cbc006812b1aae000c46282ab0206129c0f880511a522fdc700813e8207311c5888aa3125e2f22055c5d70ba6308c3448141015503a60288bf681bb03748d984d120c101c620e8c990b1a32c2028c0e900e220a408b87a102264bac1be93b90dc25acc2b692ff0206057464b8bf9173e34cc1e8836b0212057c33b84170832312c3508acb06a64e640288853041607c20afc11300e220a408b92eb06fa4bfc0ae8d3327722e7c0818bf92d66325c2b680e90d3a1e5c33c82b3045220fc5658c0325d1040e07484d9022e0df497f807110525acc9758113168a4ee42b6879702ba325c5cf8d3307a20424081861303f105762ab807081d301c408b811325c6155c67d4071822e044c095815d182e0ddc0388d1914060184a404071822e044c095815d182e0ddc0388cad2d7603a2038c1130256045c0ae8c1706ee4bfc6b7815f27d2051c69f890f0dce01c2081c11706ee4bfc9f48537020644420afc117022604ac36293571add0576089812b168a33c439c81130256045c0ae92e31a310576089812b02ba2ef44638d3e82bb4ee408bc117022604ac37287c91a7e1544490414386be050a0a8c7a5050d053e29b93330c1905361ba835f0885050e2ea800102f904de1bc8c78822f1b9400189170129044e3e6811300061f4c6a186e50aa20252089c11325da045c3e680030fa604dc4df814306fa4bfc6744143a5d6044c08b8137137e166c3e680030fa6182c3178446826f1f3400187d3026d045e3e987cd0006045c09bc7d925d64b8c1be93b9170a) (ReplayFast.packedGroup 6 0xe4c1c48001005201d42ae807d24e203c49ee407d8eba0f3c5d781d904ea01f203ac0b70052108c000938f0b5900a621180b707260e24000855d04d600a417f949107960914a4e80b104ea19a40b88905059616dc4cb4029814601d40da90e30b1e00a43eb81648233293408f40f187261e4400083892612579439e9609296102de21180010b5a1c5c05b40bd81da4fda05bc2a30ab902ae03980170e2e046203ac0a3021205940c887d7021d01ce00b940480af05f40d087d102d1009e8b6905322b2450c8a08a53024e009a00bc057002e173403980010ba2055400d8381015e00cc20f40738a4e016e028801b81e215442ab80bc802f17342e8800100b6005c2938525007601cc028801a80e702ac03184450c22025a01bc1d114bd006e05b80f10aa202f200bc18f0716000402d81bb002e0aec46e80170026063c1c5804d034e000402d8073037617342e88141003616d417f803711ae1bec52f807519d634dc6ca877323ae42e40ac8fac802f063c1c581a70b9a1744000804d27fe005c0ea95a31b2a075c37d8a23260a0b6c7a0817f207d075e2e681a7002e063c00d81d70f021dec29641d7882a050429c41d58b9a050400085d10376069c0c7838b002e006c19e807300ea105441b945080eb1bec52f85e4803701cc0578512802f063c1c5800100b601cc3d181bb0b9a1744ad295670d6a4dcc11a801b002e01d414793ff0b9a01ba0c7c04d031d0746ad287c2838b074406940b1816207120e7c7a30ab2055c0238e2a839b02ec026839e80b70d7c02d40ad854202b437541c7839e4af2062c57d197211f205bc5690aae07e2058c0b70fae1f4406e407387060062036c37d0031007e518819b0e69006624d81cd0dc255e49dc890100a200646759305038e007c036854f17c501b64df80c480330064151806c80330a8c9dc92e725fe5aec2b081d5019e02c42e780190466558cb53406da7721b8497f96bb00da01cc52a8a4e83ab1b84abc92ff0df20ab437d821916e903160628cba83a71e443c6841311f507360e696bb0ebe1c6437082312c02074c04393292bc601ac446843083a7223411886e10ebe096a0e8c09b01a9073e3af871906ee1b841189601039a5aecaa781cf0862276a0e7c06b053e589a0e6c7571339069e0d381bb2499069e9588e0b07c101d623b8b3100ea3132057c1c10aae02ba03fcbf1088201fcace41739c7205ca092c67f0d26099208ac1a7022901c65a887c70249000e001807082cb000c0b240b7800602da04cc003013100ce0018032805f000c01740f1800603c20e5c0031549028e00180a2838f000c2bc4079800601e20e2c00314ed070600184da837b000c6304065800601920dbc00315f906860018b60833f000c1a84191800635fa0c5c003183d0626001968c830b000c45b418380062c720bec003134105d600184cc82df000c730416b8006245a0b4c0032719059e0018a2682bf000c191415d800635220a3c0031acd04fe0018ba0826f000c6b1413580062b92098c00318dd04be0018cf48257000c5d4412580062d3a091c0031aa9047e0018c04823b000c682411780062ef2089c0031af504460018c54821f000c68d410d80062ba2083c0031825040e0018d4281d7000c1b340df80062bda06ec00316d503560018b80818f000c56940c180061b0205ec00319d9001655480bd0316001205ecf41030a3d4a059c0b32216047484d40b382463672050c00300a2312204ec0150a4e1d6c08281b9037601344c1846501661e4420481110c964d12023c003121a2a943e38046811f023c70e816d1b19023e0b1808e812b42ec0b68f36811f05e46c4408b8152132427440899fb605b47894015802a020e2ab80ea802b005402bc2570077000c13e40158006166400a8527012a01442a88d3a802b000c00a85990b2e00ec041808900ae350c5fd8b47056e0d34a62874f0e962e840478d348113000c2cc80890aa233d2044c0030b2e2c7400185990b2e15b401d8aa5010602241bf8015011602741b7870111360d3425e8b32813b000c2b68aa5002a0274214889b097a2f9a04ec31f2bca0de40e5408b8006106c37f874f0e96150c45192f701162f845b9808f863e31a41828dd7147a04c2045c003279a2bdc5af831f026d0226001938d195235e4609833308361b3c38088570dfe1fa2041c00300a2062467580791a7635e460986cf0e861c0201dc0030076020c028814b1a7500ee001803b1a76020c028403b8076020e00180150b2e0dd444680830bb60224193832502d609f2044d3a306ea08c454a875b1bae1e441e5878d07424864a06836d068e57d499585850521020e1ba8231152a00040dd804d1bae1e441e5940d28a20d1a01dc003002a16642cb805103122d8c6bc841b06ea00ec02680bb06be020c3b493ec81070134982824306e2454cad390191b9100ee00180510ada16642cb81891af233ac1ba823116c600542ed93a300760224982824306e244b4041919e81131da496f82bb0606020eafa87c501fe183201dc00309022d8c01d8bb90ed24b7c15d83030f8a03fc548403b8e860dc4929887911de06343c24015a45e13d400a803b0bb604cc00185db000216642b681f1122e15a4041866f1a7606ec0268b4700a634d404480a1131e0dd44768a1f17f50226001836f06e22fec0098ba08107)))) (q (q (ReplayFast.packedGroup 6 0xec24a941d0306144c2c5859525d605ac0f8402d8ba600ae072803a800f02ac004801b000e174c01d802180a2039200ec051026e00ea003c01d00420e2c000804d01561e443b6801b004600242d585d30376035c3d281fd1b6e53dc0b08d27000e327c64881f1029645948b18fe3228a457c2c380b900550086055800100ca006c026879107960084016845710a252442dd88df0ba606ec0dc8150805b01341e58791003604cc00485d303761e942098043013a4ffa010c001009a02ec33580ea803b06e4004401b80360074075838b0002006402b866b003600741c5801900ae03ac01081b9037600042e785cd009a54bc23980510f2200b452d803a805b09445be8d0d051100862e78170803b006c036801b0046173c000801d028200cc010401d8036000401185cf0b9a0134028814d003a05bc023915122c61dd40ba401d837600042e7807900c6053406a80a72ace593404b401b80c20134933801b01d60e2c0558075005a00740658bb7007211c46eb86de8073499c02b401d84560e2c93380010cd635d401c85a680370184963938900020134011801b00d20334705804f02ba257c234813900e219ac153801d1b6a06940cd8fe280e3499c1bc8dd70052061403881490212430a034c01b00c2499c000802300520524010d1450dda458200ec001295e04a493395670122015a00dc06124ce4e24000804d004603840c980a901e60354088801b00e613b4958868f019607243c7401b80c2000402680a901e6035408892670046064c01680f128021a0c0c4938903be02ec070801d003613ec04c401da58e4e24000828303f6038c010801d078e4de431e8dbd15ba2aac0348db9244e046c08080b281e7382c0878790815301849338023032600b40838135009e0c1c09c8160805b000411580f302c9008e011802d033e0d240048079837204c2011c19f005a03cc1a486a9033e00b403c818f02fa03cc0b483490342160405480610136049c0958327004502a61a4812480f300b40cf8349036e01e40d0859501520496092817281530d240cf802d00ae01e607986a880af169400a85a8805b01441a4802d01360c9c9448698805b01e4016805680f301b40548078824b05240a581cb06b62c02054c04d0692005c3c880a9037206ec000819f0ba6035c3d2821f024a498c13186b5246d02a60d086c7037206ec00b8001009a06c41a4856d002a173c05d836900f21f243c8833902be1edc479880d29ee00cc0d781ad0152060457a86ed2089047e4d8811e834f01640284105820a01420b2c1650b49006e302801a8327073c00d40578dca015a01cc6e5007100a63728028812f025c00d40238046006a0c8d3090035024e049801a831f18d400d40e181c2006a031c063003500ce372803280f31b9403c40b18dca02c20c6c1f30035062e386801a8313193400d417192e2006a0b7c4450035033637280cc82d30a8c00d416588a2006a0aec6e517250566632801a829b308c00d4145abb6006a0a0c2af003504fe393801a82771a2c00d413784ae006a09ad67b003504c6454801a825f1b94a63412da61e006a095c4530035049e113801a823b156400d41198c8e006a08ac64500350446321801a821f1bbc00d41078dae006a079c6b3003503c6358801a81db1ab400d40e5894e006a06dc49d0035030637280c081ab1bec00d405b8546016a063c221037d02863c180a0818706a408a40a5ab620532021c75d00860c02051c68509ed00ae015963281431df409d409f802a041204dc3a3006a02ea042c7a32b620d7c079405d80ba021480f8193240501768d28ff90356469a01fc327044200d400082a1267e017402c803f0e221c642098788810b065cb37407d85ce04ba014c02900f900d601a837d05460dd41bc80a0806b0e24000809b006a021401a922f0712000434c4035806a026c1be8389000209e404f80a30b4610da051c0350145027e01a809f01470de429b409f80020e34999809f0a6214bc02e409f8f22051404f85da806b026c151837d07120e34000875b006a021413c93330146149c2ed96230f22036c19c81d2814702c441180a4810b09e40624035871200049178699006a0dcc0aa403581da09e41c6875b09b2026c151876d06fa0e2400087f7018600d4082869b04e500d69178355253604b405880a30b3e36c40d981b5010a03ec8438fb9061a00d40ca959b13d60fcc34d909681870e343ad80ed25361e343c88389285a516c60040a58b3e121cb4e82cb12ea0634805409b85320dd40cf407180e204743e8810e80e31f243eb8d0680cb1d5c24d402fa4ce00ba01cc717072a4b1c9c488f9007100be01781230a96040a017c02f0f6a0dbc1b8806501aa03840958b710e1a1ac42b58b7880cb1ecc2ae806519aa0a8c3e381891aee0c54ad8870d27fa021c46b8071018e1ac435680a500c2044404d815c805f0dc41b787b50f661f2c3e7862101861574032802f054603943868c65062a04d45a286b10d5a4fd446b8061026204dc04dc09b1b35030e1b787cb06e2030c06ac7b30146004c01440c386e203840de870d0d6203542aa813e816f1c441d083cb007201ca03ecc070186305203ac70b0072187a006c075001a05ba03ac42305461f440c5402982321f443e58106801b00a4006876d00c100361519267001900a697582a3016e) (ReplayFast.packedGroup 6 0xcc6c940018006071c3d186b50386015c0268a9f0002005c2e793e508da35c41178bc7016e1dd437680e8801700240058013273e000c9ff81c2801b002400181c70f46115c1708001009a005c2e7817710a219743ba80570282024c0ba40038106000a005c0150031001e0008169000e00840d340078002015402d40038016001c001801306d2027c00a801900b608c42ea87bf018e145a005c0070006004c1b481c70382002c0068087003a32346f3815301ce245488285a9015a007c02c829f0071007e02d910500a2035446785da803b002c1b48003000e00340438a46801b071c00c92391bce16a454c84690079002e001801304620da40058025068d002e0e38013014a001c00183690a6e006c2d486eb07d20084013860c800f000c0098369038e00bc00580070a6e013a005c00706d2000c01780870016071c00f85a302a6039c48a400b80060da4009802f27465694118806b054203244468794800f0da40098003005e071c0118085256600741ab800b006a00340038028806b4da407c805c8053000c0e3801f06d200bc00593331229002e0e380130046021400e835706d2000c01792b3111a018402b86e3006a4da4160800b27ee0234014939f01f900d6371875b001a1c5c375808d017a11c402f402f8462071c3d1801911420d1c02b85a3001a1c4438c87250dd61ad423880a31531008e06e837101bd007e0b38022803b034c1b8810c80070da444680ab000600d40174003809a0da4055888d0462004c0238001038e007c00c801d0006070437186eb0a0e099c068940d0055007e1b48085111a08c40238001038e1e8c03080f700ae06e40dd86e30dd617ec133801101aa00dc80c801e802334343ff883700fe18fc0608010803b071c009801d009a0da405d80ab06920214000801923f64064ad386251b5a01041b8810d01ba014418782b5031603b443a81468083037c2bb8051038a0564034813e803b044c1b8811680270024009801c800f0da46f38bd3000e071c3758057008100e61d0832500b100d61ba8013046206e4000804d03761e441e58053068e1ffca28402581de0b82007c00f0f7d008601c937b0072173c0108035004a23dc92840258b9e00e4010803502ae028404d40218b9e00945318021191100962e780248073005488285cf0086026c69c8039030203fc0334043802a44142e7803b2bea010c032814e8087010c30680511a720642021c0ff00b60e8201ac03526f6298c6448137008629cc37480448087298cafa8043191210cc0ab843b0cea005404093df091218541da800b0f32026a013d49d0bb5004608c81150021006e00380488033001400d8375003201cc031401986ea006c00c80270346067403786b500e600c422c402780da001401380730035009e00c806d00de018c35a816d1e82066c7ce401980da006c00c803100090066037806d0032018c35a8027209605fc7a6402780da006403780630d6a009c0d48f3502fe40ba013c06f00da006403186b50a250066036801b000a01c40368005247208d40048019003601349178001037606e400992df05761a0c028818d027604b43d28dad0602009c3b4828e80e74ff4038c231008d01be3d180048037006c004406d86ea0012034c45f029901960098004800f001c03240678d3e14d2032c0c31f9e065486c406380f601ba027c6070b4601260208ca2808f255ca9b9378808b46540bd818120b1010e11680048083125c628403b86be001201cd69900532b34014402b8f22014406a4029a912435a012c0ff013500160aa8004800f030c0cb81ab1f8d00160048007000a006e0f785d70baa00ac0828381015d00160028007003603ac128825904c2009400a802900ae063c01c83e1123100e624a803a80531e8400c87bb0f7a05141c085da804b001400d80eb000e0184012922f0052499c12c80390d6a1fc40b8403980c215b4389871d0c3e015c38b850b08e2236a014c025245e006c030800501d60984128803900521c4c38e861f00ae1c5c230850a8053001400d80eb04a2098403080390f7a119c02b40258036018400280eb04c20944012802900731e8403287bb0f7900a6002801b01d6094412c826100c2009401c80290c3e01042d34029800a04bc38b8029016205240ad807d01f601da01cd267023a0592012c01b01d605c400d80eb000a09640038918800b001c0028a988047048c2ba8102800b001c917800500ce022404a81991e86009454782e1006a01241c38187041a048405a897301ea010c02b9409097216ec3ba80230b420f8401c933b1432022a01cc0f50e8255d445683a5085e133c1fc8626804700541f14005800e2a3c0758239245e023c01c8023053209ac0028421070e0a0c1be816d02f202fc0fa8939224a02bc85d829505ba1364090810b1055010e003808f151e010c011800928121752021c007245e2a3c07580f505c2019c1c38035012a02244b98187016a01240908199041a3d0c01280090b56063c1f0805108c2172c3b6933b0116286425c4039800e023c0038ac70046006a019c17902c620ca011c0071532008c1f08dcf2b09008e0038a9901d600340228d912812170408f8171004605243768ae6804703ac003811f02e2052437691328037001c0118a8f0d321a9491786b50189001e00480070036005c2e9801b29ee)) (q (ReplayFast.packedGroup 2 0xcad2813d11d1001e14f82a1000d00360e680bb007e016a005c0010026002c00680d90035003600580010bae1f14067849901b6014402a829f001d002e000801312ae002c00b8003038e174c0a1804b2bea01441ca90192b4656d4aff80ae8017005c01640018012000c0058019001a00043d186b50062) (q (ReplayFast.packedGroup 1 0x400981c70f4608c4006803b0042001c00181b9002e06ec02694510056015c44686eb002217ea001c00b038e000c05680568007000400680070076) (ReplayFast.packedGroup 0 0x141ba80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32117 : (runProg 6 (evenMask 217) (s32117,get4 s32117 0) p32117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h90 h96 h106 h109
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32117 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,Z6940,(R u1 Z6 1)⟩,⟨(R u4 Z976 4),Z4613,Z7736,(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5567,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2606,Z6186,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z206 65),Z3694,Z7113,(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),Z5090,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2030,(R Z5717 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6409,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4130,Z7245,(R (R Z490 u90 90) u106 106)⟩,⟨Z1389,(R (R Z5332 u90 90) u109 109),Z1389,Z1389⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z6654,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4398,Z7395,(R u46 (R u14 Z671 14) 46)⟩,⟨Z1592,Z5452,Z1592,Z1592⟩,⟨(R u15 Z2411 15),Z5954,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,Z6829,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,Z6999,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4644 u109 109),Z7824,(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z5659,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,Z6242,Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3739,Z7137,(R Z276 u78 78)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5128 u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2066,Z5738,Z2066,Z2066⟩,⟨(R u53 Z2758 53),Z6484,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4186,Z7284,(R u4 Z554 4)⟩,⟨Z1429,(R Z5366 u90 90),Z1429,Z1429⟩,⟨Z2266,(R Z5819 u109 109),Z2266,Z2266⟩,⟨(R u121 Z2942 121),Z6734,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4488,Z7439,(R u15 Z720 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5486 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6006,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6860,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,Z7053,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z4686,Z1097,Z1097⟩,⟨(R Z1972 u110 110),Z5676,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2696,Z6298,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z347 4),Z3799,Z7177,(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z5157 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5761 u106 106) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2805,Z6537,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z590 68),(R Z4310 u90 90),Z7317,(R u68 Z590 68)⟩,⟨Z1496,(R (R Z5391 u90 90) u109 109),Z1496,Z1496⟩,⟨(R u46 Z2302 46),(R Z5836 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z2999,Z6761,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),Z4530,Z7512,(R u65 Z840 65)⟩,⟨Z1737,Z5508,Z1737,Z1737⟩,⟨(R u64 (R u46 Z2470 46) 64),Z6061,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨(R Z3260 u128 128),Z6896,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,Z7074,(R u68 Z164 68)⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨Z2008,Z5697,Z2008,Z2008⟩,⟨Z2716,Z6354,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z392 1),Z3862,Z7197,(R u1 Z392 1)⟩,⟨Z1352,Z5188,Z1352,Z1352⟩,⟨Z2198,(R Z5777 u106 106),Z2198,Z2198⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6581,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u14 Z655 14),Z4354,Z7356,(R u14 Z655 14)⟩,⟨(R u96 Z1530 96),(R Z5411 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5859,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u121 Z3037 121),Z6786,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,(R Z4572 u106 106),Z7644,Z917⟩,⟨Z1808,(R Z5546 u106 106),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6129,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6921,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6948,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4620,Z7749,(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5573,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,Z6194,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7119,(R u65 Z213 65)⟩,⟨(R u87 Z1177 87),Z5098,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,Z5721,Z2051,Z2051⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4142,Z7251,(R u15 Z512 15)⟩,⟨Z1393,(R Z5338 u90 90),Z1393,Z1393⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z6680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4408,Z7401,(R u15 Z708 15)⟩,⟨(R u96 Z1634 96),(R Z5466 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2415,Z5968,Z2415,Z2415⟩,⟨(R Z3099 u128 128),Z6836,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,Z7019,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z4652,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1935 46),(R (R Z5664 u106 106) u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2668,Z6254,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3775,Z7143,Z281⟩,⟨(R u96 Z1222 96),Z5137,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2071,Z5748,Z2071,Z2071⟩,⟨(R u53 Z2762 53),Z6496,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4260 u90 90),Z7296,(R u4 Z561 4)⟩,⟨(R Z1444 u90 90),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2275,(R Z5824 u109 109),Z2275,Z2275⟩,⟨Z2946,Z6739,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z724 15),Z4500,Z7451,(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6022,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u64 (R u46 Z3174 46) 64),Z6872,(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,Z7058,(R u4 Z152 4)⟩,⟨Z1102,Z4694,Z1102,Z1102⟩,⟨(R Z1976 u110 110),(R Z5683 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z361 68),Z3806,Z7181,(R u68 Z361 68)⟩,⟨Z1300,(R Z5168 u109 109),Z1300,Z1300⟩,⟨Z2138,(R (R Z5765 u106 106) u109 109),Z2138,Z2138⟩,⟨(R u53 Z2809 53),Z6542,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4316,Z7337,(R u15 (R u14 Z602 14) 15)⟩,⟨Z1500,(R (R Z5396 u90 90) u109 109),Z1500,Z1500⟩,⟨(R u46 Z2351 46),Z5841,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3003 57),Z6768,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4552,Z7523,(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5524 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2474 64),Z6074,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 Z3266 64),Z6905,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,Z7079,(R u68 Z168 68)⟩,⟨Z1126,Z4728,Z1126,Z1126⟩,⟨Z2012,Z5702,Z2012,Z2012⟩,⟨(R u53 Z2722 53),Z6364,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,Z7205,(R u65 Z421 65)⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨Z2214,(R Z5781 u106 106),Z2214,Z2214⟩,⟨(R u64 Z2877 64),Z6592,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4364,Z7364,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1553,(R Z5416 u90 90),Z1553,Z1553⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5863,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 Z3041 121),Z6791,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z941,(R Z4580 u106 106),Z7688,Z941⟩,⟨Z1816,(R Z5550 u106 106),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z6972,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4628 u109 109),Z7761,(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5581,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,Z6210,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3726,Z7126,Z225⟩,⟨(R u87 Z1181 87),(R Z5105 u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2055,(R Z5725 u109 109),Z2055,Z2055⟩,⟨(R u117 Z2749 117),Z6442,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4151 u106 106),Z7258,(R Z540 u79 79)⟩,⟨Z1410,(R (R Z5355 u90 90) u109 109),Z1410,Z1410⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6715,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4416,Z7411,(R u15 Z712 15)⟩,⟨(R u96 Z1640 96),(R Z5471 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2419 15),Z5978,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3103 u128 128),Z6842,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,Z7038,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4670,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1951,(R Z5668 u106 106),Z1951,Z1951⟩,⟨Z2677,Z6262,Z2677,Z2677⟩⟩,⟨⟨(R Z329 u79 79),Z3784,Z7160,(R Z329 u79 79)⟩,⟨(R u96 Z1228 96),(R Z5148 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,Z5752,Z2078,Z2078⟩,⟨(R u117 Z2782 117),Z6506,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4286 u90 90),Z7300,(R u68 Z574 68)⟩,⟨Z1470,(R (R Z5379 u90 90) u106 106),Z1470,Z1470⟩,⟨Z2287,(R Z5828 u109 109),Z2287,Z2287⟩,⟨(R u57 Z2951 57),Z6745,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,Z4510,Z7459,Z758⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2460 64),Z6038,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R (R Z3208 u110 110) u128 128),Z6885,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,Z7063,(R u4 Z156 4)⟩,⟨Z1110,Z4704,Z1110,Z1110⟩,⟨Z1986,Z5687,Z1986,Z1986⟩,⟨Z2705,Z6318,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z371 68),Z3835,Z7189,(R u68 Z371 68)⟩,⟨Z1311,Z5174,Z1311,Z1311⟩,⟨(R u46 Z2149 46),(R Z5769 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2833 117),Z6549,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4334,Z7343,(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1508 14),(R Z5402 u90 90),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5848,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u57 Z3013 57),Z6774,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z887,(R (R Z4560 u106 106) u109 109),Z7529,Z887⟩,⟨Z1782,Z5529,Z1782,Z1782⟩,⟨Z2498,Z6092,Z2498,Z2498⟩,⟨(R u64 Z3272 64),Z6909,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3651,Z7089,(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),(R Z5076 u90 90),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2021,Z5706,Z2021,Z2021⟩,⟨(R u53 Z2729 53),Z6374,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3884,Z7228,(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5319 u90 90) u109 109),Z1373,Z1373⟩,⟨Z2219,(R Z5786 u106 106),Z2219,Z2219⟩,⟨Z2904,Z6610,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z663 14),Z4378,Z7372,(R u14 Z663 14)⟩,⟨(R u15 Z1572 15),Z5424,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2403,Z5867,Z2403,Z2403⟩,⟨(R u64 Z3069 64),Z6800,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u87 Z950 87),(R Z4588 u106 106),Z7695,(R u87 Z950 87)⟩,⟨(R u4 Z1825 4),(R Z5559 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6150,Z2581,Z2581⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z6989,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4638 u109 109),Z7784,(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5585,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2648,Z6226,Z2648,Z2648⟩⟩,⟨⟨(R u14 Z243 14),Z3732,Z7131,(R u14 Z243 14)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5111,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2061,(R Z5730 u109 109),Z2061,Z2061⟩,⟨Z2753,Z6466,Z2753,Z2753⟩⟩,⟨⟨(R Z545 u79 79),Z4174,Z7273,(R Z545 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5360 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z5814,Z2254,Z2254⟩,⟨(R u121 Z2938 121),Z6726,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4476 u106 106),Z7431,(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),(R Z5481 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,Z5990,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6850,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3570,Z7043,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4678,Z1076,Z1076⟩,⟨Z1963,(R Z5672 u109 109),Z1963,Z1963⟩,⟨Z2690,Z6284,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z340 4),Z3791,Z7170,(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5153 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5756 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2786 117),Z6526,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4302 u90 90),Z7305,(R u68 Z583 68)⟩,⟨Z1476,(R Z5383 u90 90),Z1476,Z1476⟩,⟨(R Z2292 u106 106),(R Z5832 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2956 57),Z6750,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4522 u109 109),Z7477,(R u96 Z803 96)⟩,⟨Z1729,Z5504,Z1729,Z1729⟩,⟨(R u46 Z2465 46),Z6046,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3256,Z6891,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,Z7070,(R u68 Z160 68)⟩,⟨Z1116,Z4716,Z1116,Z1116⟩,⟨Z2001,Z5693,Z2001,Z2001⟩,⟨Z2710,Z6338,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z378 68),Z3841,Z7193,(R u68 Z378 68)⟩,⟨Z1346,Z5182,Z1346,Z1346⟩,⟨Z2189,(R Z5773 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2843 117),Z6561,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4343,Z7350,(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5406 u90 90),Z1518,Z1518⟩,⟨(R u46 Z2359 46),Z5854,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3027 121),Z6781,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z913,(R Z4564 u106 106),Z7578,Z913⟩,⟨Z1791,(R Z5542 u106 106),Z1791,Z1791⟩,⟨(R Z2505 u128 128),Z6110,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R u64 Z3281 64),Z6914,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3686,Z7098,(R u1 Z176 1)⟩,⟨(R u87 Z1163 87),(R Z5084 u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2026,(R Z5711 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2736 53),Z6392,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z3891,Z7236,Z440⟩,⟨Z1381,(R Z5326 u90 90),Z1381,Z1381⟩,⟨Z2224,(R Z5792 u109 109),Z2224,Z2224⟩,⟨(R Z2909 u128 128),Z6634,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4390 u109 109),Z7385,(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5447,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2407,Z5871,Z2407,Z2407⟩,⟨Z3076,Z6823,Z3076,Z3076⟩⟩,⟨⟨(R u87 Z961 87),Z4600,Z7718,(R u87 Z961 87)⟩,⟨(R u4 Z1833 4),(R Z5563 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,Z6174,Z2600,Z2600⟩,⟨Z3373,Z6936,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z6941,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4614,Z7738,(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5568,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,Z6189,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z7115,(R u65 Z207 65)⟩,⟨(R u87 Z1172 87),(R Z5092 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,Z5718,Z2033,Z2033⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4132,Z7248,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1390,(R Z5333 u90 90),Z1390,Z1390⟩,⟨Z2234,Z5798,Z2234,Z2234⟩,⟨(R u57 Z2927 57),Z6662,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4400,Z7398,(R u46 (R u14 Z672 14) 46)⟩,⟨(R u87 Z1594 87),Z5453,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2412,Z5958,Z2412,Z2412⟩,⟨Z3093,Z6830,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7003,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4646 u109 109),Z7834,(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z5660,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩⟩,⟨⟨Z277,Z3741,Z7139,Z277⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5130 u109 109),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2067,Z5739,Z2067,Z2067⟩,⟨(R u53 Z2759 53),Z6486,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4188,Z7293,(R u4 Z555 4)⟩,⟨Z1430,(R Z5367 u90 90),Z1430,Z1430⟩,⟨Z2267,(R Z5820 u109 109),Z2267,Z2267⟩,⟨(R u121 Z2943 121),Z6736,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4490,Z7441,(R u15 Z721 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5487 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6010,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6864,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,Z7054,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,Z4688,Z1098,Z1098⟩,⟨Z1973,Z5679,Z1973,Z1973⟩,⟨Z2697,Z6302,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z351 4),Z3800,Z7178,(R u4 Z351 4)⟩,⟨(R Z1282 u90 90),Z5161,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2125 121),(R (R Z5762 u106 106) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6538,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z592 68),(R Z4311 u90 90),Z7329,(R u68 Z592 68)⟩,⟨Z1497,(R (R Z5393 u90 90) u109 109),Z1497,Z1497⟩,⟨Z2321,(R Z5837 u109 109),Z2321,Z2321⟩,⟨(R u57 Z3000 57),Z6764,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4538,Z7513,(R u65 Z843 65)⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,⟨(R u64 Z2471 64),Z6062,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R Z3261 u128 128),Z6898,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3635,Z7075,(R u68 Z165 68)⟩,⟨Z1123,Z4722,Z1123,Z1123⟩,⟨Z2009,Z5698,Z2009,Z2009⟩,⟨Z2717,Z6358,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7199,(R u1 Z398 1)⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨Z2207,(R Z5778 u106 106),Z2207,Z2207⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6582,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4358,Z7357,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1535,(R Z5413 u90 90),Z1535,Z1535⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5860,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u121 Z3038 121),Z6787,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z926,(R Z4574 u106 106),Z7655,Z926⟩,⟨Z1813,(R Z5547 u106 106),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6130,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z6949,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4622 u109 109),Z7751,(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5575,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,Z6196,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7122,(R u65 Z214 65)⟩,⟨(R u87 Z1178 87),Z5100,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z5722,Z2052,Z2052⟩,⟨(R u117 Z2745 117),Z6426,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z4148,Z7252,Z517⟩,⟨Z1394,(R Z5339 u90 90),Z1394,Z1394⟩,⟨Z2239,Z5803,Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6682,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4410,Z7402,(R u15 Z709 15)⟩,⟨(R u96 Z1635 96),(R Z5467 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2416 15),Z5970,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3100 u128 128),Z6837,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3545,Z7024,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4656,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1937,(R Z5665 u106 106),Z1937,Z1937⟩,⟨Z2669,Z6256,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z296 15),Z3778,Z7150,(R u15 Z296 15)⟩,⟨(R u96 Z1223 96),(R Z5138 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2072,Z5749,Z2072,Z2072⟩,⟨(R u53 Z2763 53),Z6497,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4266 u90 90),Z7297,(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5375 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2276,(R Z5825 u109 109),Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z6741,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4504,Z7455,(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),Z5493,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨(R (R Z3205 u110 110) u128 128),Z6876,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7059,(R u4 Z153 4)⟩,⟨Z1103,Z4696,Z1103,Z1103⟩,⟨Z1977,(R Z5684 u109 109),Z1977,Z1977⟩,⟨Z2701,Z6312,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7182,(R u68 Z365 68)⟩,⟨Z1302,(R Z5169 u109 109),Z1302,Z1302⟩,⟨Z2140,(R (R Z5766 u106 106) u109 109),Z2140,Z2140⟩,⟨(R u53 Z2817 53),Z6545,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4326,Z7338,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1505,(R Z5397 u90 90),Z1505,Z1505⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5842,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3010 57),Z6769,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z864,(R Z4554 u106 106),Z7525,Z864⟩,⟨(R Z1763 u106 106),Z5525,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2485,Z6078,Z2485,Z2485⟩,⟨(R u64 Z3267 64),Z6906,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,Z7080,(R u68 Z169 68)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z2014,Z5703,Z2014,Z2014⟩,⟨(R u53 Z2723 53),Z6366,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,Z7212,(R u65 Z422 65)⟩,⟨Z1367,(R Z5313 u90 90),Z1367,Z1367⟩,⟨Z2215,(R Z5783 u106 106),Z2215,Z2215⟩,⟨Z2878,Z6594,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z660 14),Z4366,Z7365,(R u14 Z660 14)⟩,⟨(R u15 Z1565 15),(R Z5417 u90 90),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5864,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3050,Z6796,Z3050,Z3050⟩⟩,⟨⟨(R Z942 u23 23),(R Z4582 u106 106),Z7691,(R Z942 u23 23)⟩,⟨Z1817,Z5552,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z6973,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4629 u109 109),Z7766,(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5582,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,Z6214,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3727,Z7128,Z228⟩,⟨Z1182,(R Z5107 u109 109),Z1182,Z1182⟩,⟨Z2056,(R Z5726 u109 109),Z2056,Z2056⟩,⟨(R u117 Z2750 117),Z6453,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4158 u109 109),Z7259,(R Z541 u79 79)⟩,⟨(R Z1415 u32 32),(R Z5356 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2243,Z5809,Z2243,Z2243⟩,⟨(R u121 Z2935 121),Z6716,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4418,Z7412,(R u15 Z713 15)⟩,⟨(R u96 Z1643 96),(R Z5472 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2420 15),Z5982,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3104 u128 128),Z6843,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7039,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4672,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1954,(R Z5669 u106 106),Z1954,Z1954⟩,⟨Z2680,Z6266,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3786,Z7161,Z334⟩,⟨Z1235,(R (R Z5149 u106 106) u109 109),Z1235,Z1235⟩,⟨Z2079,(R (R Z5753 u106 106) u109 109),Z2079,Z2079⟩,⟨(R u117 Z2783 117),Z6510,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4290 u90 90),Z7301,(R u68 Z577 68)⟩,⟨Z1471,(R (R Z5380 u90 90) u106 106),Z1471,Z1471⟩,⟨(R Z2289 u106 106),(R Z5829 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2952 57),Z6746,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4512,Z7463,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6040,Z2461,Z2461⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,Z7065,(R u4 Z157 4)⟩,⟨Z1113,Z4706,Z1113,Z1113⟩,⟨Z1988,Z5689,Z1988,Z1988⟩,⟨Z2706,Z6322,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z372 68),Z3837,Z7190,(R u68 Z372 68)⟩,⟨Z1313,Z5176,Z1313,Z1313⟩,⟨Z2151,(R Z5770 u106 106),Z2151,Z2151⟩,⟨(R u117 Z2834 117),Z6550,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4336,Z7344,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1509,(R Z5403 u90 90),Z1509,Z1509⟩,⟨(R u46 Z2356 46),Z5849,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3014 57),Z6776,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,(R Z4561 u106 106),Z7534,Z888⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨(R (R Z2501 u110 110) u128 128),Z6094,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R u64 Z3275 64),Z6910,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3682,Z7090,(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),(R (R Z5078 u90 90) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2023,Z5707,Z2023,Z2023⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,Z7229,(R u65 Z430 65)⟩,⟨Z1375,(R Z5320 u90 90),Z1375,Z1375⟩,⟨Z2220,(R Z5787 u106 106),Z2220,Z2220⟩,⟨(R Z2906 u128 128),Z6618,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4382 u106 106),Z7375,(R u14 Z664 14)⟩,⟨(R u96 Z1580 96),Z5429,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨(R u64 Z3070 64),Z6803,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u87 Z954 87),(R Z4590 u109 109),Z7699,(R u87 Z954 87)⟩,⟨(R u4 Z1827 4),(R Z5560 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z6162,Z2582,Z2582⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z6992,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4640 u109 109),Z7788,(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z5586,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,Z6234,Z2649,Z2649⟩⟩,⟨⟨(R u14 Z248 14),Z3735,Z7132,(R u14 Z248 14)⟩,⟨(R u87 Z1211 87),Z5112,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2062,(R Z5731 u109 109),Z2062,Z2062⟩,⟨(R u53 Z2754 53),Z6470,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z546,Z4180,Z7275,Z546⟩,⟨(R u96 Z1425 96),(R Z5362 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2263,Z5816,Z2263,Z2263⟩,⟨(R u121 Z2939 121),Z6728,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4480,Z7432,(R u15 Z717 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5482 u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6851,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3574,Z7044,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4680,Z1088,Z1088⟩,⟨Z1966,Z5673,Z1966,Z1966⟩,⟨Z2693,Z6286,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z341 4),Z3792,Z7173,(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),(R Z5154 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),(R Z5757 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2787 117),Z6533,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4306 u90 90),Z7309,(R u68 Z586 68)⟩,⟨Z1479,(R Z5384 u90 90),Z1479,Z1479⟩,⟨Z2293,(R Z5833 u109 109),Z2293,Z2293⟩,⟨(R u121 Z2973 121),Z6754,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4524 u109 109),Z7480,(R u96 Z804 96)⟩,⟨Z1734,Z5505,Z1734,Z1734⟩,⟨(R u64 (R u46 Z2466 46) 64),Z6050,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,Z7071,(R u68 Z161 68)⟩,⟨Z1118,Z4717,Z1118,Z1118⟩,⟨Z2003,Z5694,Z2003,Z2003⟩,⟨Z2713,Z6340,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z379 68),Z3854,Z7194,(R u68 Z379 68)⟩,⟨Z1347,Z5183,Z1347,Z1347⟩,⟨Z2193,(R Z5774 u106 106),Z2193,Z2193⟩,⟨(R u117 Z2844 117),Z6562,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4344,Z7351,(R (R Z651 u79 79) u109 109)⟩,⟨(R u14 Z1519 14),(R Z5407 u90 90),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2360 46),Z5855,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z3028 121),Z6782,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4566 u106 106),Z7588,(R Z914 u90 90)⟩,⟨Z1797,(R (R Z5543 u106 106) u109 109),Z1797,Z1797⟩,⟨(R (R Z2506 u110 110) u128 128),Z6114,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R u64 Z3285 64),Z6917,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3690,Z7108,(R u1 Z180 1)⟩,⟨(R u87 Z1164 87),(R Z5086 u90 90),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2027,(R Z5712 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2737 117),Z6394,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u14 Z459 14),Z3892,Z7238,(R u14 Z459 14)⟩,⟨Z1384,(R Z5328 u90 90),Z1384,Z1384⟩,⟨Z2225,(R Z5793 u109 109),Z2225,Z2225⟩,⟨(R Z2910 u128 128),Z6642,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4392 u109 109),Z7386,(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1586 96),Z5448,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2408 15),Z5872,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3086,Z6824,Z3086,Z3086⟩⟩,⟨⟨Z967,Z4608,Z7724,Z967⟩,⟨(R u4 Z1834 4),(R Z5564 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,Z6176,Z2601,Z2601⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3424,Z6943,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4616,Z7739,(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5570,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2608,Z6190,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3716,Z7116,(R u65 Z208 65)⟩,⟨(R u87 Z1175 87),(R Z5094 u109 109),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2038,Z5719,Z2038,Z2038⟩,⟨(R u117 Z2742 117),Z6414,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4134,Z7249,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1391,(R Z5334 u90 90),Z1391,Z1391⟩,⟨Z2236,Z5800,Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z6666,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4402,Z7399,(R u15 Z706 15)⟩,⟨(R u87 Z1597 87),Z5462,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2413,Z5962,Z2413,Z2413⟩,⟨Z3094,Z6833,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,Z7004,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4648 u109 109),Z7840,(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z5662,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z6250,Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3756,Z7140,(R Z279 u78 78)⟩,⟨(R u96 Z1219 96),Z5131,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2068,Z5743,Z2068,Z2068⟩,⟨(R u53 Z2760 53),Z6493,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4254 u90 90),Z7294,(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),(R Z5371 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2273,(R Z5821 u109 109),Z2273,Z2273⟩,⟨(R u121 Z2944 121),Z6737,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4496,Z7444,(R u15 Z722 15)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R (R Z2451 u79 79) u109 109),Z6018,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3158,Z6869,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3582,Z7056,(R u4 Z145 4)⟩,⟨Z1100,Z4690,Z1100,Z1100⟩,⟨(R Z1974 u110 110),(R Z5680 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2698,Z6306,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z352 4),Z3803,Z7179,(R u4 Z352 4)⟩,⟨Z1291,(R Z5165 u109 109),Z1291,Z1291⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5763 u106 106) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u53 Z2807 53),Z6540,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z595,(R Z4312 u90 90),Z7333,Z595⟩,⟨Z1498,(R (R Z5394 u90 90) u109 109),Z1498,Z1498⟩,⟨(R u46 Z2349 46),Z5838,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3001 57),Z6765,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4540,Z7516,(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z5522 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2472,Z6066,Z2472,Z2472⟩,⟨Z3263,Z6901,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3637,Z7076,(R u68 Z166 68)⟩,⟨Z1124,Z4724,Z1124,Z1124⟩,⟨Z2010,Z5699,Z2010,Z2010⟩,⟨Z2718,Z6361,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7200,(R u65 Z415 65)⟩,⟨Z1358,Z5190,Z1358,Z1358⟩,⟨Z2210,(R Z5779 u106 106),Z2210,Z2210⟩,⟨Z2859,Z6589,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z657 14),Z4360,Z7359,(R u14 Z657 14)⟩,⟨(R u96 Z1541 96),(R Z5414 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 Z2365 46),Z5861,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 Z3039 121),Z6788,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4576 u106 106),Z7675,(R Z938 u23 23)⟩,⟨Z1814,(R Z5548 u106 106),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6131,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z6956,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4624 u109 109),Z7752,(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5576,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,Z6202,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3722,Z7123,(R u65 Z218 65)⟩,⟨(R u87 Z1179 87),Z5101,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,Z5723,Z2053,Z2053⟩,⟨(R u117 Z2747 117),Z6430,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,(R Z4149 u106 106),Z7254,Z529⟩,⟨Z1396,(R (R Z5353 u90 90) u106 106),Z1396,Z1396⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z6702,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4412,Z7403,(R u15 Z710 15)⟩,⟨(R u96 Z1637 96),(R Z5468 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2417 15),Z5972,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3101 u128 128),Z6839,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7028,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z4660,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1939 46),(R Z5666 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2670,Z6258,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z317 87),Z3780,Z7155,(R u87 Z317 87)⟩,⟨Z1224,Z5141,Z1224,Z1224⟩,⟨Z2073,Z5750,Z2073,Z2073⟩,⟨(R u117 Z2780 117),Z6498,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4274 u90 90) u106 106),Z7298,(R u4 Z564 4)⟩,⟨Z1450,(R (R Z5376 u90 90) u106 106),Z1450,Z1450⟩,⟨Z2278,(R Z5826 u109 109),Z2278,Z2278⟩,⟨(R u57 Z2949 57),Z6742,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4506,Z7456,(R u15 Z728 15)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 (R u46 Z2457 46) 64),Z6034,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,⟨(R Z3206 u128 128),Z6881,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3587,Z7060,(R u4 Z154 4)⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨Z1982,(R Z5685 u109 109),Z1982,Z1982⟩,⟨Z2703,Z6314,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z366 68),Z3830,Z7183,(R u68 Z366 68)⟩,⟨Z1305,(R Z5170 u109 109),Z1305,Z1305⟩,⟨Z2145,(R (R Z5767 u106 106) u109 109),Z2145,Z2145⟩,⟨(R u53 Z2818 53),Z6546,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4330 u106 106),Z7340,(R u14 Z609 14)⟩,⟨(R u14 Z1506 14),(R Z5399 u90 90),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2353 46),Z5843,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3011 57),Z6770,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R Z4556 u106 106),Z7526,Z882⟩,⟨(R Z1764 u106 106),Z5526,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2487,Z6082,Z2487,Z2487⟩,⟨(R u64 Z3269 64),Z6907,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,Z7085,(R u68 Z170 68)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z2018,Z5704,Z2018,Z2018⟩,⟨(R u53 Z2725 53),Z6368,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,Z7217,(R u65 Z424 65)⟩,⟨Z1370,(R Z5315 u90 90),Z1370,Z1370⟩,⟨Z2216,(R Z5784 u106 106),Z2216,Z2216⟩,⟨(R u64 Z2879 64),Z6602,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4368,Z7367,(R u46 (R u14 Z661 14) 46)⟩,⟨Z1566,Z5419,Z1566,Z1566⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨Z3052,Z6797,Z3052,Z3052⟩⟩,⟨⟨(R Z943 u23 23),(R Z4584 u106 106),Z7692,(R Z943 u23 23)⟩,⟨Z1818,Z5555,Z1818,Z1818⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3351,Z6927,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z6982,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4634 u109 109),Z7779,(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5583,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,Z6222,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z230 14),Z3729,Z7129,(R u14 Z230 14)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5108,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2058,(R Z5728 u109 109),Z2058,Z2058⟩,⟨(R u117 Z2751 117),Z6454,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z543,Z4162,Z7260,Z543⟩,⟨Z1418,(R Z5357 u90 90),Z1418,Z1418⟩,⟨Z2245,Z5812,Z2245,Z2245⟩,⟨(R u121 Z2936 121),Z6719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4472,Z7424,(R u15 Z714 15)⟩,⟨(R u96 Z1644 96),Z5478,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2421 15),Z5986,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,Z7040,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R Z5670 u106 106),Z1957,Z1957⟩,⟨Z2681,Z6270,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z335 4),Z3787,Z7164,(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R Z5150 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2081,(R Z5754 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2784 117),Z6514,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4292 u90 90),Z7302,(R u68 Z580 68)⟩,⟨Z1472,(R (R Z5381 u90 90) u106 106),Z1472,Z1472⟩,⟨(R Z2290 u106 106),(R Z5830 u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2954 57),Z6748,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4516 u106 106),Z7471,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨Z2463,Z6042,Z2463,Z2463⟩,⟨(R u64 Z3221 64),Z6889,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,Z7066,(R u4 Z158 4)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨Z1995,Z5691,Z1995,Z1995⟩,⟨Z2707,Z6326,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z373 68),Z3839,Z7191,(R u68 Z373 68)⟩,⟨Z1341,Z5177,Z1341,Z1341⟩,⟨Z2152,(R Z5771 u106 106),Z2152,Z2152⟩,⟨(R u117 Z2835 117),Z6552,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4338 u109 109),Z7347,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1510 14),(R Z5404 u90 90),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5852,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u57 Z3015 57),Z6777,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z903,(R Z4562 u106 106),Z7552,Z903⟩,⟨Z1788,Z5535,Z1788,Z1788⟩,⟨(R (R Z2503 u110 110) u128 128),Z6102,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R u64 Z3276 64),Z6911,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3683,Z7093,(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),(R (R Z5080 u90 90) u109 109),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2024,(R (R Z5709 u106 106) u109 109),Z2024,Z2024⟩,⟨(R u53 Z2732 53),Z6382,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3886,Z7232,(R u65 Z431 65)⟩,⟨Z1376,(R Z5324 u90 90),Z1376,Z1376⟩,⟨Z2222,(R Z5788 u106 106),Z2222,Z2222⟩,⟨(R Z2907 u128 128),Z6622,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4384 u106 106),Z7378,(R u46 (R u14 Z665 14) 46)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5430,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u15 Z2405 15),Z5869,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3071 64),Z6819,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u87 Z956 87),(R Z4592 u109 109),Z7700,(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),(R Z5561 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6170,Z2585,Z2585⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,Z6995,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4641 u109 109),Z7789,(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5653 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,Z6236,Z2659,Z2659⟩⟩,⟨⟨Z251,Z3737,Z7134,Z251⟩,⟨(R u87 Z1212 87),Z5113,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2064,Z5732,Z2064,Z2064⟩,⟨(R u53 Z2755 53),Z6474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4182,Z7280,(R u4 Z548 4)⟩,⟨(R u96 Z1426 96),(R (R Z5363 u90 90) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2264,(R Z5817 u109 109),Z2264,Z2264⟩,⟨(R u121 Z2940 121),Z6732,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4482 u109 109),Z7434,(R u15 Z718 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5484 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2444,Z5998,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6853,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3575,Z7048,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z4682,Z1090,Z1090⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,⟨Z2694,Z6294,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z345 4),Z3793,Z7175,(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),(R Z5155 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z5758 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2788 117),Z6534,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4308 u90 90),Z7310,(R u68 Z587 68)⟩,⟨Z1481,(R Z5388 u90 90),Z1481,Z1481⟩,⟨(R Z2294 u106 106),(R Z5834 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2974 121),Z6755,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4525,Z7490,(R (R Z806 u78 78) u79 79)⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨(R u46 Z2467 46),Z6054,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3258 u128 128),Z6894,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7072,(R u68 Z162 68)⟩,⟨Z1119,Z4718,Z1119,Z1119⟩,⟨Z2005,Z5695,Z2005,Z2005⟩,⟨Z2714,Z6342,Z2714,Z2714⟩⟩,⟨⟨Z387,Z3860,Z7195,Z387⟩,⟨Z1349,Z5185,Z1349,Z1349⟩,⟨Z2194,(R Z5775 u106 106),Z2194,Z2194⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6570,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4346,Z7353,(R u14 Z653 14)⟩,⟨(R u14 Z1520 14),(R Z5408 u90 90),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5856,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u121 Z3029 121),Z6783,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4568 u106 106),Z7634,(R Z915 u90 90)⟩,⟨Z1799,(R Z5544 u106 106),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6919,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3691,Z7109,(R u1 Z186 1)⟩,⟨(R u87 Z1165 87),(R Z5087 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2028,(R Z5713 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z464,Z3970,Z7239,Z464⟩,⟨Z1387,(R Z5329 u90 90),Z1387,Z1387⟩,⟨Z2228,(R Z5794 u109 109),Z2228,Z2228⟩,⟨(R Z2911 u128 128),Z6644,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4394,Z7389,(R u14 Z669 14)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5449,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2409,Z5914,Z2409,Z2409⟩,⟨Z3087,Z6826,Z3087,Z3087⟩⟩,⟨⟨Z970,Z4609,Z7730,Z970⟩,⟨(R u4 Z1836 4),(R Z5565 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z6178,Z2602,Z2602⟩,⟨Z3413,Z6938,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z6944,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4618,Z7743,(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5571,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2610,Z6193,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z212 65),Z3718,Z7118,(R u65 Z212 65)⟩,⟨(R u87 Z1176 87),Z5095,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2044,Z5720,Z2044,Z2044⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z4136,Z7250,Z493⟩,⟨Z1392,(R Z5336 u90 90),Z1392,Z1392⟩,⟨Z2237,Z5801,Z2237,Z2237⟩,⟨(R u57 Z2929 57),Z6678,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4406,Z7400,(R u15 Z707 15)⟩,⟨(R u96 Z1633 96),(R (R Z5465 u106 106) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2414 15),Z5966,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3098,Z6834,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,Z7006,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4650,Z7846,Z1023⟩,⟨Z1924,(R Z5663 u106 106),Z1924,Z1924⟩,⟨Z2667,Z6253,Z2667,Z2667⟩⟩,⟨⟨(R Z280 u78 78),Z3763,Z7142,(R Z280 u78 78)⟩,⟨Z1221,Z5134,Z1221,Z1221⟩,⟨Z2070,Z5745,Z2070,Z2070⟩,⟨(R u53 Z2761 53),Z6494,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4258 u90 90),Z7295,(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),(R (R Z5373 u90 90) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,(R Z5822 u109 109),Z2274,Z2274⟩,⟨(R u121 Z2945 121),Z6738,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4498,Z7450,(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),Z5490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u79 79),Z6020,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u64 (R u46 Z3170 46) 64),Z6871,(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3583,Z7057,(R u4 Z149 4)⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨(R Z1975 u110 110),(R Z5681 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2699,Z6309,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z353 4),Z3805,Z7180,(R u4 Z353 4)⟩,⟨Z1299,(R Z5166 u109 109),Z1299,Z1299⟩,⟨(R u46 Z2137 46),(R (R Z5764 u106 106) u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2808 53),Z6541,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z599,Z4314,Z7334,Z599⟩,⟨Z1499,(R (R Z5395 u90 90) u109 109),Z1499,Z1499⟩,⟨(R u46 Z2350 46),Z5839,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3002 57),Z6767,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4550,Z7522,(R u65 Z849 65)⟩,⟨Z1761,Z5523,Z1761,Z1761⟩,⟨(R u64 Z2473 64),Z6070,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 Z3265 64),Z6902,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3639,Z7077,(R u68 Z167 68)⟩,⟨Z1125,Z4726,Z1125,Z1125⟩,⟨Z2011,Z5701,Z2011,Z2011⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7204,(R u65 Z418 65)⟩,⟨Z1363,Z5191,Z1363,Z1363⟩,⟨Z2212,(R Z5780 u106 106),Z2212,Z2212⟩,⟨(R u64 Z2876 64),Z6590,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4362,Z7360,(R u14 Z658 14)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5415 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5862,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u121 Z3040 121),Z6790,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z940 u23 23),(R Z4578 u106 106),Z7685,(R Z940 u23 23)⟩,⟨Z1815,(R Z5549 u106 106),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6132,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z6961,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4626 u109 109),Z7760,(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5577,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6206,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3725,Z7125,(R u65 Z219 65)⟩,⟨(R u87 Z1180 87),Z5103,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,Z5724,Z2054,Z2054⟩,⟨(R u117 Z2748 117),Z6440,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,(R Z4150 u106 106),Z7255,Z535⟩,⟨Z1398,(R Z5354 u90 90),Z1398,Z1398⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z6713,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4414,Z7408,(R u15 Z711 15)⟩,⟨(R u96 Z1638 96),(R Z5469 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2418,Z5974,Z2418,Z2418⟩,⟨Z3102,Z6840,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7037,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4668,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u46 Z1942 46),(R Z5667 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2671,Z6260,Z2671,Z2671⟩⟩,⟨⟨(R u87 Z323 87),Z3783,Z7158,(R u87 Z323 87)⟩,⟨(R u96 Z1226 96),Z5146,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2076,Z5751,Z2076,Z2076⟩,⟨(R u117 Z2781 117),Z6502,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4282 u90 90) u109 109),Z7299,(R u4 Z566 4)⟩,⟨Z1469,(R (R Z5378 u90 90) u106 106),Z1469,Z1469⟩,⟨Z2285,(R Z5827 u109 109),Z2285,Z2285⟩,⟨(R u57 Z2950 57),Z6743,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4508,Z7458,(R u15 Z729 15)⟩,⟨(R u65 Z1698 65),Z5496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6036,Z2459,Z2459⟩,⟨(R (R Z3207 u110 110) u128 128),Z6884,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,Z7062,(R u4 Z155 4)⟩,⟨Z1108,Z4702,Z1108,Z1108⟩,⟨Z1984,(R Z5686 u109 109),Z1984,Z1984⟩,⟨Z2704,Z6316,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z367 68),Z3833,Z7185,(R u68 Z367 68)⟩,⟨Z1310,(R Z5171 u109 109),Z1310,Z1310⟩,⟨(R u46 Z2147 46),(R Z5768 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2820 53),Z6548,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4332 u106 106),Z7341,(R u15 Z615 15)⟩,⟨Z1507,(R Z5401 u90 90),Z1507,Z1507⟩,⟨(R u46 Z2354 46),Z5847,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3012 57),Z6773,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,(R (R Z4558 u106 106) u109 109),Z7528,Z885⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨Z2489,Z6090,Z2489,Z2489⟩,⟨(R u64 Z3270 64),Z6908,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3649,Z7086,(R u68 Z171 68)⟩,⟨(R u87 Z1156 87),(R Z5074 u90 90),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2020,Z5705,Z2020,Z2020⟩,⟨(R u53 Z2728 53),Z6370,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,Z7222,(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5317 u90 90) u106 106),Z1372,Z1372⟩,⟨Z2217,(R Z5785 u106 106),Z2217,Z2217⟩,⟨Z2897,Z6606,Z2897,Z2897⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4374,Z7368,(R u46 (R u14 Z662 14) 46)⟩,⟨(R u15 Z1569 15),(R Z5421 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,⟨(R u64 Z3058 64),Z6798,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u87 Z948 87),(R Z4586 u106 106),Z7694,(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6146,Z2576,Z2576⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z6983,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4636 u109 109),Z7782,(R u68 Z1004 68)⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨Z2647,Z6224,Z2647,Z2647⟩⟩,⟨⟨(R u14 Z237 14),Z3730,Z7130,(R u14 Z237 14)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5109,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2059,(R Z5729 u109 109),Z2059,Z2059⟩,⟨(R u117 Z2752 117),Z6462,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4170,Z7262,(R Z544 u79 79)⟩,⟨(R Z1419 u32 32),(R Z5359 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,⟨(R u121 Z2937 121),Z6721,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4474 u106 106),Z7428,(R u15 Z715 15)⟩,⟨(R u96 Z1646 96),Z5479,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2432,Z5989,Z2432,Z2432⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6846,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,Z7042,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4676,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,(R Z5671 u106 106),Z1962,Z1962⟩,⟨Z2689,Z6282,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z339 4),Z3789,Z7165,(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z5151 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R Z5755 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2785 117),Z6524,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4298 u90 90),Z7304,(R u68 Z581 68)⟩,⟨Z1473,(R (R Z5382 u90 90) u109 109),Z1473,Z1473⟩,⟨(R Z2291 u106 106),(R Z5831 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2955 57),Z6749,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z773 14),Z4520,Z7474,(R u14 Z773 14)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R u64 Z2464 64),Z6044,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3237,Z6890,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3595,Z7068,(R u68 Z159 68)⟩,⟨Z1115,Z4714,Z1115,Z1115⟩,⟨Z1998,Z5692,Z1998,Z1998⟩,⟨Z2709,Z6330,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z377 68),Z3840,Z7192,(R u68 Z377 68)⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨(R u46 Z2154 46),(R Z5772 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6557,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4341,Z7348,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1517 14),(R Z5405 u90 90),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5853,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u121 Z3026 121),Z6779,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4563 u106 106),Z7564,(R Z911 u90 90)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R (R Z2504 u110 110) u128 128),Z6106,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R u64 Z3278 64),Z6912,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z7096,Z175⟩,⟨(R u87 Z1162 87),(R Z5081 u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2025,(R Z5710 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2735 53),Z6384,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z3889,Z7235,Z436⟩,⟨Z1377,(R Z5325 u90 90),Z1377,Z1377⟩,⟨Z2223,(R Z5789 u109 109),Z2223,Z2223⟩,⟨Z2908,Z6630,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z666 14),Z4386,Z7380,(R u14 Z666 14)⟩,⟨(R u96 Z1583 96),(R Z5444 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2406,Z5870,Z2406,Z2406⟩,⟨Z3072,Z6820,Z3072,Z3072⟩⟩,⟨⟨Z958,Z4596,Z7703,Z958⟩,⟨(R u4 Z1831 4),(R Z5562 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,Z6172,Z2598,Z2598⟩,⟨Z3359,Z6935,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,Z6998,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4642 u109 109),Z7805,(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z5656,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6238,Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3738,Z7135,(R Z275 u78 78)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5114,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2065,Z5737,Z2065,Z2065⟩,⟨(R u53 Z2757 53),Z6482,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4184,Z7281,(R u4 Z551 4)⟩,⟨(R u96 Z1427 96),(R (R Z5365 u90 90) u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2265,(R Z5818 u109 109),Z2265,Z2265⟩,⟨(R u121 Z2941 121),Z6733,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4484 u109 109),Z7435,(R u15 Z719 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5485 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2448 u109 109),Z6002,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6854,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3577,Z7050,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4684,Z1093,Z1093⟩,⟨(R Z1971 u110 110),Z5675,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2695,Z6296,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z346 4),Z3797,Z7176,(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5156 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5759 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),Z6535,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4309 u90 90),Z7315,(R u68 Z589 68)⟩,⟨Z1495,(R (R Z5390 u90 90) u109 109),Z1495,Z1495⟩,⟨(R u46 Z2299 46),(R Z5835 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2977 121),Z6759,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4527,Z7506,(R u1 Z814 1)⟩,⟨Z1736,Z5507,Z1736,Z1736⟩,⟨(R u64 (R u46 Z2468 46) 64),Z6058,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨(R Z3259 u128 128),Z6895,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3632,Z7073,(R u68 Z163 68)⟩,⟨Z1121,Z4719,Z1121,Z1121⟩,⟨Z2007,Z5696,Z2007,Z2007⟩,⟨Z2715,Z6350,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3861,Z7196,(R u1 Z389 1)⟩,⟨Z1351,Z5186,Z1351,Z1351⟩,⟨Z2196,(R Z5776 u106 106),Z2196,Z2196⟩,⟨(R u117 Z2846 117),Z6578,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4350,Z7354,(R u14 Z654 14)⟩,⟨(R u96 Z1528 96),(R Z5410 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2362 46),Z5858,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 Z3036 121),Z6784,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z916 u90 90),(R Z4569 u106 106),Z7637,(R Z916 u90 90)⟩,⟨Z1802,(R Z5545 u106 106),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6126,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6920,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3692,Z7112,(R u65 Z202 65)⟩,⟨(R u87 Z1167 87),Z5088,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2029,(R Z5715 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4126 u90 90),Z7241,(R (R Z487 u78 78) u90 90)⟩,⟨Z1388,(R (R Z5330 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2230,(R Z5795 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2921 57),Z6646,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4396,Z7390,(R u46 (R u14 Z670 14) 46)⟩,⟨(R u87 Z1590 87),Z5450,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u15 Z2410 15),Z5927,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3088,Z6827,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z973 4),Z4610,Z7733,(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5566,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2605,Z6182,Z2605,Z2605⟩,⟨Z3415,Z6939,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32117 ok32117)
