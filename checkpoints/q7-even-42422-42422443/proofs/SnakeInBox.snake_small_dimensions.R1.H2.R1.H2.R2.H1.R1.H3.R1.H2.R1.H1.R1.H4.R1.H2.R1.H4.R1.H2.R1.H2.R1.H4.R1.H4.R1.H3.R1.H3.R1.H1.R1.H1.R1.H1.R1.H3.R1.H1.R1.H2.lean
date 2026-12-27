import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21225 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150620983040286703660) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 8559964868217642598414) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 1153035866433257532) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14093884496544365527102)) (node (node (lf 1204243) (lf 9298276032309361573990) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 1153049057888632852) (lf 34638710399003) (lf 34638710399003)) (lf 6241853521) (lf 3457327)) (node (node (lf 18144022421519) (lf 1044959918455324698) (lf 18144022421519) (lf 18144022421519)) (node (lf 15369543875) (lf 891797394923503642) (lf 15369543875) (lf 15369543875)) (lf 1663147) (lf 3424615)) (node (node (lf 3825606697) (lf 1022435875420307518) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 7674692301558441803812) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517) (lf 138550545711156))) (node (node (node (lf 1006739467) (lf 7600977391653600460852) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 936826793187606542) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 990900775981645894) (lf 50033349713947) (lf 50033349713947)) (lf 17249042680)) (node (node (lf 151734215417874) (lf 124803965763596) (lf 151734215417874) (lf 151734215417874)) (node (lf 9224227824150620029082) (lf 855766396733489174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076773038304280644) (lf 3440955)) (node (node (lf 87421577519247) (lf 16845094944) (lf 87421577519247) (lf 87421577519247)) (node (lf 1777873) (lf 828759092217905184) (lf 1777873) (lf 1777873)) (lf 16980484301) (lf 3424627)) (node (node (lf 12550758539) (lf 972891875365814352) (lf 12550758539) (lf 12550758539)) (node (lf 5436465229) (lf 972868785286086694) (lf 5436465229) (lf 5436465229)) (lf 17114783975) (lf 136353133035596))) (node (node (node (lf 1207006482650996746) (lf 139651802185806) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 99517816152213) (lf 7674701296663068655630) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718605901) (lf 140752253075548) (lf 68725718605901) (lf 68725718605901)) (lf 3326221)) (node (node (lf 3825410071) (lf 1022420479438716948) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198956) (lf 828744801116946454) (lf 138551150198956) (lf 138551150198956)) (lf 7047274597) (lf 3293511)) (node (node (lf 1351717) (lf 1022421580158320678) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 140749836845088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718415) (lf 3506557)) (node (node (lf 103915728511117) (lf 140753059471464) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 7674737344151785357360) (lf 14430134419) (lf 14430134419)) (lf 1153058410315186360) (lf 138553901154406))) (node (node (node (lf 113811198828687) (lf 8412643151291691417676) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544570687526) (lf 882786895388737556) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 8523603999) (lf 3195163)) (node (node (lf 102815008776331) (lf 1022438071759241238) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015844126878) (lf 846761396367786010) (lf 105015844126878) (lf 105015844126878)) (lf 909387) (lf 3440987)) (node (node (lf 1368103) (lf 1022424879901212728) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 972891874627551264) (lf 121510062301381) (lf 121510062301381)) (lf 679987) (lf 119857371365406)) (node (node (lf 105015240155307) (lf 7674692288364302270476) (lf 105015240155307) (lf 105015240155307)) (node (lf 120960776175764) (lf 8117423177522647384120) (lf 120960776175764) (lf 120960776175764)) (lf 14020088513050675216444) (lf 8412697169198452523038)))) (node (node (node (node (lf 1161964990027153418) (lf 113261375242286) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 11215841098488869093392) (lf 7010456380421731205134) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401625) (lf 990895278423507004) (lf 5973401625) (lf 5973401625)) (lf 141304358887615)) (node (node (lf 10134659219) (lf 1022399588180606988) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 6936669408524805292054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585318752055656528) (lf 3309873)) (node (node (lf 52229017165839) (lf 124806918242336) (lf 52229017165839) (lf 52229017165839)) (node (lf 1468220762757849154) (lf 990876586725834778) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1024109) (lf 3359083)) (node (node (lf 3154485291) (lf 1044959920871243838) (lf 3154485291) (lf 3154485291)) (node (lf 100949364581849158054887438) (lf 1153035864822644772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121147495) (lf 1687630))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (node (lf 33538930286629) (lf 140747018076174) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 1153040265822011472) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326211)) (node (node (lf 12080816274) (lf 1022408384407977998) (lf 12080816274) (lf 12080816274)) (node (lf 1548349) (lf 82469680578582) (lf 1548349) (lf 1548349)) (lf 1062977070778040484) (lf 3195197)) (node (node (lf 87421510402190) (lf 1022408385884373028) (lf 87421510402190) (lf 87421510402190)) (node (lf 5302231115) (lf 891809487940616224) (lf 5302231115) (lf 5302231115)) (lf 1040495) (lf 3375481)) (node (node (lf 26941055082509) (lf 1044959922079203408) (lf 26941055082509) (lf 26941055082509)) (node (lf 663569) (lf 6936804530807277813808) (lf 663569) (lf 663569)) (lf 66527500640313) (lf 139651802185806))) (node (node (node (lf 11543879818) (lf 138552827412566) (lf 11543879818) (lf 11543879818)) (node (lf 103915996881045) (lf 936826794127523854) (lf 103915996881045) (lf 103915996881045)) (lf 139103053766861) (lf 3178773)) (node (node (lf 5972893717) (lf 1022435872601735188) (lf 5972893717) (lf 5972893717)) (node (lf 4228341791) (lf 7674701301061115166742) (lf 4228341791) (lf 4228341791)) (lf 8121032805) (lf 3359055)) (node (node (lf 10773348923201055662114) (lf 1022435873809694758) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132727140365) (lf 990895278289027104) (lf 51132727140365) (lf 51132727140365)) (lf 1657385143260479568) (lf 3408255)) (node (node (lf 8707709976289488486564) (lf 693631314737446924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564352197) (lf 8560226095687728234544) (lf 14564352197) (lf 14564352197)) (lf 1024123) (lf 95668115193886))) (node (node (node (lf 113261375897743) (lf 9371909871923351961676) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825639465) (lf 7674584206371291693076) (lf 3825639465) (lf 3825639465)) (lf 69825364451407) (lf 3277089)) (node (node (lf 120409073868939) (lf 137999044313114) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650795946142) (lf 84668703834138) (lf 139650795946142) (lf 139650795946142)) (lf 614443) (lf 3318163)) (node (node (lf 11678310562) (lf 1022424880169648188) (lf 11678310562) (lf 11678310562)) (node (lf 130306155323533) (lf 140751447654432) (lf 130306155323533) (lf 130306155323533)) (lf 2023603) (lf 138549069316126)) (node (node (lf 105015240155279) (lf 5682263785514463297550) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 7969930289725995352120) (lf 52232775720983) (lf 52232775720983)) (lf 141304224653501) (lf 95669054717996)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (node (lf 1450156) (lf 8559982882616152113166) (lf 1450156) (lf 1450156)) (node (lf 16711885015) (lf 7969930293024530235454) (lf 16711885015) (lf 16711885015)) (lf 1153061709118554302)) (node (node (lf 10403111059) (lf 1022408384273760268) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559987) (lf 7674539171474529533974) (lf 105016045559987) (lf 105016045559987)) (lf 827491) (lf 3408183)) (node (node (lf 52228882915351) (lf 138001460477984) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023109831) (lf 792723697592205344) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 3375473)) (node (node (lf 3959775243) (lf 1022438074846249028) (lf 3959775243) (lf 3959775243)) (node (lf 114912858267791) (lf 7674674288259443916838) (lf 114912858267791) (lf 114912858267791)) (lf 8523800663) (lf 1884262))) (node (node (node (lf 13624254603) (lf 8486529196882861523002) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 7674638246268285353998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126020867820241098) (lf 1044949469739335760) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211529)) (node (node (lf 118208171532435) (lf 1022425976594284558) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570810925) (lf 7674593214670058078230) (lf 68723570810925) (lf 68723570810925)) (lf 57731273252903) (lf 3547567)) (node (node (lf 2214846481) (lf 1022421580024102948) (lf 2214846481) (lf 2214846481)) (node (lf 13758980291) (lf 96763331870752) (lf 13758980291) (lf 13758980291)) (lf 7449927759) (lf 3473785)) (node (node (lf 90673421238059478307651596) (lf 124809066037336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586627) (lf 7969840213335401267248) (lf 6107586627) (lf 6107586627)) (lf 141303956299993) (lf 139652339056726))) (node (node (node (lf 13691617421) (lf 138553095848026) (lf 13691617421) (lf 13691617421)) (node (lf 846776247694688404) (lf 140747018584078) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376087631) (lf 3293461)) (node (node (lf 1269787) (lf 124804636344342) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 1153035863883120662) (lf 69823216705567) (lf 69823216705567)) (lf 136904835916005) (lf 3490127)) (node (node (lf 125905692565667) (lf 828759095103651888) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827885064449117683724) (lf 972881979022753824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958563) (lf 3539327)) (node (node (lf 8707709976289488437388) (lf 1044912086343483404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832836805) (lf 1153040263674527792) (lf 14832836805) (lf 14832836805)) (lf 2072827) (lf 126454441230366))) (node (node (node (lf 3288473615) (lf 9371927887421373104206) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 8560117993903508357140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 52232641437727) (lf 3309861)) (node (node (lf 981886983952621706) (lf 1130507970409906202) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161600707) (lf 792718203121172506) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 3490145)) (node (node (lf 126455515504802) (lf 972880880249536572) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132676) (lf 120952588042272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859795) (lf 113261241024556)) (node (node (lf 131404458746023) (lf 6124994650483552600078) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215151174) (lf 972878680890736696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606779068) (lf 113261241024556)))) (node (node (node (node (lf 204817) (lf 9371873826633658515502) (lf 204817) (lf 204817)) (node (lf 483379) (lf 828740400520101902) (lf 483379) (lf 483379)) (node (lf 52233044189211) (lf 1153040264614051902) (lf 52233044189211) (lf 52233044189211)) (lf 141304291885304)) (node (node (lf 14161240211) (lf 1022424876948422668) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1153006177068728342) (lf 103916399583387) (lf 103916399583387)) (lf 1859779) (lf 3277113)) (node (node (lf 34636696838159) (lf 124808529051680) (lf 34636696838159) (lf 34636696838159)) (node (lf 1908935) (lf 828753594659684384) (lf 1908935) (lf 1908935)) (lf 7315497005) (lf 3482023)) (node (node (lf 11611234443) (lf 1022435875957178438) (lf 11611234443) (lf 11611234443)) (node (lf 1071971074416656526) (lf 7969849215037097885734) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 974935) (lf 113263388508236))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 828740403070435342) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020317460381850) (lf 1153042465382170712) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326217)) (node (node (lf 14362591383) (lf 124804502126612) (lf 14362591383) (lf 14362591383)) (node (lf 139100906021037) (lf 792716004097916950) (lf 139100906021037) (lf 139100906021037)) (lf 9076870068535266394310) (lf 3342661)) (node (node (lf 12013838499) (lf 1022435873675477028) (lf 12013838499) (lf 12013838499)) (node (lf 14698537163) (lf 936849882931986464) (lf 14698537163) (lf 14698537163)) (lf 7449731119) (lf 3391869)) (node (node (lf 95119232770189) (lf 1044959922884509788) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 855780692532379696) (lf 1728707) (lf 1728707)) (lf 141303956185305) (lf 136354743648356))) (node (node (node (lf 9961448981879765196810) (lf 138553766936676) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228325399) (lf 6789077440436839301140) (lf 4228325399) (lf 4228325399)) (lf 8523604055) (lf 3277079)) (node (node (lf 10404368998033136959498) (lf 1022424877619511318) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911243935) (lf 140747555454998) (lf 105015911243935) (lf 105015911243935)) (lf 893027) (lf 3293529)) (node (node (lf 125355869642914) (lf 1022438073504071728) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1044942872669356064) (lf 114912724082829) (lf 114912724082829)) (lf 974931) (lf 1294366)) (node (node (lf 26941189316623) (lf 7674638245168773726220) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776290500) (lf 7674692312553558081592) (lf 120960776290500) (lf 120960776290500)) (lf 2072701) (lf 8043708244528061857822))) (node (node (node (lf 5435957261) (lf 8486529214475047567450) (lf 5435957261) (lf 5435957261)) (node (lf 2031801) (lf 855765299369590804) (lf 2031801) (lf 2031801)) (lf 6376103969) (lf 3309863)) (node (node (lf 18144022454295) (lf 1022435873004388378) (lf 18144022454295) (lf 18144022454295)) (node (lf 178125984538690) (lf 7010609509406131847194) (lf 178125984538690) (lf 178125984538690)) (lf 1958091) (lf 3424613)) (node (node (lf 7046766631) (lf 1044959920737026108) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 17180639264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389599349) (lf 1474612)) (node (node (lf 8781442908838841073806) (lf 7010438366023221690382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068102) (lf 855787289602146364) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69826438225983) (lf 126455380754476))))) (node (node (node (node (node (lf 286731) (lf 98967723868206) (lf 286731) (lf 286731)) (node (lf 3288719405) (lf 1153003977508569102) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 8117540273311982485564) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 115457101795695841518534718)) (node (node (lf 1543675923) (lf 127558583541864) (lf 1543675923) (lf 1543675923)) (node (lf 33539064422427) (lf 693636808134836246) (lf 33539064422427) (lf 33539064422427)) (lf 6241853473) (lf 3211569)) (node (node (lf 34636831121431) (lf 124805575901216) (lf 34636831121431) (lf 34636831121431)) (node (lf 15369609413) (lf 936833391197290522) (lf 15369609413) (lf 15369609413)) (lf 9224444023323630321834) (lf 3457383)) (node (node (lf 7046832169) (lf 1022438074443595838) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 7674701308757696561188) (lf 52232238784527) (lf 52232238784527)) (lf 7852564533) (lf 1523770))) (node (node (node (lf 1812045835) (lf 9150512901047276126260) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 990869989521358862) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 140750776680518) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162371)) (node (node (lf 1243022086067363858) (lf 1044959917515800588) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9224227824150619963546) (lf 882787994900365334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280612) (lf 3473723)) (node (node (lf 105014032031895) (lf 127558583386144) (lf 105014032031895) (lf 105014032031895)) (node (lf 1908945) (lf 846773490995822624) (lf 1908945) (lf 1908945)) (lf 16980484269) (lf 3473779)) (node (node (lf 1417261) (lf 1022435876628267088) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1153040263003439142) (lf 5436465229) (lf 5436465229)) (lf 17114783959) (lf 139651667968076))) (node (node (node (lf 9887797121270329483274) (lf 119861129461846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103916265447589) (lf 855762000834707470) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369933) (lf 1153049062720471132) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 5972893719) (lf 1022424877485293588) (lf 5972893719) (lf 5972893719)) (node (lf 138551150149804) (lf 1153022669743390742) (lf 138551150149804) (lf 138551150149804)) (lf 66527500755045) (lf 3342663)) (node (node (lf 29140078338083) (lf 1022424878693253158) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 855787287454646304) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 3539325)) (node (node (lf 130304007577741) (lf 639588115048153100) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 7969930285327948841008) (lf 14698569923) (lf 14698569923)) (lf 1153058410315055288) (lf 139653412798566))) (node (node (node (lf 95668115988618) (lf 9150512914241415659596) (lf 95668115988618) (lf 95668115988618)) (node (lf 11437512784544570687510) (lf 891794094777696276) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 52232909938767) (lf 3277083)) (node (node (lf 120407194820747) (lf 124804636852246) (lf 120407194820747) (lf 120407194820747)) (node (lf 139650796044462) (lf 855768595756744730) (lf 139650796044462) (lf 139650796044462)) (lf 909355) (lf 3473755)) (node (node (lf 6912598055) (lf 101161714303032) (lf 6912598055) (lf 6912598055)) (node (lf 114912724033677) (lf 990906273405468704) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586) (lf 125354929586206)) (node (node (lf 97318524510351) (lf 855760901323079692) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 855785090578890808) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532) (lf 8486529181489698734110)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (node (lf 11879694508) (lf 7231817309306648477710) (lf 11879694508) (lf 11879694508)) (node (lf 8120901657) (lf 1153042463503122492) (lf 8120901657) (lf 8120901657)) (lf 1153061709118619886)) (node (node (lf 10403094675) (lf 1022401787203895308) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 7010456384819777716246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585318752055656480) (lf 3391797)) (node (node (lf 52231030448159) (lf 103360737280032) (lf 52231030448159) (lf 52231030448159)) (node (lf 1468229558850871362) (lf 1044919782925385754) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 893005) (lf 3391851)) (node (node (lf 3959791659) (lf 1022425980218163268) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 6789194543922755797030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147479) (lf 1753174))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 747675609777618958) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 990906273539784784) (lf 121510733439179) (lf 121510733439179)) (lf 3416479)) (node (node (lf 1237015) (lf 1022413881966198798) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1044917583901622294) (lf 33539064504365) (lf 33539064504365)) (lf 8707908163813707907236) (lf 3244349)) (node (node (lf 104464276209814) (lf 1022413883442593828) (lf 104464276209814) (lf 104464276209814)) (node (lf 6107537483) (lf 936845484885409824) (lf 6107537483) (lf 6107537483)) (lf 909391) (lf 3408249)) (node (node (lf 33538393350157) (lf 140752723771472) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027440332) (lf 7674674293757002055728) (lf 14027440332) (lf 14027440332)) (lf 13872496543863466164312) (lf 119861129461846))) (node (node (node (lf 13691363466) (lf 139652339056726) (lf 13691363466) (lf 13691363466)) (node (lf 846777897163571364) (lf 1153035863346249742) (lf 846777897163571364) (lf 846777897163571364)) (lf 16980353229) (lf 3195157)) (node (node (lf 3825475609) (lf 124804502634516) (lf 3825475609) (lf 3825475609)) (node (lf 8523341883) (lf 7969849206241004863510) (lf 8523341883) (lf 8523341883)) (lf 7047258153) (lf 3408207)) (node (node (lf 10773348927599102173218) (lf 1022438072832983078) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 51132458639373) (lf 103360401735712) (lf 51132458639373) (lf 51132458639373)) (lf 1657385143260479536) (lf 3441023)) (node (node (lf 8707655931444491223180) (lf 792710503452639244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352149) (lf 1153035865627951152) (lf 14564352149) (lf 14564352149)) (lf 1040507) (lf 102265185058846))) (node (node (node (lf 927837191354310794) (lf 8043744299713359953998) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 7674638249566820237332) (lf 8120639541) (lf 8120639541)) (lf 52232909873183) (lf 3178789)) (node (node (lf 837756402512576650) (lf 1022407285701640218) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 1044919782924877850) (lf 4765294659) (lf 4765294659)) (lf 109412288176133264657432618) (lf 3375457)) (node (node (lf 126455515504802) (lf 1022425979681292348) (lf 126455515504802) (lf 126455515504802)) (node (lf 121509793800333) (lf 990910671452045344) (lf 121509793800333) (lf 121509793800333)) (lf 2056419) (lf 139648580960286)) (node (node (lf 131404458762415) (lf 666610812324053006) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 936849883871707192) (lf 48934106488855) (lf 48934106488855)) (lf 141304224522429) (lf 98967589650476)))) (node (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1153006176531857422) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 936853182406590526) (lf 16711885015) (lf 16711885015)) (lf 1148555360443678910)) (node (node (lf 12013723795) (lf 1022413881831981068) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 8117261029244364079126) (lf 105016045559979) (lf 105016045559979)) (lf 843875) (lf 3424567)) (node (node (lf 34636696870927) (lf 124807723647008) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630405) (lf 936838887815544864) (lf 1630405) (lf 1630405)) (lf 7315693613) (lf 3408241)) (node (node (lf 11745468587) (lf 124807723860036) (lf 11745468587) (lf 11745468587)) (node (lf 1071971074416656582) (lf 8560118003799113007142) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1040503) (lf 2031736))) (node (node (node (lf 10403045515) (lf 113263388508236) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 792711606051405838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020867820241050) (lf 140751447769168) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227913)) (node (node (lf 10604437650) (lf 1022431474152505358) (lf 10604437650) (lf 10604437650)) (node (lf 1423205656064065580) (lf 747680007824130070) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 108203214782563847118798918) (lf 3195205)) (node (node (lf 1297054836638023696) (lf 1022424878559035428) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14698520779) (lf 1044931877552914464) (lf 14698520779) (lf 14698520779)) (lf 7449927727) (lf 3187075)) (node (node (lf 103915728511147) (lf 1044959922616074328) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586579) (lf 846773493277622320) (lf 6107586579) (lf 6107586579)) (lf 141303956299961) (lf 126458467762266))) (node (node (node (lf 1171471) (lf 139652607492186) (lf 1171471) (lf 1171471)) (node (lf 846777897163456660) (lf 1153049057485979662) (lf 846777897163456660) (lf 846777897163456660)) (lf 8523604059) (lf 3326229)) (node (node (lf 50031738740763) (lf 1022407285433204758) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 972859989193064470) (lf 4228243487) (lf 4228243487)) (lf 16712016101) (lf 3424599)) (node (node (lf 125906229436579) (lf 1022420481317765168) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947084) (lf 104459913379872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958547) (lf 94568603549726)) (node (node (lf 1433647) (lf 140746883858444) (lf 1433647) (lf 1433647)) (node (lf 14832836757) (lf 990888681353740336) (lf 14832836757) (lf 14832836757)) (lf 2089211) (lf 136350046027806))) (node (node (node (lf 5435957263) (lf 8486529207877977800782) (lf 5435957263) (lf 5435957263)) (node (lf 1515700) (lf 7674692292762348781588) (lf 1515700) (lf 1515700)) (lf 69825364353055) (lf 3326245)) (node (node (lf 981886983751221386) (lf 1022424877887946778) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 1153018271965249562) (lf 14161633475) (lf 14161633475)) (lf 1941675) (lf 3514795)) (node (node (lf 2751782949) (lf 1022435875286089788) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 1044956066809085984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859763) (lf 136350985551916)) (node (node (lf 131404458745999) (lf 6493929531958414721038) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804250415255) (lf 1153042463234687032) (lf 135804250415255) (lf 135804250415255)) (lf 1139548160517701820) (lf 117659287601196)))) (node (node (node (node (lf 335889) (lf 119858847760436) (lf 335889) (lf 335889)) (node (lf 12550840499) (lf 846754799298019342) (lf 12550840499) (lf 12550840499)) (node (lf 51133398278171) (lf 140750239809598) (lf 51133398278171) (lf 51133398278171)) (lf 141304291885304)) (node (node (lf 7748434236364146507923) (lf 1022425976460066828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 792716001010778134) (lf 105015911276699) (lf 105015911276699)) (lf 1859747) (lf 3309881)) (node (node (lf 52228882882575) (lf 124809065988128) (lf 52228882882575) (lf 52228882882575)) (node (lf 1712325) (lf 91265773649952) (lf 1712325) (lf 1712325)) (lf 16980484325) (lf 3506545)) (node (node (lf 11745452195) (lf 1022438074980466758) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416623758) (lf 855775194974240806) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114800375) (lf 119860458373196))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740181) (lf 1153022669206519822) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 140751984640088) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 117658348609682) (lf 1022407285298987028) (lf 117658348609682) (lf 117658348609682)) (node (lf 139100905971885) (lf 1153018271696814102) (lf 139100905971885) (lf 139100905971885)) (lf 9076870068535266394278) (lf 3162439)) (node (node (lf 11476983971) (lf 124805576376356) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 972878680487821344) (lf 13893197963) (lf 13893197963)) (lf 17114718439) (lf 3416479)) (node (node (lf 103915460059277) (lf 127558583386206) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 7674728336952530599984) (lf 1728659) (lf 1728659)) (lf 141303956185273) (lf 138553766936676))) (node (node (node (lf 9961593097067841052682) (lf 136354877866086) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825524759) (lf 693635708623208468) (lf 3825524759) (lf 3825524759)) (lf 6376054815) (lf 3293463)) (node (node (lf 10404369013426501148690) (lf 1022425977131155478) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 140200551866543) (lf 1153049058022850582) (lf 140200551866543) (lf 140200551866543)) (lf 893003) (lf 3342681)) (node (node (lf 125356406513826) (lf 124806381682736) (lf 125356406513826) (lf 125356406513826)) (node (lf 121509793849541) (lf 140750642249760) (lf 121509793849541) (lf 121509793849541)) (lf 974899) (lf 112160789856286)) (node (node (lf 34637904994319) (lf 8117360102938608271372) (lf 34637904994319) (lf 34637904994319)) (node (lf 120960776290452) (lf 846777891324133432) (lf 120960776290452) (lf 120960776290452)) (lf 68727329366077) (lf 8486430102297896402974))) (node (node (node (lf 3288604689) (lf 9150621013826612281444) (lf 3288604689) (lf 3288604689)) (node (lf 16644513972) (lf 936830092662407188) (lf 16644513972) (lf 16644513972)) (lf 6376071249) (lf 3375405)) (node (node (lf 18144022454287) (lf 1022438072027676698) (lf 18144022454287) (lf 18144022454287)) (node (lf 178127595151426) (lf 846761398649716762) (lf 178127595151426) (lf 178127595151426)) (lf 1958059) (lf 3457381)) (node (node (lf 3288670245) (lf 1022424880303865918) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 140753058463776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121131109) (lf 125356405981236)) (node (node (lf 8781505959783715651726) (lf 7231799294908138962958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 972895731106496662) (lf 7969930291925018607676) (lf 972895731106496662) (lf 972895731106496662)) (lf 14093884496544902529118) (lf 136350985551916))))) (node (node (node (node (node (lf 548875) (lf 102266258800686) (lf 548875) (lf 548875)) (node (lf 3288719401) (lf 693632410088325134) (lf 3288719401) (lf 3288719401)) (node (lf 1777753) (lf 972880879913992252) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 1812111379) (lf 1022395190134030348) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 6493947550754970746902) (lf 34638576115739) (lf 34638576115739)) (lf 6241787937) (lf 3244337)) (node (node (lf 52229017165847) (lf 124805710135328) (lf 52229017165847) (lf 52229017165847)) (node (lf 1630279) (lf 1153035864151556122) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3539303)) (node (node (lf 7046897705) (lf 124807321206846) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 855774095462613028) (lf 52232104501263) (lf 52232104501263)) (lf 2023543) (lf 139650460008506))) (node (node (node (lf 1812062219) (lf 8412679166894570913844) (lf 1812062219) (lf 1812062219)) (node (lf 837768498751226002) (lf 78071634067470) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584825608357357961242) (lf 8117540284307098763344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 151736094490645) (lf 124804099473422) (lf 151736094490645) (lf 151736094490645)) (node (lf 9224218816401005428890) (lf 936831191234117654) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076771388835266596) (lf 3506491)) (node (node (lf 105014032031887) (lf 17181728800) (lf 105014032031887) (lf 105014032031887)) (node (lf 1908953) (lf 855780690384781344) (lf 1908953) (lf 1908953)) (lf 15906480301) (lf 3539315)) (node (node (lf 26941055131661) (lf 1022438075651555408) (lf 26941055131661) (lf 26941055131661)) (node (lf 663631) (lf 140748629196838) (lf 663631) (lf 663631)) (lf 16577781975) (lf 119860592590926))) (node (node (node (lf 1207006484530069517) (lf 126458199326806) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103916265447573) (lf 1153030365788028942) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853197) (lf 140753058463838) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 2214797333) (lf 1022425976996937748) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 7674692293861860409366) (lf 1564735) (lf 1564735)) (lf 8121032807) (lf 3391821)) (node (node (lf 55528894341157) (lf 1022425978204897318) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 936852081955274784) (lf 51132727140421) (lf 51132727140421)) (lf 16040714415) (lf 3359103)) (node (node (lf 103915460010125) (lf 7674485122781442850828) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 8117504237917893689392) (lf 14698569875) (lf 14698569875)) (lf 1121531562716496056) (lf 139654620758136))) (node (node (node (lf 113260302033034) (lf 8412679180088710447180) (lf 113260302033034) (lf 113260302033034)) (node (lf 11437512784544167936022) (lf 936830091722489876) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 69825364451415) (lf 3178785)) (node (node (lf 120409073901723) (lf 1044959918186889238) (lf 120409073901723) (lf 120409073901723)) (node (lf 139650796044446) (lf 882790193923620890) (lf 139650796044446) (lf 139650796044446)) (lf 811083) (lf 3490139)) (node (node (lf 10847144907794660253730) (lf 1044959920468590648) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 130306960662733) (lf 114355518177312) (lf 130306960662733) (lf 130306960662733)) (lf 2023651) (lf 126454441230366)) (node (node (lf 105015240155303) (lf 8560226075896518934540) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587207) (lf 1153025970560024632) (lf 48934106587207) (lf 48934106587207)) (lf 114852565098911132447113276) (lf 9150611968144450551838)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (node (lf 11879694508) (lf 8117261024846317568014) (lf 11879694508) (lf 11879694508)) (node (lf 1549304248486510616) (lf 140750105591868) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 9445881521099734106302)) (node (node (lf 12013707411) (lf 124803965255692) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 7231817313704694988822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585318752055590944) (lf 3424565)) (node (node (lf 17044242358287) (lf 124807186710560) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468229559387742274) (lf 140747823890458) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 892973) (lf 3457387)) (node (node (lf 3154468899) (lf 1022431477776384068) (lf 3154468899) (lf 3154468899)) (node (lf 100949364644899552838074382) (lf 792724800190939174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 991351) (lf 1785946))) (node (node (node (lf 10403029131) (lf 136351925076026) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 1153012773601722382) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 8560280156475442823248) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 5838725143) (lf 1022418280012775438) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 140747554947094) (lf 68723570860085) (lf 68723570860085)) (lf 1044961022799544484) (lf 3277117)) (node (node (lf 104464276209806) (lf 1022418281489170468) (lf 104464276209806) (lf 104464276209806)) (node (lf 6107553867) (lf 972874282441244704) (lf 6107553867) (lf 6107553867)) (lf 909359) (lf 3424633)) (node (node (lf 33538124849165) (lf 140754334384208) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 8560118009296671146032) (lf 1728595) (lf 1728595)) (lf 13872496543863466164280) (lf 126458199326806))) (node (node (node (lf 112161729912970) (lf 126458467762266) (lf 112161729912970) (lf 112161729912970)) (node (lf 846777897163571348) (lf 990869989656068110) (lf 846777897163571348) (lf 846777897163571348)) (lf 138553297944780) (lf 3227925)) (node (node (lf 5972959257) (lf 1044959918052671508) (lf 5972959257) (lf 5972959257)) (node (lf 34638576082975) (lf 855766398881218582) (lf 34638576082975) (lf 34638576082975)) (lf 8121032745) (lf 3440975)) (node (node (lf 10773348927599370633253) (lf 124805710594086) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 100344827939109294114947140) (lf 140750105313312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657385143260282928) (lf 3473791)) (node (node (lf 8707709976289488486540) (lf 936825693675978764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832787653) (lf 8117540266714912718896) (lf 14832787653) (lf 14832787653)) (lf 1007707) (lf 119857371365406))) (node (node (node (lf 1140973581) (lf 8412679181188222074958) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 1153018271562596372) (lf 8120639529) (lf 8120639529)) (lf 69825364451359) (lf 3195173)) (node (node (lf 981871590588432522) (lf 1022408385213284378) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 140747823382554) (lf 13356277955) (lf 13356277955)) (lf 1958125) (lf 3408225)) (node (node (lf 15436406946) (lf 936852083230507068) (lf 15436406946) (lf 15436406946)) (node (lf 130305886822541) (lf 118753564753952) (lf 130305886822541) (lf 130305886822541)) (lf 2056403) (lf 98967589650476)) (node (node (lf 105015105904783) (lf 5682272792713718054926) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641470535) (lf 8560226100085774745656) (lf 52232641470535) (lf 52232641470535)) (lf 1153060609606910172) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 139649654702126) (lf 1597603) (lf 1597603)) (node (lf 434227) (lf 747675606019473422) (lf 434227) (lf 434227)) (node (lf 2040025) (lf 8560226103384309628990) (lf 2040025) (lf 2040025)) (lf 141304359002361)) (node (node (lf 14161207443) (lf 1022420478901846028) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 693636812295585814) (lf 105016045559963) (lf 105016045559963)) (lf 1876195) (lf 3522871)) (node (node (lf 52228882915343) (lf 124807857881120) (lf 52228882915343) (lf 52228882915343)) (node (lf 1712327) (lf 1044925280483049504) (lf 1712327) (lf 1712327)) (lf 8389501005) (lf 3441009)) (node (node (lf 11611234467) (lf 1044959921273897028) (lf 11611234467) (lf 11611234467)) (node (lf 936862535504150670) (lf 1153022670817132582) (lf 936862535504150670) (lf 936862535504150670)) (lf 7986798679) (lf 2064508))) (node (node (node (lf 11476787339) (lf 126457528238156) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 1153018271159943182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020867820175514) (lf 1153049061915164752) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260681)) (node (node (lf 117658348609682) (lf 1022435872199081998) (lf 117658348609682) (lf 117658348609682)) (node (lf 103916399665325) (lf 1153012774138593302) (lf 103916399665325) (lf 103916399665325)) (lf 108203214782563847118798886) (lf 3227973)) (node (node (lf 2617548835) (lf 1022425978070679588) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 140749299908640) (lf 13758980235) (lf 13758980235)) (lf 8523735119) (lf 3219847)) (node (node (lf 97318390292621) (lf 140752723837016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761491) (lf 7969849220534656024624) (lf 1761491) (lf 1761491)) (lf 136905775456473) (lf 138553095848026))) (node (node (node (lf 43433863553039) (lf 126459138850916) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825623079) (lf 5682272796012252938260) (lf 3825623079) (lf 3825623079)) (lf 6376087583) (lf 3162391)) (node (node (lf 50031738707979) (lf 1022408384944848918) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 990874387702579222) (lf 8523341871) (lf 8523341871)) (lf 136355080093924) (lf 3211609)) (node (node (lf 125906229502117) (lf 1022424879364341808) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 1044939574134423584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 958515) (lf 98966650126366)) (node (node (lf 26941189349391) (lf 1153012773467504652) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564237461) (lf 1153042462697816112) (lf 14564237461) (lf 14564237461)) (lf 2056411) (lf 139648580960286))) (node (node (node (lf 2214731789) (lf 9371927891819419615318) (lf 2214731789) (lf 2214731789)) (node (lf 16644513972) (lf 8560136008302017871892) (lf 16644513972) (lf 16644513972)) (lf 6376104025) (lf 3162407)) (node (node (lf 8043618172539877081226) (lf 1022425977399590938) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 828747000140202010) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 3375461)) (node (node (lf 3288670247) (lf 103360737558588) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 140752253059104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691) (lf 139649520484396)) (node (node (lf 7010555477762724118670) (lf 6789077437138304417806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 140749837156408) (lf 118211661586583) (lf 118211661586583)) (lf 2089087) (lf 119858310889516)))) (node (node (node (node (lf 145138219417616) (lf 125356405981236) (lf 145138219417616) (lf 145138219417616)) (node (lf 12148170915) (lf 855761998686978062) (lf 12148170915) (lf 12148170915)) (node (lf 51133398212635) (lf 936857580453101638) (lf 51133398212635) (lf 51133398212635)) (lf 17249059068)) (node (node (lf 1220629) (lf 1022431474018287628) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 828744798566613014) (lf 105015911211163) (lf 105015911211163)) (lf 57731139018789) (lf 3359035)) (node (node (lf 52231030431767) (lf 124809334456352) (lf 52231030431767) (lf 52231030431767)) (node (lf 1777861) (lf 1044926379994693664) (lf 1777861) (lf 1777861)) (lf 15906676941) (lf 3359091)) (node (node (lf 12550791339) (lf 124807858077766) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 1153030367398641702) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130791) (lf 125358016593996))) (node (node (node (lf 1155085) (lf 136353267253326) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 7674692289463813898254) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241869901) (lf 1153049062452035672) (lf 6241869901) (lf 6241869901)) (lf 3244301)) (node (node (lf 1677910037) (lf 1022408384810631188) (lf 1677910037) (lf 1677910037)) (node (lf 103916332548268) (lf 7010591492808599076886) (lf 103916332548268) (lf 103916332548268)) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 12013854883) (lf 1044959919126413348) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 101161378447392) (lf 14698504387) (lf 14698504387)) (lf 16040911055) (lf 3441021)) (node (node (lf 103915728511141) (lf 17181728862) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 7969876242132420296752) (lf 14698602707) (lf 14698602707)) (lf 141303956054201) (lf 139653278580836))) (node (node (node (lf 96217938911371) (lf 138553901154406) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228177943) (lf 792714901499150356) (lf 4228177943) (lf 4228177943)) (lf 8523604047) (lf 3326231)) (node (node (lf 10404369013426501148682) (lf 1022431474689376278) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200551866527) (lf 792718200034033690) (lf 140200551866527) (lf 140200551866527)) (lf 892971) (lf 3359067)) (node (node (lf 1026919682631049378) (lf 1044959919931719728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 936857579513495584) (lf 112713566560397) (lf 112713566560397)) (lf 811091) (lf 113260301500446)) (node (node (lf 34637770711055) (lf 7674674273965792755724) (lf 34637770711055) (lf 34637770711055)) (node (lf 118761350267028) (lf 8560136028093227171896) (lf 118761350267028) (lf 118761350267028)) (lf 14020088513050675347548) (lf 9150512888952648220702))) (node (node (node (lf 5436088337) (lf 9298194966416557129828) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 8560226080294565445652) (lf 1531963) (lf 1531963)) (lf 6376071201) (lf 3457325)) (node (node (lf 34636831121435) (lf 124804905287706) (lf 34636831121435) (lf 34636831121435)) (node (lf 178127595208773) (lf 7674701303260138422298) (lf 178127595208773) (lf 178127595208773)) (lf 1859787) (lf 3359079)) (node (node (lf 3825541157) (lf 1022425979815510078) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 7674593222366639472676) (lf 1695823) (lf 1695823)) (lf 8121131061) (lf 126455917625396)) (node (node (lf 8781505959783715618958) (lf 8117243010447808053262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068054) (lf 8117504244514963456060) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14093884496544902529086) (lf 138550008840236))))) (node (node (node (node (node (lf 286739) (lf 112161863598126) (lf 286739) (lf 286739)) (node (lf 3288719377) (lf 6493947546356924235790) (lf 3288719377) (lf 3288719377)) (node (lf 8120901719) (lf 1153040264479834172) (lf 8120901719) (lf 8120901719)) (lf 141304358953151)) (node (node (lf 1812127763) (lf 1022398488668962828) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 6789095455934860443670) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5973352481) (lf 3260721)) (node (node (lf 34636831121423) (lf 124806381305888) (lf 34636831121423) (lf 34636831121423)) (node (lf 56630687948871) (lf 972862188216320026) (lf 56630687948871) (lf 56630687948871)) (lf 893029) (lf 3211625)) (node (node (lf 1400875) (lf 138001460740158) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 8560226089090658467876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079) (lf 1671244))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (node (lf 1482805) (lf 1044913185855111182) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 972891875030270032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260675)) (node (node (lf 12147925139) (lf 1022407284896333838) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 990874387567869974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1062977070778040516) (lf 3522875)) (node (node (lf 105014031999119) (lf 17181925408) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 882802288551657504) (lf 1663051) (lf 1663051)) (lf 909415) (lf 3252619)) (node (node (lf 33538393350181) (lf 124808529166416) (lf 33538393350181) (lf 33538393350181)) (node (lf 663629) (lf 1153049059096592422) (lf 663629) (lf 663629)) (lf 2039929) (lf 136353267253326))) (node (node (node (lf 112711552835723) (lf 136353804124246) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 8117504219226196017166) (lf 101716973625493) (lf 101716973625493)) (lf 16980353243) (lf 3244303)) (node (node (lf 3825410069) (lf 1022431474555158548) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 846759199626461206) (lf 4228341807) (lf 4228341807)) (lf 7047274537) (lf 3457357)) (node (node (lf 10773132750418941878306) (lf 1022431475763118118) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 44535388872717) (lf 972880879511109664) (lf 44535388872717) (lf 44535388872717)) (lf 7047094321) (lf 3383707)) (node (node (lf 6936768500368374268044) (lf 666609712812425228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832836819) (lf 936845485825196080) (lf 14832836819) (lf 14832836819)) (lf 1153058409375531192) (lf 139654889193596))) (node (node (node (lf 113261375774858) (lf 8486466156383682871372) (lf 113261375774858) (lf 113261375774858)) (node (lf 1515577) (lf 1044916484389994516) (lf 1515577) (lf 1515577)) (lf 52232909938719) (lf 3211553)) (node (node (lf 120409073868947) (lf 124804904779802) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196232862) (lf 990876586591125530) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 811051) (lf 3539291)) (node (node (lf 127005338427555) (lf 140752723574840) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301325) (lf 1044949469739221024) (lf 121510062301325) (lf 121510062301325)) (lf 2023635) (lf 136350046027806)) (node (node (lf 97318524477583) (lf 1153035863212032012) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 891813887597920312) (lf 52232775721031) (lf 52232775721031)) (lf 141304224653533) (lf 9150620975343705309214)))) (node (node (node (node (lf 1597579) (lf 126455514972206) (lf 1597579) (lf 1597579)) (node (lf 1450158) (lf 693632414249074702) (lf 1450158) (lf 1450158)) (node (lf 1777879) (lf 891817186132803646) (lf 1777879) (lf 1777879)) (lf 1153061709118619838)) (node (node (lf 14161191059) (lf 1022407284762116108) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 7305604289999667413014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1859683) (lf 3473717)) (node (node (lf 34636696870935) (lf 124807320944672) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393151171) (lf 1153049058291286042) (lf 118211393151171) (lf 118211393151171)) (lf 8389501029) (lf 3285391)) (node (node (lf 3959808043) (lf 1022435875822960708) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 8560081975002093977638) (lf 131405666967751) (lf 131405666967751)) (lf 8523800679) (lf 1867876))) (node (node (node (lf 11476770955) (lf 139650460008506) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 7010555459613533536270) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 1153042464845299792) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 10256777031044749778962) (lf 1022424877082640398) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 68723570860077) (lf 7010510428015306260502) (lf 68723570860077) (lf 68723570860077)) (lf 1062975421309026468) (lf 3350935)) (node (node (lf 104464276177038) (lf 1022420480512458788) (lf 104464276177038) (lf 104464276177038)) (node (lf 13893214411) (lf 990888681219162144) (lf 13893214411) (lf 13893214411)) (lf 8523735143) (lf 3449251)) (node (node (lf 90673421238059478307651620) (lf 1022438076188426328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 7674692308155511570480) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466033208) (lf 136353804124246))) (node (node (node (lf 112161729912970) (lf 136354072559706) (lf 112161729912970) (lf 112161729912970)) (node (lf 828761849185206420) (lf 1044913185855619086) (lf 828761849185206420) (lf 828761849185206420)) (lf 6376087639) (lf 3277077)) (node (node (lf 5973155865) (lf 1022401787874983958) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 936831192174034966) (lf 69823216705583) (lf 69823216705583)) (lf 13282196222757368004648) (lf 3457359)) (node (node (lf 99517413499043) (lf 1044959919260631078) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344237589254090412032012) (lf 936853181466918944) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 974965) (lf 3506559)) (node (node (lf 8707709974640019669132) (lf 76972122439692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832787605) (lf 972874282844225584) (lf 14832787605) (lf 14832787605)) (lf 1007675) (lf 125354929586206))) (node (node (node (lf 2214731791) (lf 9371909873022863589454) (lf 2214731791) (lf 2214731791)) (node (lf 8120639513) (lf 7674674278363839266836) (lf 8120639513) (lf 8120639513)) (lf 69825364418639) (lf 3260709)) (node (node (lf 981886983952621714) (lf 1022421579353014298) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624713411) (lf 6789194537325686030362) (lf 13624713411) (lf 13624713411)) (lf 1941731) (lf 3473761)) (node (node (lf 15436464295) (lf 1022431477239513148) (lf 15436464295) (lf 15436464295)) (node (lf 130306960629901) (lf 140751984590880) (lf 130306960629901) (lf 130306960629901)) (lf 2056371) (lf 1409068)) (node (node (lf 105015105872015) (lf 675618011578810382) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641372183) (lf 1153035866164822072) (lf 52232641372183) (lf 52232641372183)) (lf 1153060609606910140) (lf 112161729380396)))) (node (node (node (node (lf 106663500726410) (lf 8486430111093989425198) (lf 106663500726410) (lf 106663500726410)) (node (lf 3959857203) (lf 792711602964267022) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 972881979425620030) (lf 1794139) (lf 1794139)) (lf 141304291885304)) (node (node (lf 12013756563) (lf 1022421578413490188) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 8559982887014198624278) (lf 103916399648923) (lf 103916399648923)) (lf 1892579) (lf 3227961)) (node (node (lf 52231030431771) (lf 114355853721632) (lf 52231030431771) (lf 52231030431771)) (node (lf 1777863) (lf 792724797103849504) (lf 1777863) (lf 1777863)) (lf 8389500973) (lf 3457393)) (node (node (lf 12550774955) (lf 140752723673156) (lf 12550774955) (lf 12550774955)) (node (lf 8781587041621250719886) (lf 7674701309857208188966) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974951) (lf 2080894))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447603) (lf 7010591488410552565774) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224362949183415074970) (lf 990910671586295896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293449)) (node (node (lf 14362534034) (lf 1044959917650018318) (lf 14362534034) (lf 14362534034)) (node (lf 139100906021045) (lf 7674638250666331865110) (lf 139100906021045) (lf 139100906021045)) (lf 108203214782563297027211302) (lf 3293509)) (node (node (lf 11208532131) (lf 1022431475628900388) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 855785088431357984) (lf 13893198019) (lf 13893198019)) (lf 8523735087) (lf 3375485)) (node (node (lf 103915460059301) (lf 124809334472796) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 8117423173124600873008) (lf 1794259) (lf 1794259)) (lf 136905775456441) (lf 139652607492186))) (node (node (node (lf 43433863667727) (lf 136354743648356) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228325415) (lf 675621310113693716) (lf 4228325415) (lf 4228325415)) (lf 6376054863) (lf 3211543)) (node (node (lf 10404224882845061103626) (lf 792716004433461270) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523341855) (lf 1044917583902130198) (lf 8523341855) (lf 8523341855)) (lf 909421) (lf 3277145)) (node (node (lf 98967590576290) (lf 1022431476434206768) (lf 98967590576290) (lf 98967590576290)) (node (lf 121510062301387) (lf 936856480001851424) (lf 121510062301387) (lf 121510062301387)) (lf 974947) (lf 102265185058846)) (node (node (lf 34637904994343) (lf 7231916387398939181068) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832672917) (lf 140749300285488) (lf 14832672917) (lf 14832672917)) (lf 2056379) (lf 7600977379558972555294))) (node (node (node (lf 3288473613) (lf 8486529212276024311894) (lf 3288473613) (lf 3288473613)) (node (lf 16644513972) (lf 7674701299961603538964) (lf 16644513972) (lf 16644513972)) (lf 6376104017) (lf 3211559)) (node (node (lf 1302559) (lf 1022431474957811738) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 1153022670011826202) (lf 55530505150531) (lf 55530505150531)) (lf 2056431) (lf 3391845)) (node (node (lf 3825541159) (lf 124807186989116) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 127550328913952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1126035161941164210) (lf 1425454)) (node (node (lf 8781505959783715651750) (lf 6936651389728249266190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 1153049060304551992) (lf 135804116066455) (lf 135804116066455)) (lf 69826975096895) (lf 125355869110316)))) (node (node (node (node (lf 1138699) (lf 136351522422836) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 882783596853854222) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 1153035867104346182) (lf 52232909905947) (lf 52232909905947)) (lf 17249059064)) (node (node (lf 1243022086067363858) (lf 1022435872064864268) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9224227824150620029098) (lf 846759197344530454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 64328208785445) (lf 3391803)) (node (node (lf 52231030431759) (lf 15234482208) (lf 52231030431759) (lf 52231030431759)) (node (lf 1908933) (lf 140748628738080) (lf 1908933) (lf 1908933)) (lf 15906676909) (lf 3391859)) (node (node (lf 12550758563) (lf 1044959921408114758) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 936839988267057190) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 126457528238156))) (node (node (node (lf 1206988890464952330) (lf 138552290541646) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 103915996995733) (lf 846754801579950094) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389369947) (lf 1044956066809102428) (lf 8389369947) (lf 8389369947)) (lf 3260685)) (node (node (lf 2214797335) (lf 1022418280415428628) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 7674674279463350894614) (lf 138551150198964) (lf 138551150198964)) (lf 1908841) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 1022420480646676518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 1044936275599491104) (lf 14698504331) (lf 14698504331)) (lf 16040911023) (lf 3473789)) (node (node (lf 97318390243469) (lf 17181925470) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8117450194722365145136) (lf 14430134467) (lf 14430134467)) (lf 1153058410315186392) (lf 136354877866086))) (node (node (node (lf 113810124955787) (lf 138555109113976) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437260579666500304918) (lf 828743699054985236) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 6375989279) (lf 3162395)) (node (node (lf 120407194820755) (lf 1022435872735952918) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551768223) (lf 828746997589868570) (lf 140200551768223) (lf 140200551768223)) (lf 909411) (lf 3391835)) (node (node (lf 125356406571173) (lf 1022420481854636088) (lf 125356406571173) (lf 125356406571173)) (node (lf 121509793849485) (lf 1044943972181000224) (lf 121509793849485) (lf 121509793849485)) (lf 811059) (lf 117658348077086)) (node (node (lf 91277957943850287122169894) (lf 1153022669072302092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120960373522580) (lf 7674701319752812838968) (lf 120960373522580) (lf 120960373522580)) (lf 14020088513050675347516) (lf 9298086841542593069086))) (node (node (node (lf 5436219409) (lf 9298276031209849946212) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399019) (lf 1153035863748902932) (lf 34638710399019) (lf 34638710399019)) (lf 6376005665) (lf 3359023)) (node (node (lf 52229017165851) (lf 137999044821018) (lf 52229017165851) (lf 52229017165851)) (node (lf 13758931139) (lf 855768597904474138) (lf 13758931139) (lf 13758931139)) (lf 1859755) (lf 3408231)) (node (node (lf 7046766629) (lf 1022431477373730878) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 7674674287159932289060) (lf 52232238784583) (lf 52232238784583)) (lf 8389566565) (lf 136351522422836)) (node (node (lf 8781505959233624260750) (lf 675618015739559950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 936852082894962748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014) (lf 139649520484396))))))
set_option maxRecDepth 524288 in
private def p21225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ce2ea8432854f175c15344398baa10e2218c5d5086110de2ea84368de7175437945f18ba217c209fc49b027d12f624b84bc8953125425444ad892a12b225dc497097512e624b84b8853f175c14f42a18bae0a82151c5d705450a962eb82a498cb172463244ab892a12aa257c495095d17ce2e885f28bdf17442f745ed8ba217b2627c5d5189d314e15780d31916314a311c623001134fe03180351a7b00dc28147fd9026080c3fe43bf877e0f0400b4d3b806e019269cc513028a06ba69bc59f0822170a69ac3b507b9170613985c0879b0f342bb4ae5865e0e62551c3b70aed287e50f8aa3021a2b92683cae7154e04345114533892614cc2cb8d348e73341c39c4d3582c612d234ec5c90d3934ce2bf850f0bbf17242ef4d318b36338a347c231035e1a3c33ec7190cf917862e485e098c3063c6304cb3875e1194212469d8bbe32cc34e46cf8e321b3a697c4650bf534b62e7818f058e0a1a390c72f075a1c82695c173129d3496692801c83c7078c0f482a69a5310441fc46fb8e321bea3e5c2d70f9518ce39386330039346600e8d19028d349e37c872f0e7905ae0f2816a8cab1ccc32a471f8e761c7c2b1464b8e6a192a692c63b0c6121d604180ae90df113c228845310dd21ae435887508ae21c2435c45908ba21aa349c72f0d25348e2c18d218e5e1c8639085628d171cec34546438e66190a68fc7030d4518ee39a863a9a3b0c842df4d1b88fe26fa436c46508d221b268cc66d0c6103c620883fc81df03c400580ee9a2f0a2c68984289a2b088c1108cd699c7174c2a18ce29a271a9c35886e69a23174c2d0853b0c1933fe2e782cb19e131262ea84470bd91c2e67f860c8da71cbc36946f3876e3122275c52b074613ac38583868da31bcc3684cb98d621a9a381c7190e051d162e782cb19711a763a2869d0bfb172c2fe855b050d343e64387369a1b0ebc22784229a17173c0698455084d342666885029a0f1cec37646c98e8e1b2225bc493096d163e2c7852f0bf5341618384b29a070cbc1b84c4f86660edc2228436989b175c62682a5189e08841118cdc8cbf1ccc32f46698cd218d631a801c989b175c280819f0342313234bc7270d2d1c2e385873b0d951a6e374869a9a03175c16d86108c5f14a43174cff8ad20a7a67ec5290bf51c3638684ea99f702b456c4cf98b46182a66cc5d70aea08841118cd9087118ae3158738999317341958515199133de0ce850299eb175c0ce82db0a86184c2b482a699a701841cc46f186060dc2317c5cd0de218bc66946dd8bae067416d8543053e15a4309462f8dba17ec317854f0e6e1772679c7470db9334e2e68427084a13846694c7b8bae03a419f8c7b19e518062e5860099e7175c0d080e90549320664086c899e3164c2ff46f18b921d143a4862f0c561cdc36f8cf08c5b18b43784cad803a32b41384cf1884e109426d85530bb902ee04880ba99df14a42c985fa99db0ee41dd80168803175c16e861287f710042b383fa99d714dc2e5859305aa17f219bc33b066e005a674c5cb0b1e14bc2fe4ce7892e14f418885a5097933961978cca99c70b6c3064ce1892e126c0b547098c5e1c2427546e58c5a1b92639c4690b9633842ee87370c5e1b743a28c7299c311a419685350b96153c2a985fb18fe108a66fc73b0dbd337619f8cd899b700ec0738cd9867a005a66bc3350662005a63fcc7f0dbd33562bb803b05e6026400b4cd38ab217ea668c4990936005a667c59108de17ea363c7190d8d333639c873b0e2532ee62887108cff143465d854b0cfe1d1c3884ccb8a4a327a664c7490c561b7c3a2862f0e6e11042ee85530845331e2948cc58b9617f2661c4950a3612a2660c061033a0b640fd4cbf892a147c64f4cbd99661d12380c72f0e0132ee0c4820303bd315662a84ea896f0c1c25b4cb984320a1a0eac4dd09d215340ea838a996f063c10c828e8bf7172c2fd4cb58dba32ce3a387368d031c643404cb182d214fc0b64caf811e02a2656c6990c6b1c3c31a4cab826e056a654c1c10091329e32587350ccd03761de843281b7037400080da994b01d4099408f811e02342bb4ca384360a7a650cca1164206145994ca18302060c59f4c9f8bae065c2814005800a0be264ec08b0151326e5bd854716d132660e08210992f125c2e985a10aed32561288272992701240258525039132462dd82788cdb1cd43364c8f8006051c289814a991b04dc0b646bb8e661aea645c5c90d3a1a94317862d0e6e1b9421284270aa6136c2f24c898ba2146c2f74c6b8baa31aa071c5450739037e06f80e3002d321e3a3869c990b172c10c8593051e318c2fe4c8398de1222640c7470dd531fe315874898fb0e84194835298f715d421c4c4b989610e263cc30f002d31de1d0848c894b12442c185130949129e24a84a698eb1754199843698e7172c29a832d0bf615642114c7181a60a3a637cc510dd531b62ea83bd18d70ce42184c598baa3162634c15518cf125418184ae98cb160428b82b10bbd318e3a4869f8e761a7a630c217050d12960a284a498bf0e842444c5d8b961b7436f862f0c561cdc3a485dd09ae17ea62dc0d3031e10942b0828e98b30ce462bc3bd0871315639d870a98a71734069828a98a31d1c3a24c4f886e15d41524c4d886e312e1e183c5002d31262238430988f115c1948307070d) (ReplayFast.packedGroup 6 0x14cc0b187050d2a09922dac5b50aed395e03780fb0265395605b8e53812a024c2bb4e518056012402585fd00c6393e19785451c690dee27684f906e90dce1bd84f106e539361b7835f0a05392e10e82729c9308840cf82a48ca70bac050865305f11ade33886b69c8f12c40b24e458a3e12a2721c0751c83020c71fc6290cbb192c050439b8d8619721cac395073538f629d86129c77121c61d464185f21abc3204d4f8666353a572c54115c938e62a182df0c2138de27684f906ed38d62928dd48ca71abc3294e338a8e31121b4c5230be50d661ac83690a0538c61e485769c5f025c016829701e538b604b85769c5704e40ad40438c7a010a714c09f1c4f000401f4e25810a0282711c02d00953886010805b0082387e31d86449c3b147c28181b9095137d604f8df5015d17f601580648abf173c2ab86f90d461d342fe45578aae157c70dccc51c33318c1434e09867210e263cc3bf1c120fe40588c789c2f0ef41fe4e158dbe16b25fdcc0517f611fc5a34e1389ae3312708c407089e2f3a707c07100de2caa706c24504f5382e03e8073142d38261df83fc9c0f026c00b4e058dbe1d2a701c135028d38060df81589bff2334117893c9bfb1e0c155876e9bf707a410542e98c0231bc24642a1854a0ba41504df98a2e178a6fbc197054537d632586569be700b40764df18a6e180a6f7c10d143937b616d819d19c615a41534deb8af217826f4c19d054d1b5e31a86d69bcf161c2ff4cd585b6335236bc6d70819379629182b90bdd378e10a82629bc3148c2f7455b8dce1b9465c874f0ab5377e29e85a5062212e26eec1450b06128a2adc2d10c0217fc271855b051d1c6615687189bb716246904dd9859a063c3738cb90e4d375e0c981cc9bab064c2814dd381a60a326e8c1450461373e2a182db0c250e361968539071937361958d0a9b9731fc21346978d0a1a5c1384dc98bba32f42ff4d098c1e18442b48d089b8f16942bb44e589ca108a6dec5810a2e36f26e2c59b0c1d370e01580169b83145c2ee4dbf82aa12a26dec2b10bc936ee10d82a09b7312fc25d4db785920864069828f09d2342a355c6ab0c9a027a6dac6370e6d19a633481329b6718cc3234db18af235226d7c5010399015e19680570a720e2a6d6c219051136ae25f84a89a1313ec14f4cd58a86067438540e981d2039c14e8d08993f18243038cd5193d36a61da83da9b4f086c1264da5852a03ba6d1c5a30c251b4e36986129b43192c3144d9f82aa367628f84ae9b370adc2f94d99832e0a7a6cbc21b0aed0ba60ce82e89b2b1d2431585dc9b27143c2bf85dc9b2300d40354d8f832e328a6c6c19f1b1706846764d89805e01226c3c14f0391312637984f1189136162d0853b0c15317662e842309b613842ee8cbd0bf5360e628842309c217ea6c0c6e5084935fe1db83d89afb32f42ef4d7b8a7e12e26bcc13902ad33c62218d49074233c43a04d778a76168418b8325097135d61da83d89ae702cc005806a9ae3023c11d80a89adf337c2114d6d85f235ae357801c9ad3146c2f6472d8e5a16ac6b3c6bf0e513596133824a9ac7146c2534d618066018a6afc62b0e5535762bd84c30b591b8636f86e08da713ec151468983f607f40cd816c87e30fc436986e08c631a243184d5b833a0a7a6acc03300d5355e0aa824a8e8f1d1c62246f18a3a1bc26aac03300c9354e27885ec9aa3166c305470f887a0cac3874d4f888a35361db8430996710f46594d4b8a8618426a4c4431a8f14542ee4d458a3a0c0c253472387421c8a6a1c5210bdd35062a08cf89a2f101c61d4d0d8a42112c2f64d0581f61232678c62d091132de1d7844119670cac2114c85865a108a638c091016531861fd83f9078202ca62dc3bd0861314e0c7828e9897166c623c5410c152a8e36686d307e10e5627c83948e8f2fd42d48c3a8dff315437f473b8b9e345a275c32909d5075629c81d48e6b0b3462d47338316314a33fc2030cfd1cbe2ea8c4a8e5b1654682470b8ba61c2a393c5cf18e11c961658c848e4714c4623471d8baa2a8a0f1c5d703c51c662e78c608e2f172c659470f8b9a3432386c2c7196d1bf62e58cf08943124425044b3892612ca2ffc5cb0bfd12d624984b48d8b1cec36246f78e761bda31bc7470c6d1afe3a386fc8c4f1c3c313466f8e1e19ba31fc70f0c7d1a1e38786868d6b1c3c35f46b18e4e1ad2326c7270c991a5635886948df31c6438646e98e321c5a36fc72f0e591a36397868c8d731cbc37c46af8d5e1ae236dc6af0db51b0e35786c28d131ba434446798dd219e2338c6e90ce1189639a86248d671cd435946a98e6a1aa2330c7350cc1188e39986228ceb1ccc33a45638e4a158a31cc7230ac518de38e8562803b18e400e46318c6e0072314c6310039002631480088c4f189c00446258c4a0022353c6a70d621d44301428b88da0b4406982890ac2172c14584e90ab6138c30187490e761b7c21442878b9e0a1a147c5cf051d0a262e78288851b173c14645dd8b9217722f2c5c90bc9178e2e485e28c07172c30144278b9a109a214c5cd0851108e2e68422884b173421244a38922128a680c5431a0133e62e98cf8998315146604ccf8a6a333a62bc5d518ad03762ea80dc9947175c651460f8ba6183a306c5d30c1918462e986108c17174c30546138ba6184a21ac5d50869)) (q (ReplayFast.packedGroup 6 0x5f448c80cf04e21a641d486348087170429185ef0566169c2f98043037e241c02289230b763b4448482270f72060413883230d32246403f8634808b011448985c10a4617bc15985f30aca125424d84bf0b1e17140ad85731df9163e76885bd048e0be2022c043037e241c18f831b1246151c48c40438b82148c2f782b3092e068c7688043048e16ec2de8c8d05f2244c18d8919074e011217cc57105ea0f72021c52309fe17040e68201111a17bc15986150be6159427e85710ae6125424b81a3049a0f4c48d85c5097e0c6418f8323122a244c48c837505d60d1c03c847b0b1e23440448cd105f2007c35880428b1f02ac1f583ff10ce21a443285271cc6163a3dcc5730f72093448480cf07a6246a3dcc2470b7a22e4064891a8f3b08ac063809e8d5b3bec695893c8d5308bc7014687819a031446442b38a46170427f81a30bb209e43ce8edd1e223c2c78681c90f72032c78287bf12ba24040c0807b1e26239478a82b30d5a1aa434386670412395c09981d3116e03dc78bc02b00c53c56113822b1d6e2332789c49704b632344a74f0d8ae6170413c8f0b037e092c76e87b90f7e3c344bc4f0b9e223b7413c85230b8213fc78581cc9e23148c2e085f31df2148c2e08279092a3b743ce84ff0ae6126c0d181cf02b6089c126808b19a2007c78285d905661ab431f87bf114601d401f46ab8d560aca787c00b1d06012a785c7b90b823b743ce8279034617643df8495093625e44808f0b02b63c3649e82290ef13c2e4bc8573092a126c113824b0566380435688a30c7e3c2603a8f07804600fa782c7bf12f11ee63df89648f3b125429185c10be61ee418e827909fe15cc24d8f030f3a07240ad8efd87a609323cec321064a125424d89231dfa38043ce4efd921a24242b9824b120608a477e4f038a46170474147b984f2125c24a84d51212246c49185a90f71230616f861291773c0c460822911753c0e115822d125d25ce4b7848712e53c060158eff86ce012a77ec495092e3b7c3bf4efb82fe05e44944d19826a346276bced70f253be62258e22808b248c44688b91232241448d8079008a05e40648d249c5301d403e889c8c7b18cc314863d0f3f192c714479d892a125c491888d1232244c1a387a10f3e130c3ce4ef78ae20f7277ac1e9041d3bce49189190a8e241a778c2471da13bbe4d4848713653bb601580669dd71efc4914ee99362246c48f847b123126c64d889a308fa269a4d8c48708fe26c2773c8c9090e231a4e0c7bf13813b960ec88b69db3106447047bf9db21efa731c5071cc53b8e2d38edc86e30dc4770c00b00953b7e3be84c30ef5383624e891292cf23944a7825b12c91a5605f80ae8b831a5419086950b820c8c18d85a70ae20f641ee85eb1c1a259a76ec495092e135276dc5650ae20ff2769c57107b5259e4e089b50b52259a34ac5c10d2a169c24b849509aa3b644e046958bd63b4c34a4ed9892a125c76bc4c50992215276ac497093605b2769c8571a3b269423c89a690af11fc24289b68d2b247448c8477123d170634a85eb10ae34742e04ed1892a126c0ad4ecf893a1e3a766c44f075e10922e0c8570d2a17ac15d85650b8126ae4d5847f1379347668e832513713b2e31d803e937326d44d584871249215e34a85eb092a125c26a885b10ae13044e046958d2a1e4a3dfc495092e1ee63dc84c10f7d1a5629185ed0c2a1a5200ec01d0d5e0bf24d7c495092e1df4260877a8d2b1e5c24a84970f221e3c26085070d2a26e42dc89ae8d2b14bc76589230b72246c24084750d293b2e2978479090a1a524d7c529123a26bc23e84870d2b1a542c74ec982da07da318c631041134762b283231a393b1e18a839c9d8b26744d883eb11c53b0e092839c9d83022c75fc02d19a13af6294858719893aee09e82249d73147c2534eb7811202a275ac3bb016d0fde19c839887eb0fd41fb85769d67022405b4eb18442067c14f4eaf82d212f2250c57b09413ab62d985769d53039466c8ea89d5706841524ea981ca06841534cd98aea33620d0c501033e06843974ea7875e10a2752c0ad15a93a8e2c98cc49cc339843944ea1892e169474d4e9f87ba0dac1ed4e9d856e17ba74dc3b50aed3a666be85fa9d2f0ebc21f8cb58bba32d46424e958a8210026afc5dd1abe16aa682c3a5065a14ac284843f0bba1cfc39b87410d9e33cc316838b1a0a109a396c52b092613143964e938d7e1cda748c73f0dd2152266cc439067e3362747c5a30a82316414d86129d1b0ef41fc4e8b862216941fc4d2f8b2234ba744c51f03993a1e19483869d0b13242d54e83889617ca740c4470be539fe65c87511989399e73384a28d0701dc104803f0c761a0a73ece670b5539ee2d58d67096539e666284e3050d39de36f87148cf71c2433d4e059c0a331231bc2150c6d39d61838ccf08de1d3436783869ce710fc64286e50e82178a738c5290a160e9c2a44e6f83160a1a736c4bf1a89362e2ba8e491b160a92634c52518d135963a6874b0df61b7c25185ad02823592731ce630e9939ae12483e08def1bdc3894e159c2a1d2a734c4c90946399c2d644a189921282733c6f70e5539966288cc489a7147426984a69cc71ba42a54e6198a217ea72fc581055a177a72eccbb0bf5396e19c8d4c9cb303441474dbf86060f7a382c51f1b7d1a5665d854884cb) (q (ReplayFast.packedGroup 6 0x167425c4f918ad217127c7c5390df13e362a186129f170c4c1c944b58a4e13142c484b48957147c2554f89898a16242d64f87867210d2786c3a31e193e1604c80ea9f070ef42bb4f818a621c227bfc52b0ded3df601680f29ef702640794db98a0e13242a446f787461522340c4a10dee15220efc6810dd2077c2a581611b7104fe10e813e9ef32ddc513811b155504fe0ca813e9eef058425d4a2f821228ba07ac01301e93dd60848b369ee72cc456e811115353dc628c86f89437286c54f811b169528fe17783409473288c553811b16e127de51c8ac7021227da51cc105020228fa4fac9f5167a2a7408d8a1893eb28e4560810913e93dbe56f8b3d02222a727b6c21504653dae0cb821b056a0a926c7c2b51b1d359e0b18d669ed3068466c82a4910313244404f67854e13ec28086130ace10e21b6c35d06da140a6f4c2db1bd13d962cf83fc9cd3141c7344f63805e012a7b0c2b3005a073a7afc2f509413d76296854a9eb713442ce84ba9eb30b647a04f5789f210e235fc6bf0e213d5604c80ec9ea702cc2014f51844219ec1534d678b12149c26284b51ace16b27a7c51f037a12be254831f095d3d360d08cd9054d3d2e0ab84ae99a715146694f49833a0b641534d6f9a5e0ebc2328d6f0e913d1e016804e9b0f06546c34f458df61ba425181a70a953d0e25f82670b593d060ce8ca29d5703947554f3f811202d279ec4e319893cee287857f09453ce619984349e6f15d410f8cdd08710f161e28f35867e005a799c3c3067a10c2724c52506f138561998cca827f053c09f4d398cf6392239dc4c91c2a3af2300c1891a7117fe23680d30c0217fc27184e10ab21cea33dc00d002203b20d8c203031219ec0d84f31801a06541594d7d9afa331272fce5f1a1e1c62797c4c10a6539be10b82ab1cdd3cb6135858d0b5903a62eb80e89b2b14246ca465d81921972739c4511ce51cb62ca872c9c3b125470e44eb8a1613aa39ac5cf0e6939fe2c98e7e9c4301b47104e998b0e3a62721c0bf1c8539d604480b28b2f14d473a42658b2e0992682c45f1a09155e26f85568cff14b433f4f2784323c9a78dc5291d451ac60638f1a8d57031c35540c381861ac2354c1730d51391e0bc8e469e570ac43b74d5d8b123572782c2b71e09380e0b98e028943141c2504e0f80e6383a705c07f1c1521d605e88748e1b173c3864f298056012271ec5a11c793a0e2908e829cff0b2c73f87449e4f062c1658286947304040828a389b2b36547514f13843e3c4a02bc46b00ad3c9615d85ee8d6f064c0fb44dd89ae137470d42fd893a012c024834303460bf435b8f1c9e4700ac2fe854500c53c8600880b69e3f129c0ac4f1d82f2127409a81489c4f13c41cc40a18142068c7134f1b845a029278cc3671c4538861a58e209e2b13b427d81c8807300ec01c85029e27087400b4f11826e05a2073c72f01ce005a6cbc5d71b2d18362a182df0c193c3e10e821f066d3c36194834c999b33342a641fd8ba6150c30585650a0507d60fe84fb03e93c2e28d85f29e0b328c27985f29e071d443004dad8e921a7c6d64efd805a012277dc5091cbd3a662bc8e988e4b063c3924e2d88321eaa04cc0991c590106010804098cf1474633404180da0102763c359009534962d88e528c83008c03c8d251d8d07461a386411d8d071e0e384f303a13be61cd830c8cbb103432e86d49dcf055c75c815a9dc3027c65381329d8f01e41a380409d87168c4344e63804201b402d4e579ca602d271bc091016d34ae015804a9367022409380b4935f106408a876092e70edc219495f8a821842112c139044908e611c85768f3f18ec3cf492d85d635b247cc23902b523de0628e24919302641db80f29177091464e402f805e00c4281430b85d612c418548b3824a358244fc75d0ec211a43b548698a82184a433c395065e0e4c71b85451e2d219615d8368903b150476186108d630fac05746ab810a08b404f46998bd6186a343c173026a052a2e0c3b508220f72022c02500b1010e29185c10d32002c7818045014e010a159c04b039d010e29185c10d32002c7818045056617bc2b980430b7a0932022c04b0089010e34c80810086148c2e0857103461a1c04886ab008a089c358831b07b91aae34c8f031dc11a1e78186990ae215cc04d8e230d32020402185230b82068c2ec8045044e3bdc18d86871dce1aac4b946b18d0e1ac4773809f0c9e18fc784889d090e227a34cc5230b8217cc22586988f9726cc23e89ba8d33010c34c831d0f730c6c4d846af8066334234cc0430a4617042f782b309fe13d427e85710d321abc2de83dd19a202a412381cf005626c476383aa8d6323e424388f68d5f159420a85c4808b13fc02246998b720c8c4d8458f8b1e20bc16487d48b1f0b2c3e541ff917624b44af822f117d053603788b2808b3b440e740438a4617042f782b30be615cc486804312060114491814d12260f5c45c8251045e26ba0a6c0431206068c2e085230bde13fc15981c9039e0114491817f0c2a17cc2b984970936127410781d30b1e089c0a68ef902da19ac33982a5120a190c33a86af026a391c48a8315123207fc025834305f907fe0e984f509fe007c01588a503fe01cc02c80f705c9163e486858f045e22e478780a88b1f125440e4045920624342d385bb0b722424191891b0452) (ReplayFast.packedGroup 6 0x3947b540e9853a03a47b0814f19b517762c48509098a357a25ac509096a3a4c2ee500f874a015a40cc52b0a5a206265dccbb198921fe26284c110fd40362a08392a017167c2e2500985ea0f62803c5811a094016528810115b1400e2cd8615188d400622c859119f91ce61d2850909121ce42ee4fff8b0e17ea7fec43f1b253fee1548e8281e30ed40784ff78aa617727f8c59b0c2534660b98d189f8f008402c4fa783823bf27cbc0b90166167c7294f8185720da237fc6ff0a653dc6313866301ad3d466de82b1028a3fdc39e4f458dca3f1a79dc3af08c63212693cf3b1a4e364a119c2330f2d3d0e30f883a9cd7319c1818e6a9e7b0bd4798c09d07bd3cb619586f885170b441454f258b9a3e02745c19f1ea137562e88dd49bbb144c6ee48f9827223e264fc5d7193d35962bd8d649d0b0cac21e83529cff03441444d1f8ac6347c7094e778b423e9a09dc13b02e137d6156877881c701840714dc78a0e36e62648d5d1cee34b26bec6ed0911355e68785629a5b14ac1d2854899bb149c2a4483985ea12fc6b147519006080c3f54563843234b2297c0831be914660c7828689cf14ac1d28db8860316946be428f88a620e2136c6f309e217ca119c23305963af2119c233051e1d241368e830aa6337c2fa85a71f8a111c180878c84db169c14785f504663f1421d87510b1a0b2c3a5874f0c5a1d2434f8cdf0dbe1d342e78e83088e1dbc3c3878d0316146438785631b6e139c229832b0f161e241d6855d04da1be4202852f1d161e423a8c233051e148c2d385f50c3e17ba180c4e70f0d0a3e3ca8e850ede1e543a882ad0e9218ac3a586df0e9a1bec11982cb0b1a08642e78779051e1e3c6c9843b1cfd0a3e2bc8c6906021e1c147878c86030edc3828f4302aa367c28f8c690602355c7988253043e3c4c1eb8cdd03323d8421b441d883a371a659c55d19653a861db8e089d0f0e942a64dc9874e142c2a64c778a52152226cc5351ee1122e22e8c76883f0e84743426d8b1a16ac2d785a90916122403e826c86a315247cb8350851f14542208dc91a8e136420f873718a2321c1474e85855e1d4273fc6df092215ec39084a09c3715f4796426f829e3cc2136c26f04da19a26e3c5cf0316143437c44a18942357417a840507b135762bd8e8490c30e941d3886090430e9c410471f8ba21c7a5f0c57b1e89210e37d84a28c070c741ef45638a6a180c2b188430e99158e30184690ac5210e2ae8ff0894715ec28884a29077148c792423385521d4411987948bff101c244428b8516318c2ff481b89c210a23e6c31307b91d462c685790e89139e2298cb28467139c119857d0ea1139e1548d528863111c4b94263888e396a119c2a9059608642c685570dbe1a4c3468e1b0bea169c13e84e7075a10c4113826b1e5a08cc11882750b5e098c1308179013a020c05e8135080e10141ed843b17c20af417281a301ee3574057443188621d463bc82bb0edd10c6154818b1e4e39fc65c852f0a6a1d4467f84310f9a114c40d47cd99fe0aa410c858d1c36174422c846108a6203442688390f9a210c750831100c23c3c07144318b1a111c0c582a90596086427383ad08620ce47938cb90ea233fc73f85350346174413e82bd08b220ea6aec65b0cf219c40b28d5d029120ee3f88837031639fc218852f09fa0cfc19e8dc71075317e22e8c5e9afb0c442014d5383163cf2301c53508d2180a21acd5308691d1610c82cb09ba177c3a28d7c9e7b14a473f428f9e7a0a3a6e3cf131b8d1c9629b87249d13065c7444de384d6378a7eacfd519f13fe62b3860a9afb13746be47458e6e138c64387449ccb13140b1867e8e3f15146ea44df84320a3a26cc71f09b2137c73285dc8d0313243404f778a7616847bb4f4589923d127fbc68d04613fd628485dc9b6b12446da8d929b8f0ef46e34fed877a3fb462c44e58e7a1cdc6908cf309c93fce7c48257096936562948d949fbb063c7ee41f7991a07da73ec4c91cfa128274ec2b7194613cc74e4ff18b9e062c7b84fef8666112462d4f7186523dc27f6c5a5062231c42014e1382c612d238fc5c90e3e34843a4873d1c253fae2d18fce9fd313142594fe78b0e33f238bc71718ff31fc6974fe58a5234ba7f1c03901e5386e1678537031e386a7f0c03901d53f7e64386f49fbb14e419487089f1f0cb47c74fdb89f60732709ce130bb93f66776812c9e6b3ccc79a84309faf141c37c4fd589f2315a06ec0e501b93f4e2d185769fa308f42bb4fcf8c42183a7cecf9d18ad3f362f984f118b53f2e2a18da29d5f0c442d2853d1d5d3f262b486129f8f1d046a34fc58c3e17c25f0cbe50bd62f827e1c0e51e91139e2e584e69f8314dc6624fbf8a5214246be4e659cca1cda2b1cc7f1909155e350855689cf139c2b18d211972155e3a58e7889cf139c2ab4fbd825e04ac01980669f773bb40944f8189260cb47c04fb98ba6150c67b4f8580723e127dbc5a30c1d3d9e16e80e51ecd3ed614c85029f67168c2004fb1865e0dd27d7c2df10d13eb601c8f7a9f570ae46cc4fa985b6356a31bc58d0c6d3e9e29d84b89bab148c0218dd49f4b168c4604fa38dd21bba7d0c5a307f123062a188c09f3f1b1c1a64ddb8926376a7cecf371f3713f42bb4f37843a3cda7cccf130aed3e5e25f82f5094d06760ce82d905453e5610d8f489f27)))) (q (q (ReplayFast.packedGroup 6 0x89c050c22d1da224ca02cc18506462652022c04112c2031c050813300b225ec07b849709360294342820b082605ac4a1804503a635844578109132518ce0d1820c8827010404e893312c2031c4aa84130c663bf444c4633835218f2209c57109fe13bc0e58f1907bd082e020809d092a126c82989550416057465581a3128608240e981d91ac222ba105c041013a414c4b08573049a0a5427a84ff092e32344a1825b11b21abc0fc82e0814b01044b080c70c9a0292050c04112c2016c4998ed1044e01044b086670c96031c052405b8cce192c35840598216264a020c09d0ae20f7c0508955122601ec062805b0082104c325863b09fe13bc78c889900b200fc3cf8001044e413c49981cb045e25a416185eb132d028602d84130c96125424d80a1113200b47008fa7126625a411786328143104c31d820b014222bc0109055007d0286050805b0826192c01986339226031404f808119a1082e03a89128143089c13d80a10b7a265a0b9c1e91165028604e8ef680b7244c47984130c9623da020c0411a32255202cc4950936068c0d481591265010648980a1115e016444c8021082619b476a89430c8a263431d80c5209624cc02081730c66191c02d8107041625ea02dc3a100b5082e07b905901f6236463888f280b3028445784130cda3b544a18645092a126c700893302e632440e08fa7041623cc0e980251226031407d86330c8e0162648c49b092a380404e857319291aa6042904c8143104c3368ed51286191432586a91266244c06280a100563344040905112d2262e117809e81433b544a184130cda191448980c50c9618ec44c80a104211aa6209863b092a126c76881591c02089c0d188990f3e3c1c05e88f30d5e2362322c98d092a126c03f807300f22554457889920a2380479489691266068c35444139daa104c46c80bd0106195c3228993020a244a322c0af20b6264a209c98b12f636cc4aa86451132104c457812703d24192322cdb312aa02742b984950936380464c8c94882719148338279128601b47e380f70172104c4c780c9192136ce830894302ea36cc3145067931625ec4a181d320c625540ec88af024e4196059800b00c5418e0e9820e9a3326344cb8495092e151c68c89949317250c4c5895502ea36cc314906180f6244a6d9c0c51225262e162856509ea262c30987969317262c4cb4c919b6618a24c5c2c51286125c648899504e640ec0bc898f019218a482e898d04220c546c7898b20bf12c4165882aa0bb01f44894db382f236cc4ca505b87d20fbc4c783171315416682c88af03d222cc47980f91225416608d8992a0af05e43144db3892a125c4cb8d198b761352401c8c31daa250c2b9849704ce011482981631266093c116877c808b200c0bb825b04ae23644bd8e7501ee049c0918913115e23cc0658d191b66011268cc06f00ea22bc44c812703d23c5a401c91304ce414c12b897b118624cc1168573049e031c40181e9115e01bc68c905583460842829c573205209347685051805632a2827cef11da2230c113904d818a027a825d031034600fa402c2cb100922ae037807b1155412624d84990066022c00b5047852a0afa332c06f0c87016432186650265411646a88e50962236a821c4110b8941060b1902ca07f245448284b1124540f64998687128540ee2de8278a073262c24e8934a06f16f413a5035893a24e2706ce0d124540ce163882e9fbf37747ef8e6ea063125424d8158a05f241c0d3890c9c330cb470c502d925212744a14e0d9c1a240a3ffc81504061ffa815c44f10a540a624a849b037a0562813ce9f1a551abe04886ae9dcb3b944a74fff818a04ca639c50918e53cd640682030fe92e265ba8c2f08fe31024f3cbcb171206a44f34e2789da389a748c4110b7d351e1228272984714542bc84c51d22351a60fc0ef01d60edc0068f3494a3292c1c28c1e8bbb15e42ee43819866308c1c08a50873b0ce41ce45978652165a7adc5351ffd3d4e18b83210725334e669831501c513462b48f5289533d6c28f84d11e2212a2812ccd10e39408e23d8b4ea02f17ac3104f6781ca3d9c2b48575202d40861be845707420eac6134c5798ae13e46d1501384fa0b827f6c3bd0672404c7f6469d855e062c16785370d39407e13a8be49f3b03ec521439d8a820e7225bc595096d3e662ea84fd067e3e627cdc5d51f3610e275dc5d5077a168c7ce4301892e1694188853d060215dc25e8e531d753f5e19d805f07393866235842686ab12447eb434f86aa136c1a7469d8d3a407c2aa8e18a03f33142a7869c9e370b2c78d4e798a12177a6d5c5931cf134be2aa828c833f08840cf82a69037314467983af08ca206c6974be7860e2f9a25bc531096d152e2f48dab0a9531761d784650b223172074c2b501d13e0e2ea8f82a03b04ac019812e897712f418c84baa03711fc6084d0f9a1e146280cc6211b0939660c78e58a02f3d5c3094dd381a6374c2b084249dc33614770501589223f7438886f69cf7162c18385311cf5068614e81a081d303a47b546f78a561bda7eec5cf1fb903a60748d8e90e3117c43850138a7a0c441808121073939ee2618e7a8def132437b4d8399e6360a808c18f1f1d1f9e26087e69dc313546224e9389961a0a66ec4c119b9357e04280c51dc11d162c987448e6b33cc643873499b7) (q (ReplayFast.packedGroup 6 0x27c00188c1125224d4498905f0f2d027e040800109fa15c424b88cf11a6235446d90451dfe04d41758e47105610dc06a867680070004061849d005600a4033820b00ca334405085650ae215cc24a8497011202c47cd88c1062a1e5c00188cb117a027c4624003805601942b2806711821e5c2b985711f36000424e80f719a202040508495092e000c117905112ee24fc4b5809f90da12c443c40038032006c24a809f0c92193c32f866f0d0e052c476894d000621b406c40c3841600ac0028cd101020284191849b092a380400c88e5129e24f404488cd02d6027c327866f20aa380a014c00500563344040820b01420c8c24d84951c02006400d80010aca13d4247837d0722030c06b899f11ca253c480893d11060bac04481e701fe04d4466861313121e5c2fb85f902d6027c324864f0d76197c311866f061200a40138c8f0d0e0fb423286f9093e036c142863882d7233424d84951c0224f41178c9912f1035e24d820b092a3804191802b19a20204002837d0722030c0b580ff01ad05ae05080010aca13d427f8573092e23b447588cf11ea0c2c09a81e709621b0430982a711de20ac33c8797059e391a06bc49b04161254700832300563344040800506fa0e4406185730aca15c47cd80a100020bd427a84ff092e05ac0f38613054e035c3cb83d7205a127481c905f12610f5e24a84530fc1079e09381e900c505ae0008495092e234c8228eff093a3b6443c40d780c2126c10584951c020c8c0158cd1010200141be8391018615cc2b285711f36028400c84f509fe184c09582a70f2e022406b88c5128a24d40b5866f0c9e027c1178c9912d505ae00086331e39035e0158cd10102082c050849b092a380400c800105d6035c45e816b0c921aec22c830882d7028424d84951c0224a40158cd10102027c1178c99127d035e00082eb092e12c4185882b0d7a0354165893081ab000424a8497026a127431280d510f1030e2b985650ae23e6c10580a1000213fc24a8497129a24ec47e88e3133a26ec09a80c305d61274258830b0fc621e435e81270c4a0a9c06a8830818703dc07e806303d22612002c00501f2041447e4005805633440408eff03ce0014033837d072202ac04080d701861a5206bc6590d6a035c23c899c81af02ac00082eb0612030e190816a800b082c0158cd101023bfc0f380a103a607a4061865b000a19e41eb88ec8187020410580a1062a035c12e897d01860c844c040d78102251406183211291001610581e903a600ac6548cd101020284000865b0cae19e433086b307ae250449f828101b6035c21e800487af126c24a8e01003609744988135064605944c48315096225f20f3c20b0142252c47d80f903ce019c0f4825d1305079e055801900020df41c881e7133602bc17586590d6a0c22105c07b07ae22ac03e895712b611e478089588003000429783d10416215c1058001063614bc1e88d1c8a5f082c3dc800087cf021471f43d780f601d4449436b99c21ab20a6c07d0299090e27a84fd07263bb2105c20b0002229418f831b04860f5448d891907ae120448e4243923222e41b5888d00f23bcc1f382431206248c0bf86290c9614bc71288e68a5f028448286af11a209740b9890e86d722e41b583e781920c7448d436b8932126c0158017010222e448c89230486240c1b5807f120e028448281350a5e074c326809f0c9219d472383e68c9b22e4481822f19322432323c90f0142241412e88d08a5f14bc776464584ba243a297c4f509fa3e2a1b5c9230486240c0bf8499093600ac00b80811c7e22e2121c31b04860dac8298ef286d70dac48e82431212248c18d89190aca13f424a84ef09360f5448d85c50b523bcc700888d06ee0d243d0436b84860c6c77983d720a5090e491831b1232125424d8ed11de20564113824311720c7448d80c91da614bc1b58d2a8a5f068c27f84ef111a073403c879f20ae0284482420b800214bc105463b8a0e1a0231ac1750356076434145e585961e5a297c313122a0e1448f420b8002082c1f3c3131229082e000820b07cd104e05e8e4087cf0c6c48c4271855e1792105c4fd060a13d4029839f072e1e220f3c9b713360fbc470416b9d8a05ac1f383e911b505ae4cc83ef11bd00fe70f803e82670fac3c540a58db61032044c08919a1016621f8794808b0d9c02840418f6a110c3cd4001800226444c984791225000600088c307a6264c4c7847d12250006000804112c202740c0817d12aa414c4994001808a26340208961018e027402c864f20ba18a43368001126608b4355809f11e6020400381471d7e22640d4880312a90006022898d20ba01044b080c70c5218ec02c864f092a126c24c8ed1044e027c0408001010a005c479802d113200fc0d1815880b301144c6866f00b201fc039864512aa22bc4a180a183ce338202cc04112c2031c31a40459226011447980850082258402c8227013a15cc12780c7013e192c33390530149016602288f3010a01044b080c70142027c325866712260164052c95500f604cc07f899280b3010404e9053008a23cc0428961018e028404f86510d36193c337805904e23b8c76a8995099240f2050c04101422582022c91300822584063809d008a01ec03a806f12aa226445790531f4e1abc0ff899311b2416c082852e808b01044b08059008a) (ReplayFast.packedGroup 6 0x8740ac479d877a19e239dc33d1f311ca62bb83d905ea000238ccdad1e351c062cd88c0896713046ee43e58b161c0436f8ddb09660f942d5470784d616342d746f78a5a1c22140c2812001180e30183da8497092c10e8168837306e40178ec68db7161c22985fa83c711740f144a18b1a1282368c6151a811aae29583a50d551b0e16a88048d83080c40346bd88da109235dc4950aed1ad635684531b011ac616e8d088d5f0b3c6f846ad88a61d3c37e46ab89123e8c2a4469b84063d7234ac5cd1e591a1e054801102ad18362cd860c8d0b147c0cb82b51ed605546348f608a631654183853108c60cb41d78aa3070d0d1e2eb85d501dd0c263428309178a0d1c5df430986960c22342c9db13b20d144eb468180760d0231bc6370e5119e62e98fd28adb15c42b3856d1cad19de1a190208ceb113c74b45138a262f820d8c52d0361191628b864489a315d4268466f8a0e1bda336c57b1cf519ae2e690108cc716047a846598afe1962311c3a30c4517e621e85f884e3145c138466189f212ea25ac579096919462bd8650810b02143ce465f85ba3d9a32dc529103106c628681b08cb317246da44e58b9a139226cc5cb09b1195e2bd8e7c8cab17347c746378afa18da329c57b1cd119462c3873a82a3142c78640478a3e0c0c633814102a208d47988303077633b466b804706f1156e069855b1a1519361da841107b5192604180bd0ca5191e2408b648c8b062c1578d2f0bbd12f6368871a869310641a4879a80b7031c02d8ca488073cac3bc42fb85d60bea1c8c39100c9038e1da859f1a5102c62a285a5062212f40718fd702ce0cdc1df80b1080518ce2d980988c4f141c2c584071b7118962c584071ab9098636f86930b1a09ac70d8261097e3dda311c3290a560e1a300c4430f8d17fe2cf8e908bf30e9c387844f19e61bac2ff45f78a1a062410181ae8b5315bc68a8cf68a5f0854135830c8027003c00980f289fb353c07944cf9f2e09e2258c12318e1127e27684fb039d126650b81dd162d123e1018600886f16047fa43f9858e397a1f6c22d16210f5e2f6852305790e6e2839014861b160c6e8401980322f741178a708617058c25b430986922eea00cc22900310bf622183a7185d0be61678718850b33f4140ccbd1fe907ee2bf8d4883eb07ec65881f48487059465e8db084173fb462c41e7828a349a0f1cc5f18de3d6a0dac55919f905ae2298fe682cb11747ad414d8922348a0a5c3af1ce505261d785091ce5036e28485e281b3342c2748dd281af04540868aa881ab289408889ee818715d41ef40af8ace0f7a050c57507b9027e5718def154102260bf8e42810f2c4c5b3849d16ad018e2d18e1680ab0084036803f1f8d00a61e58576803706d46c44019845a29d2004c00300122342002c0050001002600c80030002125424d80290006006404488e7010e00242b8800b09fa3bfc21b831500163bfc48e89150aca15c448f840307de38b2004c00311ce006424a849b00c622940388025120e380419189031daa0c540008003122a0bac491801b120a40fc09a80090c4a1b0c33b830b00aa0592044c0191d7e000400180190112246478c808b000b0bd40024089800601cc03f88a5120e05cc323408180860842014c91900e601fc452890700560284700890512060bf449180290c89018e24d84991b85006600c80811db60c54001849706463b54468891b207e24541f587ac8033018c00c408180320c84031c0790006246200fc2f9000100664468003800201d4037820b000638a444283230142228c448831511360bac25880191112007c445808701f2018c186839b0d29018e18a889b07de228200fc001062a226c1759049110e228408283ef1df221d200cc075000601bc44286af000601d4105806f110a02844488e290646228c18a889b096215942b884ff0ae6125c4458019003e2254152882b0502225c4d9832107f1007e0018075041601bc44280a1112238a419188a3062a226c2588001092a125c814888f093a215200cc0750006222c105806f110a02844488e290646228c18a889b0962159427a84ff0ae6125c00c9029003e079c44b82a71056184c2f2401f800601d4105806f110a0284448888f026a000471483231146221c0428315113612c4175800b003e020444b80fd0012189c361866306160c3406c84631141006644580a111220c8c45184ff0ae6225415280630016006444b8081824e02ca00cc4970031018e05088910646228c24b81e7112e0066140882b09620c5444d4003841601f40008495093638040018937003212744d48325136100a60f483190485006603e849b041612547008003126e0534050894700563344040905112de0064014897f00c619bc327825d11ba02244c588c680c704d400d814903460122014c20b00fa126c24a8e01000624dc0a680a1128e04d40158cd10102006400d81e903ce37ec031824311ba068c07b8149134e0c5c33589a30caa0fa405740039daa01bc0018321062a22c4000820b064622dc24d84951c02229c24e801b115212c4014809f099e1c1c336821103463c7204fc5a704f100a645a88b70aca125424b85c5115a16a443d400380063c6400082f51d8200162b883de800700ac668820b01420c8c24d84951c0215942b98497000a00a4032806703a607a40f180c3062a))) (q (ReplayFast.packedGroup 6 0x35c43788ed0d13151c34448d388fe121461f48c7862e0e52449c001038e224c4a9895d0fc224aa419c7d70dee2d9a403c03307311f9e19284ac80f332844708b2b00f2272a3f2c807118d1f8e1d283a710651bde3f387e5098a1f8a12ec25d17be2b2412d8b9684bb097455f82571561097612c825d1721027e37b809e8fcf13243f344c7898e234c0808109159d131e46d8a20830b13540c284c7167d23be05f80cb157d026e04d8cd091db22c450848b5805622d42fe46898d1203e407f8ace8d6f00ac2fe806705be1ada475cb2f0a8e2dca473ca0b02022a32472ca95119f04244f646899606041454844a380f6233a08cce3d0a861a2204fc09f0946281408c8a8291c32384532407f80fe233a46eca8501fe2ae246cc0f90206041457f48d1958203fc54348c3818a2342403c80711b2042455c46678ba6181c148857680ff01fc46146438042040465286430cce080c765407980f22372471c13902ba126c2bb48e194ba151c53348df9642151c59f4089957e29bc5f68b7f0112277200ec001134a0d2c24e801c830b05f40c28b1491232cd451a81011575222e59a80f91575201e46c89f28f7311fc2438bce83a31ee4403417f83a229841758a6282f305fc0bc8b7c83a329944e38a6113d600840e840bd818e031405e8a9c90f7224444544cb94d62f245d588df156d131e26684cb098e21ea46fc18508251bde25186f7020e040c4f6464196822d6c5768b69018e190203ec61d0c42166c434407591be01d403e89d891bf272c03c8b2a80e7237c03988e08faf0e9c1d287d680e701e403989c291c327340368a2091bf01d403e806f138904365768a29021a2ab234bc0d70d2d23762098a9a91b72a9408d8b6491b304040828a3291ab292c0808ad091a7291c23c8a4891a3032c05f8a5890df035c43748cf9c1e382c51848cb90c6132443048c7942e2a6c08d8b308fdf14a463b859319751b0636087ee90d7080c408420983020824060886a918b2c145b480f915a11a5e4f48a5b02022952104c6970411230e0388a20917b002c05b48b98ba602dc3038e52900330b423c8c308fb313242608800835306a43ec48b793a201dc45b403f807e398a45bcb15155605ec20948b59182019a459cadb0202294a458c10902022b5a1e4c3c91fa122be69280b4915b048c05d48ab8b8a104405b48a98d862052453c4592055226e453889a87cf03141f348a78ba6174430e487188aa21c2452c45108ba214a44dc9ad1a36249a44cc1231ce9225e1208576809b06fc0264175912e22640c181751725226644b8b8b02f22eb244bc177030a06045c7489182f2061458c488b963a05dc59f4863874e0e9443143ff8b4a0ffa421c4531b961b6a402c4c91fbd1eae6fe87788def2a2c57181011411128e251811301fa043c4f744a3813e03ec07c89f881af035406b80f901fe27fa1c1c7830eb2034c3c640d58706035c06a4383940a2a0c08d8ae886ff0e041c1837f14890d3e1d38786847b10f46e641598f161c3c3c64155894608740ac86f702aa1d2434f874d094608f4393821d1e1610ec225851b0dd21b1c3b785290a1a3c9c3c383a71ce2153425f81ab069e3c7a37bc1551e361c9a251c1550e4e3c6c3a686e910ca112c3c381550bca08f425188650876148c2b785690ae615d411c8e810ad239c41d384bf0b8a1014208881908b2144622987aa894720ec2fa861e82ab08f40aa84a30f2e1854644879e8947055441d86150f2d05563c9821d02aa146c291815885a31e1c21e878c82ab08f42f9843b02821c9c2f28e810896128c28881550bf20b443c3878f0dc6132442145118bf20b443c6876f0dce32e440244a38f0e1c9c11981410bca087444581550f1e144424885cf0eb217e43c684c91f4a0cac25187770dea063c37b488b84661d642fc878d0ede142c7d2818b0eee14b41018e6507b21e442288eaf0f111f1611987c4869f0bd41a745398a2e06242e4832d0a72222c37c86e30e7e32142a98dc0911715742a88cb49073058c25a45e5843617943c145f98f261e2c3c685f90f0d179641c85690bca0b1c460877691130e9429848398e4e1cce16487588e4f086c3c146bd847632721f8c3af07e23cea245c48b02c9156e22a843d0656156a353c50b0dd21b1c1a688390a91158666b8cca85a31e3413e80f701a603bc399879708da0b4435e84270ab2158427484e10d4e1c9a399c0d31c321e242e985411d86222422a82c501a6109c47e8b09064e0cac3c38e3508961e54399876e9113034c70c87891d8603dc8094887875e119c212451f8326125428f8502910b110c3c345a98ae616a2441cc8718a208641658daa90eb14fc6ea469d8a2e1a7232ec08b1be50f662e683a7065615343898cdf19663152051c57507b1001e00380a281070fac041865c84973c4412540d781f6035a437ca0715ba0404542413d827a05b2436c0ab1a0e03e40808a0c90d7031c0658a5690af02a43014435888e10d242ad01d01e520c63a686fc9033320c37e41398272057226fc18b09bd205e296852b0a4e205a403ce3b1865201610c818b0e4d200e16a87768fc306b43ecc49d0fed03c62cf80f08f8f2bcc5828547161d1ee623f847d18511ed6437886a8f5b117422984610fb11e8654a8101141d122e3a7862d09151d162c082ad0e8910be21780ec8f3f) (q (ReplayFast.packedGroup 6 0xf541e984150642021c0058065005e1a1c2568c9d12e606dc2e980b50c0e32bc76b8ed512cd02d620988d2810f006475b8c9d02560b7c1a4400d801a019200cc01900eb2094225805b863a218a00ec7950f261e243c588810f21006620a827b0032031c20a8321005e1884108801d00b602ec6aa87e30bf21d6422384c680b701d416e8123024a02d43f187ab175e27845628a3d0c862d1200cc41504f60c940638415064200bc3108019003a02ec017841504220c840638e3d064a188400c801d1aaa04641a2401d886217e200cc01910fe1f8c00e401981ee084471e8317080a3ef4095901d0dba230446485850c060f44060815f0032021c76b805a80330ea446580190af5031e1168005082a0c8401785d30c4209ec15e85e9018e02e412e86090c0e0a4c14882950cce140c718843107720d0212ec0b9064209746aa87e30cc1097667a819f0fc60972063c415064200bc10880750c4217a415e827b000a174c32f82dd1c7a0c9418b88bd05320a5c07086811f72140c0338fbd0c0a21fc71887e706da031a45ec2dd19ea04b409588bd00cd09760b4825c91c310fc3c6479b8f36093246ec39f0f3f1e443c687890a621e2a3cdc79f04a50c2679a83090f35132e10680750996236e3b782030eed0d160b783449187080c3b748b99f36113245bc5d301323eb416e80ec86bb3ae41ae8e1c813715cc2b8809a913b3c4c12648818af21cb243ec105149d21e62a186090a823ef2436c0d710da2a4a344c8db0d1221be46e810501f22bc2431c32106e5218622586208af7232c431857b10c100be20a802f0c42112c43785e71d0217e2437c02f10b317ac412c4150c410fb627684fb09ea3f440e5422d8bd611341e38858810f238404388cb0752237c1168b14810f021c5ae83ed16ca2a941f7882490b3188415f85b110b215cc27a8f9b052a3fc242cc5d30aee199c14b8f571fe100a642c802890d7174c24b85a1192e216611f8cae906721644194857862602ba41ac79304d61de2419c7950f061de472f8776837b3b5c0de402f805e1504419832f1ea520ce01784150c42208e13185f890430cbc7244801874e1d6a35bc1d703b62852336c0590f190d061b983410fc600dc330c4c70eb112be0658cac86e30e9c41a402f882a00ba114c4ef09fe073a00ec2290ef100263f189a90012227449b88ef00390d260548eb70016019c09443458fc6097204fc129013e21bc37b88d285d73a0c310422b8fc620040de402f805e0da431041f78eca1d8c3af875d0cda1d9a0decaeb16ee27445b3834916e506ce2788dae830b13b47ed412f85ba04ba05ec0430c4102d646180bc811f04a43ac403580ea0bac595402f8ba618840218865006a07040e2802f07aa02a475b8d9d193a00440478d770c0a181c0b6812b0d6e06ca017c035038a06ec310852300863e042e980b50c12181c0178503116a012c1ae8c6707be061445c81bd1aee06ce190832506da027e06a86f7013d02d61908e3d068a02d4192812b198617f420988d3013f2d9c5b9847716ed00d631088650086174c04f8607195e027c30483710c42148c02181b310f206f40fb81931baa072c69d80351aee32320fbc6210086148c1b8809f10f206f47c082e083cb01a41908325198607da0dec6090ba604a416f8067033234f20d9c09f0c0e18241b889730c420c8429180430ba606f40d98821041e140c16f81e503d21984257832503ef0db40dbc0d50dee08aa04fc3710c420c844328e3d064a06dc1ea80a91d6e3ae41b9800b0256019404f841311a620ca0dbc6211c7a0c941b889730642215c43c812b10d606dc0fb8069013e1f4c41184c50fa121ae09585230396064c6c8886a90f33ad430148578c4238f4192837112e60c847a788210256083c2a18dd51a76104c411c8d30455208618e820f017202bc46043718c4221944108c9d06e12086291886500863e042e986090c0e00e404c88c910ad0dc63108e3706e107de71e854303ed0dc67c0837101de0e161db860286e34074464860286db3b5c46940b586420c7405788b50c2604b427c837101690d162e9802d1c46353c07780f3011602440028fbd0a8623041b680ae84572dcc5138b77135e2baa0c2c02d1191031e0c288e11042237c47580c70456151c5ac8b5f068a24b2115cb2916662cc450b822b070a208a435c09f0eb1208e76f88228af7141c2bd8e671ab91a063408a3f10f11fee43587fa806b150c0fc400d801a00d4764487987720f7a42cc5090a0e216242dc80904061fc2416c2030ff2347c3f64265905a216c40882c704c921de5dd8bc5178228c45e389d9070a3882439c87d09921314284857910ee21e433a887290ff0c9418e8f211dcd208676b8b66845f3ffc65388f6845308a41178a73045a2e021f6c82114c908ae52e83ed164108a6117822b045229a243ec87f110221f2410cb39045a2c4a1a5c5811cf108be5bf8a6f045e2f62060c3251ac5022628d8f4a80eb01d404440bd817a295c0608a5e85d72d745ab8b63139a2ce455282eb069606040608d6c882704a404f86f687530e94410407580f601d2044c3a900e901e603c8ca111c222dc2a389cd154a01dc209405b811229f44f2805b170d22de59988b714cd0ea603b83a9139903d600780f491a7234c40048db91b603e407f8ad691b72a5c0828b0a90df) (ReplayFast.packedGroup 6 0x7b4026c02d1e8e0134722825c83db00740048d85080a25cc0864175821204145014005803a01cc0ba8005064200242e9824f0bfa3c8c78b8c4712be07b42b28e4d1c460c94027424f80120c941494005864200240398175003a174c19280051ca20a4a122c24506c602ba122c85710cd08b6015837683773614122417f86ce0eaa0bac01d0eb1012602480091aa213d462580730b3622d400e85d3045a00b46a78f54809300246a884ed0bda13d427c8c4b00e6166c45a801d0ba60eac6a68049005a3d5205bc3a312bd00ae1bf8a510701007600e817f04f1007601580b7001205d4686801d065e0c5c40e401d801236140bf8405003902de0048073013605d41928e390ba604a40958eed058a311c2a08569049a350c794835d106500ae0398175005602dc004809b1a1a0b0415f81c5049d02de6a78e2e813738e416e80b7025d00ae0ba80091c7201cc2e981291dda00ac04d8541065e06ec794417f801238e40398c4b1dda04a46a884f51b8a0b742cd81750ba600b46a78f7a82eb01cc69580731c4604a205bc95f1dd901ce1e580b9001210541b583cb1b0a0c9471c80b7002205c418b8e3706420c741bd861104f2049c107807302fe04640ba83e70f8d07de76b803503ed0f2e1e5841500120dac1928d451b0a1d6476b8b7b15b6041477043cb801238e420a8d8506d60c946a2827902de3b5c56d8bf704b62e9a1e4cd4f0f3d00d601a8f7887532ab45bc811b14510e8e77a88c6873306f46a5806883d3083c1088d4b03d20e5e75c825c870b1f643fb422f845e1f1a1bbc7df0fba17743ed436b801210541b584150012027e6c28405013d0db619088c686d731242fc434987ae0afa1a2c1251ab10d0607f80fb149d0bf61d1878885d72a640828b0c853321bc7b9425d85320bac37b88cb04b90bae45987d718690a665bd88cb16d10a4e02088b31122151c12e422589f613b40e583ed044909de110801684bb23545b4425996822ab412d8b1e848b35140fb422d80f21d620ddc5250376140a115c5250399079656d8abb0a8e2b4203fc4a300fd06fe0df84aa837b07a4034404980921da417e875a809f01043e380f9118a013c2a38ada836f19b4079417f93a621ec320817e82bf1f8c76b8c34827b1f1c020822f023329b4540854714fd04363ae87d70ec21d7c2988764801b0c9400680f3985e031e5ea85471885030e50f88e701f603e44fd408d8382014203cc10d00f2284c0808a98810f150c6ea407981f603e450140599e6a10f4360404f91162bca024c66d10d9010664d8b34805f2c2407c8ad4801b0164020400986420124017800907a6396c0068541011619ec076833700660c5c1cb402f80920c941e983d5082a18846b18d7706da0024024841507a618841928d7707aa358c017804f06e6396c0de4049864200340248009104a098c07780790bd61b746b088c680f301e430380c280f315042e980051cb6026433d80ed066e201a024c321001a02e419280870c0e0b140178009009e209430a8211001a174c0638079078e0f442f58d63011a09ec471804880f300bc004804f104a016c00488250c2a208a024c04900f1031e0178009009e2094108800d19ea40ec06383d10bd6112c6b18da702be012440084ca818f00140048cf5001a15042e988c71a7e13c47a940878012209430a8263010e030e2a080c70c2502d67f8862080f31d5c3b387530eaa20143b140498d1201e2006c3210012003471b804907a60f2c0458c9d18d602d480e88251e0a03ca05ac541024a0b741cc833b01e50126006800900920cbc57280b5024a112c03e40498092209422380c18c2a17e2024c009001a02d40248615067217e205ac54107260e6409288570c250126004800d000a15042e9862100fa16c409282dd01320fdc1cc84f11fc50036024802f1e520032027cf290a820e64572833b009d027e3ca8791110a17743c940498642002420a86211d420124043c44b0bf1012620a86210012012402dc32f0a420dda024c009082a3a842fc400d9dfa0124005800c806b22c443e8a0080532c040828a8e8013002420a8321005e014418b82eb005e0144024833500163bf4794800d202e1bc41928e77064a00bc05c8211013d003605b8128801310540048861001900661ea8862801b016c004c009006a021a004c08707960064435824900123cfc05383d307aa1054190802f0ba610141928621042212b415b8c1f12e607942a180b50052181c0068118816b3bcc34481f6810f35dc81d8087063a105400c802f0f360304310408790b20c7400c80c3010e40ec126408780120c7400c83df076e0c9420a83210c42030415b80ef036d01d6646813d049d002603a8087001200d620a83d30c4217cc27886f30bf1002600c8087064a0924122823f014e0f4c1e58321005e174c10880350c0e0b7c05b857706d600247794035805e10541088019010e0c941ea8249095a091418b8e7707a60c847598ed711a62d5401a88df04b22aaa043c087082a00640178621016a0f4481d80c10f3502d6785808c810f0c9420a86210bd6001400c82b70bd20c842e980b50c12181c6bb8087070a3eb40dbced7045502d620a86210bd602d4063c5670c0502d62f580050ba6184c72a8878811b40ec3cd408781820f246614019882a09dc00c8eb7079602a40468c97064a))))) (q (q (q (ReplayFast.packedGroup 6 0x39466c8eaa890714fc7c944778406202a0cdc18f059e157a0b3c19b02cd11262b383dc871b15e42d541dd896e07741c64261842a09821f2ce130d7e048212acf8904aa0f9220cc51d083110d635f85488853111c6bf44138826331220cc3031e95104e1628ea886930d242f843a98aca0ea21cac31906460e5203ec07d12bd0fb630f843487bf166410c8d2087af0ae46fb405b8896016a1eac30309a50f4665c874301b50f2e2248f388097353c711804b006200aa153c575054d0dbe0ed81dd171909b6223826c82232b840888a9e821f043c1b78b5286bb0ddc571811d15050d461a8847506b90f260108634810b368404242a79b1a0a9a1d4c5730ae21ca21bdc5732062094207acda701ea22720e8c3a903a20dea1d4c1d116dd0e8e2b285c487332db407e8c16821f0dbc087435d86ba2f4a1cbc367113639321c0c38101fa3e721c0caff020e283a1b7c36f11b22a540858a8a86ff16dc2bb437b96f211ec5b443778222045c55043738b66395a1b7c0fd01f22b32175c2eb1096115c420403f804200fa1b6ca43159a04045a9436b86320e521b1c4c91ac90d7e0288d8906b1043e574810f15510d765e7848316610d465e98bcd08fa2cba1a0c0cd0cd10cd619983390755059e0b381f8863b161c73085ac84bb14a463f842884a70974129428f81ca3132127c5290e2d08d61278234848b0914147430988061e52173c7830ede0abc3ca425385ce094c23e847f18490b9e5b58b7108f62d8a12ec2e704b90bae22e8459106d0a4e0ca801684a730ac2438c36849f094c127425d8526191c5b64245848a0972173c47508f211dc5b0429389061214613428f96ea30e423e8c4084bb2de42418c3a84a711d423c8b46849f2d2c2418c04848b11d423c8b6e846b300c5a4847d181108be3a5868d0e9a1bec0a284a51e7a08d2116cacf0206304a0fec4c31a4d07de65c8f0283db293407d8b0883d3185469841e585ba3eda0f0c1eb05cd019e19a8066809b2e240268477090a2de20efc5090c5d026e51c809b15aa040452641bf8a12333406d41bb822a28720dbc3411201035e36190331151035606b80d50f420414467417588fe2f2a057c0af124223a408b8910827b04f41d4404d809a2da204fc129013d057e3ae84610f5104f60ba9004825f04140f2412988aa11843db412793ee286a06bc0d101ad0486286869a82331424696410d82423582079c50b06a1036629681de81870a6c64f40bf88aa036205bc527184502be05780ff021623c2057c98701fa23fa04fc76108a61daa04dc105021227f2046c0ff0212283203cc7ad10e101ce5dc8a2f1649013e452804e80b31e5c22e8788809f0a3c420404d88f230ca024cc331c662f5a020cbeb173e096c567402f805e229c3d8402f914e1442014c25302aa093200cce5d0a990036006802f01fe0414549400d95ce2a9c0888b70801300245768aad02222de2004c2eb01f203fc56c4005801a002405b83250642003400283d31cb600242a08f5309e217b40db400d800a00640048eb3005200346c28415064a35142fe840503ed003600c8009000a3acc00680290bfa0f546c28415064a0c840264029813600a40204019800a3acc00283d307aa00246c28415001a0c941908019009207a2026c3970421012671c820e808338e47dd400d8092003420a80050012361419280410bfa3cfc2028d4503ed0126004800507a600340258e2300a20c940058973015220ec19081b68083003400280091c723bb47598129025e00a6016808b09fa388a006c00507a60064002800d1e7e0f4c0048d85080a0c9401485f10bda312427686111b4a0c84027810c80530024014800507a613c46a68d85080a23740db4029800a0f5420a80091b0a0c94253832102bd0036004800507a60f546c28405001a0dcc1cf83c8801b0c84004802909da18440068125000a0f4c2788d4d1c7203dc1ea8317064a03cc020866d090a148c02c8876801b0024014800507a613c46a683d51b0a101400688dd06e5003600283d3005213c46a680091c720f5420a8321001a36146b4852309aa03cc3e383091dae10647704029800a0f4c1ea8863000a0f4c00485ed082a027a00ec0bf0c8500160048005003a257c05c812706d9007600480050092083c00280b9064a0024002804900e63bb401480f7003a05fc03f88ad027900760048005003a012671c80b8803b083c00e40299a9602e471b8fd8803b0c84002801d01ee02e200ec00500e60024192811900820c74057860f188e22d4456807f045d00160398009000a00a400e836f06be0784107401d800a002405b8073000a388c00e8009073201e4039801d000a00a4024817f00120e646c2831708761014108822d038607042f740498012354427c84ed00e600a40028e23011a17bc01ac44d00570edc21c402980e60074004804d005209146234029809200240268325068606ec0398005003a0c5c1cc802b06c600a401a8d851dfa06fc76b40298d2e035c06a80c300521924472402b837601240048d85009a0c9400e8005073200d418b8d0d1a9e3514439802b0f4d01360dd804900e6001400e8009016e00246c2839906420c9402680788377001400481bb016f0c8405b41e19a9607840fe41bb83da00740248009064a10140dd41ed801200740028399009201cc6c28321064a) (ReplayFast.packedGroup 6 0x273c4e480fd13c519061ac80b2895b1aec2568eb91f2208e46bc463d876a0f62319c59f079917f62bc85871f7d16d62c3857786c63af205fc43f017d15ce30a8de480d7185441d40379b2200dc03545718b3e0d722b7c59b0c2a183a1e7c23b079e13ba2b5c52b0e11152e0a0854a8527066414944998d6e1262108c06d1ae60422089cbf516820414561410f8f2e08443c6406d821e044c0364003860e000a2b2c58d1bc512ae29684aa8ac3167c1df837e806f00dc11945599a563bd40e64547855217ba29fc7950f2220e43c94045808a061229bc3b51f41149e3e881630f91124e249818f0dfd0006000856e8a0700042fe401b8002006a27fc0010a8d0e5e000839686e700041b944f78002225a27ac0011cad0d7e000835e89df000475644cf80023f82263c0011ec5130e0008f848983000472a449b800222da24bc0011f591256000856088ef0004457444180021e7220ac0011fc506e600081b887eb000426743f1800218ca1ecc0010cf10f360008f82875300047cb43a38002339201cc00100710e160008e4e8703000470a437f8002365a1bdc001195d026600080988473000411c437780020fd21aec0011d350d660008e5286a30004728433d800238d2167c0010b6909ee000835881870004061425d80021c7212ac001079909460008cca846700042814229800215da112c50918ed0846639878883ff058c5cc41fd8a9e3fd200ac11d1539003e0078015067a1cba0fcc79303ef08cc3c141c385ba38f43c841bb8af23fd439e86df0b92149c2628255096906de2b484c71a6906b60008d7106fd019603280d48353149c7f441a788ee1fca088c11101fe0414544406d821e01b41ae88d91515044e085835c8213042408981170216047c502411382120e045748113144904260d3810903762b8a084c0ff021228220d3c38116a5066e66c8f37057d05f6164878482f7070c0284167859e1e0a065c46504b9031629b819a817b14dc0fb4085880a0d42036c0ff06ed00fe036803e810314fc0b3404b8882332467e854f065615647a28422808b13dc11240438436409200fc50b07b1000e23183f0800307e4000817d1dd500060fc87bf000211e40be89ba8003000c19080010c81000e2b583a900030004040804a8003012c00f85eb008602f4022800302fa000417a84ef09363c7c04240bd9dd2000e1e98002810b13fc27781cd092a159444984150352069c3fb80010f9611f481a404b8ae2007e001892507a626f423e89b48007012c05e84f50006010c818837b003e07fc0fc8495092e1dec3be877f0eda0e8c2618660803f010c1bd84ef0bde40dc00f4003809613d400180bd087607e42b98495092e0214829824d03fe08a43bd877d0efe1db43c083a3098606b4693408589ea10ec0fc857304f607f4128404b8006125424d8e0109ea02f42b9825103f2125c0258efd018a07fc3bd877d0efe130c04240c583f209ea025c043009607e43108210817b0c9400f400389fe1254277817d09ea000c0e686490c8e159444981a9034e0e140d3893d119a228c6ff817b018a18f2001c17d019607e400180bd0c8d000e27a817d03f213fc2b984ef039215941288f29000613043df8979119a24040db8dff1abd130601684c089eb032c2f5857082fb07e476e40cb819613d2025c36700961132065c323042102164bc892312ca24f446689010006032c0be80848cc324f40d6c1ad11450e160fc8495092e0e122b2c4ff09de072400082f5092a15922b8c1f90c4113d60fc89c083fb05040fc8495092e1e443ca878f03fa1e4a260c4ff1da2324a20ac977000212544dd88a10fc224ea1d1c001125e12744bc41f9882a07e20d3c1a70356223a065c0c5019622fa108c9ab124907e60fc83a306463ba20fcc56b0752125c24d801f098205b482488bb0cc23bc400082f509ea13fc24a8f1904520c8c108889303f21e3c3bb879120823b92260c56b09820ea22b2c9031c1a40bc3fb44c18cc2007c77884950ae2351c11485650b76084444981a90b763bc424a84970f1e1e443b784c1034e24f22b2c6610aca0c8c2df45718aca15c42b98367008a010c45c46618cc2007c778800105ea12544dc85bb1c1a1e3a330c9b90b76007c7788001092a3bbc7678939090e24da0d4c001092a225449781a912f11926001890700ee2232323c00105ea13bc24d8f1e8c870b5c3ac46298c521acc17d4641936e269423f891c8adf15bc04b8fe282b706140e381b3197e056a31ac40f00090ffe18883fe8c5f161c70285ae8c230c7c2e046058b261e5a2a3c01b1ec514c62ee864c898f0ed42a342ed97f614c426340df85da037a301cbbd090e2eea2fec5d71f6917c65a9847b16a1177675b80f08b6f2aa459e825b163516b623d8b2c80cf0c4c7d8806706e913f602184fc8a230ce43798ec318b2048c288457b88a214e22afc3b50f9a3e822a3ceb707a60ff2298c47d08f62d1228cc5c10626038a288c0f10c4113f60cb8523030a06cc28143db876e0f6a00dc01b1c990d6e1ed835b07b9134e1718c1a8693111c1a444cb87562ffa1e5c0e5079508be2c1822e898f2ffc2438b4a83ef0b3c0fb8518896f0e842cb44ab840606fa253c2dd1d2a15a47d544a58afa1c1a251c5870af20a120e2c30318ce0714410425d875e09721f2c4c507c9077618381dc890b)) (q (ReplayFast.packedGroup 6 0x30cc2f38c2b1a9a0b42174c2cb0f050b5627686151aa10a9e223878c85473e943ac42058c560d2a0ffc5d30d1215c46ba864d02860c7c11d900a81d3142421f84511fea32d439f855d0cd5030e15d883b0a46030c2d6838101d107a615b8f588363110c25183a70a1614a43758711091212342a68549019a01ec0c186d6833b1e24183879082871aec75b8da881830bfc14940898b9a0cb42b540238776088c114401f80a20224011819d1d060f5c151818709e613ec2f780c10ffe1edc3d181390cb6013c00f40c19f660302044c2dd0f2d008e01187971e92150c0f48ded1f4a17a42d485f88047022415b8777031214b415c88db041a143415480f704fa04e43cb827303fe1de43c687890f26085441a85cd065a15f42c6868f12a22bbc0d886f90c72050c01183b083ff1a240ff413980b61e5a044c2b90edd014610282b90ede178416a82d9054e3d24109819f05720aa43c6859300a217ac3bc852908a617ec3a6822f0f1e022418185990f0d01462c9878d0a1a14a468680510f0e0cac1a784cb05a208040da8cc10d4e0eac09c89e685ab0ae42f08777041a236c3b787790a1a14a4154817519d61d3433e86e9091e17dc2a5878e840b06743bb82d501ee3a0c168878d1d0633ac3a686e908a61e1c29483a71b9220641748207040a0d022f0c2b71ed636ec7ac8e83058a14a4751874d0dd21e1c46d8dc88b4b16640da44cb88a60e9c00c44c38c3e3222254cc5918da179c26143a187421c8c640848886230eac3108c32834f169418881a718c10cee0cc833b04650cde19b871e87630ec41d98f7088f70df422884ca807b1ba4363850b06a6153401e82011bad06362548b3b167211ec59e4027804e063c0c68f708bbf18546f045ad89f618246514599887a0cac1d386a68ac7363c80f44778c2a1832061cd8f10760b740614097882211da01dc5d51e6625cc6a683b7045200ec04b453f8b3e14fc2ff454784320a1a1a6c343074e0d3422690088a7f0ed469b81ad0c9914ce06686d6872f0e5c13d825289c31ee45e144bd8f722f1a254c6610cce2faa252c4a5182e121c60944a588fa406a249c25d089911d6286864887a32cc41e88b2a8843101c5e74401820a287200cc52900310fbe2838cdc8393320c2fd401b832607240e781eb00350fa608c84bd0c450f962d185d50c8203c21e5c52b1d0d09de2288c8483ff166c30a85c2812f025c13b80ea81f33dbc468810501f22bd20d3c3251bbd0586203844f075e12944b1863682772154095405b80fa016c7d28ec3058a400c3bb813b19ce377c0b084bf0cfe1dba09dc7770f260f943c84085810a2f345e784791659016e03e826300fa016c80185f880b7016c1978cd30eed016e03e83e900b6074c10685a3000a16840d3813b058e07fc1e583e50ff2211442682031c210f961f2876e83ff1fb41f2882a834f074c10685a10a420b7430381750a8e20b209dc07d0a820fa402d81d30a42174c19782330b4204ec2d1800503a608340d38bb9176a11d42258bb6834f074c0d38203080e07fc3fc405b9f5e1ddc1f7820300fa3ebc106854108020fa429085d3065e08cc8018d8900b609d43d582bd0ef209ac5d4405b8a5a01f4290832f08963a0c02d83790c6a39ac1cf82f50c761e3a1f7c869058a01f47d7854108020fa429085d3065e08cc3f487ed08963a0c15486351a3e158c3fc86a30d421bec13087eb1cd636243fb8f5f06f10fa603e90030f250f4623f85ac86e308741ae42659aae17820ddc32f037503665d98bb108fa2c8a03ec7950a8201f47f882c50b361bcc13288c101b21dda0ddc5250465036606c843b087e396c3c640d98d8215fc28482190bbe0b9c15481bb031e14b424888c10b9e15046c9873f0e6e1c0c37c8c871e5e314c3c880d101b208041b88ea10f190dc66c9873f09221a5421087870cb214942cc8d871d5e1e2a132c54100fa3fc4162859b11821bcc13283d50f1d099613283710a5a1dda1b8c777043214242e78e5f0f1e1e1c3bc844302f61dbc25487050f2212fc249426589c208643bb878708860cac3c68ea102f603443b7870d0d46142472f878f0ef21ba438184a90e0a12fc2a4853306e106ee72f877882f7062c15783d1050d01f63108d41000a361403e82df02f6204c42f884910ba058c203816f174505ee3108d4100fa0b7c37986c1037610ec21f817b0f1906ee6c281bb0a7e203a0ddc1bb108e20e440541bb8a1208640028d85037620441fc8163103e1a6c1f78ed709aa099477083e918790fbe3828d9f097e05bc1898265174a0fbc5ce469b8ff61a6a379c6c10f051b0e393835c8d830b7403e46798f2a19e43bc442388aa1cd20dac4530dc61d340da84228d770fec1898d74847b034c11e8d1309bd1ade22d8cfa8d672d0457b80ff17e90a2e3cb878d05161e0a2adc7970f1a1e0c2ad8786824f00cc093469b841a05d234bcac701f22d2a061c2b71a72148c6c780c31ed50fce32083f301711a2620880048bbf343c2ef40b58a86340416d80b48d0f0cac0654175966a2f5c343832102e91a1e5eb8b3508fa2f42340c0991ef919e6156878280f301e444f4667890e2fc2330c47f08fa2fa2324c1890406036221ac52d098a10d470944ff9bea1e520b3c16720650c36516825b140505ee2a08ff918d5006e27f801b02f50ac6158830c8c8f) (q (ReplayFast.packedGroup 6 0x59622981de812702cc05c83c101260f620abcf1306b905462f58da882872d34606847d180e11fc1908c0082032d34606847908fa302c1e98c0681f7091c13940dd9a8a0c8c181851d1f623ca41b58d44818b3adc11f83771d6502a635e8228810325d4485847f08fa25b4190897080b3167c1da864d06fe3ada02bc0330fc9014e741844b0c6a39aa01ecd4508960c0c0ab8011015200ee19283e0804314ac2bc8509007a1e5c01d84031cf21cfc36786e90a92153425f84c511b600843c8403b8a5615e428485d900321e1c3b7803b0a921c4c388862b0d9239e415482e704363ea43bb818900ae3c940e18758807712fc264803a807b006401e8053097e1324382878e80a714ac2bc85090a921c4c315843f1fe900f62958509007a152438a86df1c361de201ec4bf09921e1c01dcd450f1d008619685a11cee0c141c3846b11821d6200cc0210f2a00643c98789048600ec3cb402786fe0b9200cc03b00421e2429582fd004e00642028411007a117422181c90a9e33c201ec5c9065214ac28586010f62115c1d0803d19e2122435587c3060a154437784bf0b3a35ec37c86cf0dd20d0200cc03b00321e5a01ec3290a56142c1c383e90d961b2425f86c50c561c440a8835303f6178c2a682f50f7a06ac75c87748033009c3c482fd007a142c23785910032333c3a686e9044a060c194852b0d9e0e2c03883870d8e1d243158443039207ec0a884090c5100f63c580270f120ca417e83b500b200f421d859f0a56117402986cf070e0c1474640538e7e1d3402940598f12008401d83290a16013c336834d03621b1c628873f00a707f467e403d876e167c62d873b028500ee013803d0d1200843c482fd0a160d0c1d5808100a60edc221803b097e3dfc38986c502a20bd41ee8eb30f1619dc22b83e907d62b3a01dc03d0b361e24344808105fa00840298443076e174c01d80c50e25014e1a183ab089a19b40298c2a807700f42cd86890b8a020417e878906860eac02c85d3076e03743ac8373007610ec194852b0f16031423886cb159e2d94080838a81bb142c29585490a9a060c2cd85d301ee1c04221878b0eee031433b840908ae081c37686690919020601e82fd0f121a241a1859b0ba60084194852b0a160ed42b880e301e207fc1098305015610ec22683e50e021ddc040900b04ce031434886cb0e260e242a681db03b2097a062c6c50c5605446c982f5095a1e3a040c03d00421e241a181ff089a0f9438087770ba615c4109850b097e18447bf85dd0e263aec2f287270d3e396202cc59b0ba6170c2df8c3300a60ed40d6855e80a7115c3c5403d80424064029802105fa1e241a183ab0f26103c194852b0a1614dc182803d0f8236c439f86cf070e1f046d887370b46117c228875911821ddc3d980590cbe11f441589a11fb900f62c4803c80b31f043d98db10cbe1cdc41589171fb9014e1a183ab0f120bf400280530f16115c2038c2680a70d0c010878905fa1ebc22b8310807b142c26281a90d7e3dfa013c795004301643c482fd007a014c010802709ce1c4c66f852b0c760bd404080c502b2009c29584e70e3618b431d82f5010203742d1863d076a34d40db83fd0e4e39d41cd80f39f4a1dda06ec43b080a1224228878c818b01643c482fd007a014c010802709ce1c5436f86b9018a0ed425040c580a6008417e80590f1200f401386270f15020622384291f9a0012013c0271d02146c3c740278f1a1e3c21e8451065214ac1a18f0b0b321b8c3778277084e12241d6855d080a17e431e843d08a21734194852b068611ec7d08305070e13ac36582830d8a1c9c0a882f5036d008601e879300a600f426182fd0f1200f40298081018a0084136804e80431e24273871118a20594285832905fa1c4c36283530e3618b43648cdf0a5618ec17b82f509921244355838b091a1014205802108521edc13b842701120ecc07d80270cc90316194852b0a161ef42c3816508ba078c245874d0032102c03d86c70d9e1ba40a883871ce20bec2668d6a810310ec7e24059807a1e4a029c0530f120bf41a183ab0bd6111c3c684511865014e17e8789007a0aa40298343075618d412940538f261e5c029846908de11cc3c6878b0eb203740fb40538f261e5c2c383290a56142c7ad80190e9a080406286c70d9e1ba40e9838b0cde31dc029878f097e1314266851b198603cc3c8802101021a0c0fc81a31b36055a01ec7890a560bf41a182d5007a17b42f98615075601643cb827f083e0c140c882d1185509fe36783068323142c0c884bf1a5a1c446288cee83230aa4194850b03221e2c2c88597003203142418790818b236c3bb8f81018a1e0a0c8c59f08223a3202cc45708ba1ec42088252807b10ec3c483290a560bf41a183ab007a1e3c0c8879700b21a9c183403d86860eac01e81918c2a18d40e8403d88760b543c483290a560bf43cb8059007a1e0c153818b031e06441d882ff04fe20c2153c5cb08760d540da82a687631e5c194850b0f0603140c58191060e0bfe194850b0d8e1ba41a98e711d260f2a01ec5cb09220ca4295850b060e1b1c3748355007a0d4c1e582b9034a1dba01ec2ff0ede0ca429586cf0dd200f41a0c1d50eed0bfe28583410b2633bc00c874d034a1b1c63e42d585aa01641a182fd07560bfa1a0c4d9060f1d3467742ff89e2) (ReplayFast.packedGroup 6 0x169c29485fb0e961a3436f85af080a101c3c68447013902ae294826b0afa1b6c3a586930d1a1d64230831d097e169c20b822703b6079c2258787065609d432188430aca034405580f883cf161c135857d0dbe16bc20384050d1a169c04ecfc505521e2c6d4809d1ed9076e2d3843b1f023f1415482d10ede3514297878e839b0aa41b487aa83670e0c57f4011857600a2005c0110016026439740c381863d0a0d8c543041d031e17380c6835b2af459b810517c5064620b846701de2a520c6c06d0eb103ee07d81da80e701cc0c6811f0216285a0c6ca33020e2cc20c1c27b1c45060673a8da90171023e06a808e82eb08dc114415b804611320a7c4bd166101060c680410f6a2e8412d8ad280830bac0204137836e0a7409b414185ca0a8414e808b026f00e42178232825f10f419585290b490466045889c808316dc24380408227115c22787a48203205467486fd101e164c662853510121164229880b0416203207dc36f1456075c51940e780660e441fd40c78582050a03dc2e90f2d01c6401879680931424196852b08a204641d283cb1e760e2c244848d030601c42994043865610f41d38f9f0369007674781b0800f1b6436a86710c96001c0a34017808612147b48c71003a010c2428f6900f610b40d6809b002e18742eb875902ea056c14d82cf064201240978c9a80f706cc6a68043803a026c0d680430c3a19b41908c2f064a031a021c197045606b4226401d803a026c0d6861d03a1007600b8323003a171c04d81ad0c3900760e3801d01f60c6c1f0401d832e3a240e3822b035a0c6c47c849301f6112200bc09b04f2065c00b8569053e0a9402180e7003a0b142c281cd0a0a06b4744861902ea01ec08086190f2e11845bc407b830201ec0cb8569053e0b142c28113198e1e5a089c78f044e0d8c25741018faa1f3c2bb87d2803b06b40e38f590246049409b861902ea09640c8810113aa007455a410183b21dda073c2790086369c0cb80170ad20a9414f809b035a071c0738125026e18640808a3b172a05d41e489de81cf09e40218da7032e005c2b4829f058a026c0d68e891cea186408987970f9e19443e940439d12026c0e3814103cd005e13c809b038e06b40c28e89002e010c65584bb09aa186441a8bf68087071c00b809b032e08ac0d681b3030a3dac0a7837f01ce010a09bcf591e21010e30c844d0cda310c620832306320e4c027401783fe026c0d681851d12071c2eb84bf040212ec25c8cab026e363c7b5837f01320bc400b80e11132186402142019d123b5a073cc7b01ce10b479941ff838e3a240c282791b4e32ac25d84d5013606b40ff8ed70c322fda0ffc2791b4e20d20f3c7930f1e181441a86528087175c04c8759027a00cc02180ec813706140ff809b0c0e079a04dc1850c1606b404d8620819b00643c3409b832e071c7448185035a08ac0ff8201054a182c16e85d7019a0fd41f884ef0926026a041ca7b159e309c0418c1c81371d641db866d01da00cc04d40cd830a182c0cb81c71d1206b41158201019a16e4191849304a5080610d8e2a83ff3f246cc41e7838e1b747888197030a3a2438586b11b0a35443058cf909aa15a415288ad1dae2dec56d8c45174e041429341af873e12942f8417d894a2d448118b5282b7363c758815a82730b5c0be41219a8a0c8c37840e999c6077a06ecd4f0f19015e2b8823f0c99009617a832f0a82340c1af8378804711143c6823d01d209f4012872703fe112c21d863d004618840ef8cd51bd20aa406880570e6e33cc766878a80af37ac6fc877280470094074827d0e4e1114225859b06fe008c6c680dd03a6083446d812105520a7c6c582dd016603b402b8758824310ec22580e903fe09f401287270b360dfc06e83c70ede062428b81d311b608342eb82551bf21cfc33e86e9035e0504633878f095604841cf849d0c062c9a06ec0b50eed00963b781ff08061de421d8dbd0e7a1a3401287790b02085441a82b104620504633878e804b07fc21d87791b7a1d04316873719e61cfc367823d0b02085409c878f01ba00943c441398b36079c33184bf04ce033634485c4804b114419683a50a721ce4682852b084e0e2c2468025019a1992010c3a5004103a6225879504021e0c07487c501d21e0c09c843b0ede145c15782070f160ebc22782250af237ac2c5821909c908963c5814b0f4d081e1038759055e3e943bb82250af61e9a112cfa50eee15e413240e98f0604e4225843b044a08f412187710a1203a42a982e71ce503a60748d0505461dda121c411055e081c3ac8fa50582083446d80d8847b08043cb42258272112c21d878b075e089439b8cf304ee1e22112c2e701b504e63c1843b04021dbc10381390eb1081e0c582af08aa034c64580bf051a1b942aa874104e108060ff85f5088a10ec10080dd021d080621d81ff04021e3c22985930afe0a12100c4450f1907fe225879483fb16441d78d830e6e178c26b84db1add07de02c80f0836335042a085a30ba606c425441c5838a03720f1cd530f05077e10681dd91b605d2026c245064201320edcb9b1772076452141c98b9e0f7a0e1c2c9047906e6165871880cf0c5403341b7868e133a0d8c5111a8106b62eb84fc8047175c01141ab894e1b02033ceed00cd01de23181dc803b01dc00e41a983720d7a0c8c30d1475)))) (q (q (ReplayFast.packedGroup 6 0x7403585d10bde125c00084150ace022c02c807680d70aec03b4031803e00c202fc5230ba205fc2a281a880631de47b5801d10760aec4328031004e001c29185d1089609bc03585b300f6130403783bb0772017c14983ab011e15640be406f8ba20074432883b00d60f3c00385b3098208e404785d1003a0aec41d80590062148c81381cf00de064c107406b8576148c432844b04de3dac0038011014e3acc066805f804e0cdc171805d82560632018c01d006216f400f877910ca0f4c0084031907601da013c01d00d601da00ec01d000e032c2fc401d8f2600740748778800f01dc2e88007004e15c47a140278c7a001e00380cb0ad2087c10e821b01de009c018805d1f1a08443ac405d800e086c15d88650a4617441708155003500c6761833705c1009e2918007043617442ba8569004e163c02e8f0f043e00c414982331e8613441c7841102f9017606580ef00f206ca018c007043e0c3c26840078062017429185d1046606540cc83bf1076001c30f83d900be01bc15d8e83098d01be15d8155038d017e018805d1baa083a02ec05d0062001c41d82bb0c3e1504043860903623f640c2405d80ba001c41d82bb0196174430f85a30d02017c24f405d800e030a018c0070062168c7a140318a020aec29185d100ba00c40e7805f82aa0d7202ec5230ba20aec1b8850102ae0efc198822902aa0aca003c2bb0a4617442cf83710052001c280805d02ae0efc177833104520acc12085c080bb14042cf82bb0a46174401881cf076a10442b8823909ee402c18f80a080533dac0708560800f167c41d82bb000e1c7c01485bb0b72092c09f8c7900be0e52014c0070e3e167c6ef816f027e410c41d8615000e1c7c17180d70b3e148c2e885bd18f20cec014838f01c500a641d85bd02f9001e06e859f107618542d382bb07c6148c0d185d101d20eac13783b5082215c402e80d705c630440038169172e01bc27b802880df2f7c0bb80cf044e2e0c09a8147014a19ca003cc110b4e089c0d185bb047608e460a816914ee2e0c0bc80c9000e103202ec5d110ca03a42b883b50576148c137883b0756167c06e8615032621d40b680f90b7608ec11c8f610566006c02e807b182a2d3c53b8a4115fa05e403783e681f31044805831901c503a6225886481bb219422587e281a7353c06640cb9a9e098c06640ab88be057a04ec42b0e7501de00f877880b313bc12640338a8203ac0db80331c4e0c541ce40519fd6186a023c43f01a6115421187371fea154c2aa8dd90849010e30a804c807b0b2c7938c630df9007e00e8793003e105c01e80dd019900f6131801f807a007c22580cc803f00f400f87970f1a089c21d852908961e1c1a7812f0656142c021878f036a35bc17a86e90f1617041f78411076a3adc1ff8790807b1e3400f87970ba200f402c82d10a423a0c0238f8100a20a5c3b780d10ae21e2c40d80cb0dea0c9c19685030f1214f40e2879109661e3a023ce830552007c3cb84530b96089c2e88783008e0af410b80bd08361ddc03d83850b26220c2ab878909ba1c440a680f91a5901663c680590f06085c00f879708a614a4113807b19fe1d2434f81cd050e13a46b7807680b300f400f87970f1a0144068824f03ee1e2a023c2a90f2e06e43c1403d8eb2007c3cb878d08a6172c113804705a23a0c154828b1f021dbc10a8cef0b2600f43c78583015500f601e8c66808f011c3ac801f0f2e1e342298b09001a0e0c02c80b8808f007c3cb878d044e03440778f81008e093c03bc5310f15011e3b7867b01de007c3cb878d08a6089c1688e8308320a543c7815d028a190c5c2401f844e174400f809d008e166c30a804d08760dec3c1878d042e03a462584770f121ddc0c7816b034e1b8c37386cf0e0632e414382c51a223edc3c880770f15069e62587891e7614643c5416b855237843d540e9813a1e3400f80470c2a013421d8759070603a435286e5110e38643c586d10f1103a604e8047003e0e0c2b782c50f06085c73782890ede0aa42ef409d803e007411387930c2a0d22023c01d0f25007e00e87930b3618542b980e8803b15f400e809d008e1e0c32f81510f1a1e240668451065a007c0688e83052e18f43c5858b080e3a9c37081da82a306ac02d4047803a027402381a300b605440b5878b0afa1e24203872d0f2105ae04e80470556062c10b8e3d058a0a1c13086a0808f05443b7878b080e162c10b827d044e15f40b58789019a189c22581db0f1e0734395868b008d05ae2d385cf044e098c13a883502c21e320a8c2270afa007404e827d0b4e17447d28777076a03140668301106a359c3c840c5876a168c2e88d0d1d0618d429b83fd018a0542055c4910e961c84117409d844e169c3cb8587106a15f404e878d08a605ac3a586df0b5e101470d84bf04ea187c3a3409d8b4e07e400e85a701ca0fb200ec0ab013a00743ac878d08aa027405585a30b4e15f41138275106a079c6e787771ace0b4c3c881a704c21e24366900e83cf03bc1c18af4803b3fbc00e80cc815702ac04e80050b4e1d6411382750f16101c22d8bf08157169c05541db9aba16ac07cce6d0f1d007600e8440813b1e5c3ac8461044e02743c18643042e379c3a4869f01f2156c7fd828a81f3111c21881cd1cfd02ae1138834813b169c113883501561d6423085870afa) (q (ReplayFast.packedGroup 6 0xc5c5f3407580d601dc20385a3000a020a037c09d00d601dc203801d0b4201bc32f815111c200e40898c37062e0674610406f8b42166c2d187590106116c056827901722b645608607106a1e1c566844304ae01bc55983d300e90276035801d0b4602743ac80b91a9e008c470806e813b01ac00e859b0cbe054447080c7022601fc62040778b361e4a037c45b1d49007603585a10b36168c0128077000a101c041865f02a20074444806e8107168c3ac845b015a30ec569860701760e64583406b80d6168c2cd88470b4221142c280af101613142848e13086a058c38184b50e6212041c6406b8b4601aa02dc78b0f221e24105878c80af007c052814280a7175c1b8400b8b8a002c2df40518236100200cce9f0071002e2ea85b304e616f4029804300a2027400583b7047210e400c806309623fc47e5820f1e2900662d385bd04e6010c2d98051013a175402b84c11a9e0edc1ee831306361e2c806834f0032115c041400b8baa16cc13985bd00a6010c028809d001605d411b83bd078610b406284c105261494119860900b9015e13985d5079d014e02185bd0b6609cc0288445076e1cec015837f004e17540ba80570756016c1d480530eb1032e03d802705d90326088869715f5014612e823b07b500060008050818f00040ad40c58002124a01ac0010069030e00084fe816b000433c40af800202d2055c0010335029600083088143000433640938002411a047c0012031022e0008fce810f00043fe407f8002188203ec0010c2d01ee00082c080f300043ca407780021f02037c001107d01ae000884880bf00043dd405980020afa02bc5bd05d9014e2ea8099024e03aa021c0010c39010603680f701260004057810901ee0d440218647008201346dd822700da39d409c8b5315fe29e4354864f0c7e3c240d182e6808703dc0368053008602e462c81288083010402b810b022e2b8202bcb4301fe2be2021c04300a7042407b805700a6150c03440538c26168c02940579d86014e22d878a809b000427f83091bee1e0a021c0f7015501065fc8afb01fa2d2a01ec1af0eb200f4082836d045a305c07383150266303a01ecacb08fa2b3201cc001089900c617983c4804f000417340258002217a00fc001058500760008850803710fc7fa873f0dd21b3c2848451074a32d40ea855d0ca9006600c8798802700040634011800201f2001c003043609742ce85d70ae2313c750878b0f2e1e243c884b70f0d000e0008f6b02b5000600180010edd000e00880030002032c00f878d0f161de43cb863d0e4e0314066878700b6070c3ac40118bea000c2e8878b003e1de400880130f0e013430f80571d050046008845319de1d3436385930a5214342e5832b025e0e9c2658e850f1e06941aa400787a2053c23e84e080070f8c0658007003e1de4001879720021d2466f81590f0e3a0c15b807a8007000c00f877907c6000406585d10c2a1e4c2fc858b080e148401180530f1e371c32b80250f11000e065878d003e1de400382c50002013474e843b0f06006c68887910b2a00743c9840700061e2402d8732803b0b142b7401b803e1de400382c51d3a01ea003c0cb0f1a001c00e83e30196006c3c385f90e1e1b94356856f0f2d0076000876f003e1de40c581890f061c9c3bb82b71ab5006e000876f003e1de474182a9056e1e0c0f185470f2e1a8436f8d0d00a618543c786250f25001e000800708b2004435686e50e1e007c3bc876f0f0e14840118e831b360aa401e87828027000401187868023032c3c6400781961e340038797089e0f8c000801105ba0b6c3ac80b9015a083446d8ab8802300043b783af089e032c1c1805b05be1e243bb8011087609dc371870306161e4429d85a108e900461f180010086083446d8793000a1082003c44f07c6032c2e8800708761e5c00f82d10ef214846868d9b0c2a181c30480050f26125c2038b06800f001c1d7844f084a1b9c65c80010f06137c3b740078022001c3bb401185b61e5a003c3af089e1094371800103a6236c10680070f2e00040e9820d11b614b41f1805b0eb2007c3bc876f056e02e4056850d03123a0c46b86950f0d001e0008bd300460332000c00105723a0c01880d1004e001c06587870f161e3434387968003009c00080070062004441380d110161c944254011804e0004065803101a20044009880d0e4a214a009c011019620a2008c001004e035c01880d100ee219421d83af0d6a3b34372874f0002009c08086e7197200c406880270e1a20ba000c00100220aec13940118022006c16c80010062007429180cb0ba217bc2d984970d02004a00dc011000200c400e8523019617440778da51bca3e041f880ed026e00b4009c1eb1bad004601880cb007201ac0008031003a001c29180cb0ba217bc2d983f10036130409d4001800e000400f87791d660042000c0770082000480e806b0062032c0f48013023204ea020c0010062032c01cc0ef0037363c03b40018a4601ac2f98031004e032c2e8800101de0a6c00d8039028203d403b401b800e00c403580cb000222b4291801d0be6174400d81d30b4e068c0f5818503e6017c32e801f0eb201fc4fa82090fc90006291801d00d617cc2e8801b0bde00c4013800701960b64091800103d615140c281f10d02017c2d88040800300c406582d90a46) (ReplayFast.packedGroup 6 0xb643bb807f0f2e14b45a087930afa11f4317400d8eb2003401a8275106a01fc359400d801a049400b400d806a024c13a88350082068c02880f7090a020c027807d06fa2d0403b8a3b007e11e45f789df001a2fca028c759006a09d441a8c7113e9010601a8275106a01fc5fa4017852a175c1a88016806b0ad4342819719460004162821b0f2601643cb85b50f1d00b603f88350ac5007601c83b71c1202a41ee401b8002010a006c3670071001e006800700660244035400d8ef21e0c003875900f20ab41a5873719e6321c05f878c800f1de405a8783006600342e98fa50b46001c3bb400d80f21e0c3bc87450f2d001e03c858107f20994287851508761e3c0338786800b0014003820d00860772003c75905b200140218012800b1d6416f820d000a001c04380010d12009c03d80d8800f1d6400280070a120b7c10680010022174c00986890c12009c03d808111c2036c39b800d019608d406c836500e6216c79a8233030e0222006c03907561f8c5fe4007800200446a786890756032a002c00100fe004a000c0af0eee418c00381d311b6006c002800105ba1d640298609003a0e8c0168635052a03147c380a103020032016c00500a60004304819700360b740e9809b054a3c5c0168197003a175c0c18e2707ee126a00dc005000e000416e875900a618240e9857504420a6c14882231c12230c04d84951e2e028401c805e800b001c00082dd0eb2080c0e9800504360a6c1488f690036021c3f887eb200e1fd200dc2230eb2026c78b80b301a9001602080050002001c00d80530c1200742eb88c3032e026c1528183072e00d2020c00105ba001c00d805300fe00742eb88c3032e026c152802d0c6602640764035818a094a00dc5d700a601fc16e86090ae2074c10182a90036007c061805080371d6415a8079019a1de43c48381200e1e32000c01d006a006c7548f4d0eb2000414b825c803700743098869000e080c02981d30082021c3fa87f10a12006c2a985811ce61d4415485ac808300744348d8f0ef21e2403c808b0f190006020800101750126024878880a3021c3fa87f302921fc201ac01d006a21a40e98fbd0eb100d60e9803500a238f40b8405181ee0074110825d1d1500d601a800700d2023402880fa80d31264081810703ae27c201ac1d3003a03dc03688691ab1001e00380a701ee074c14c8d610fc9001e05380f700a6074c00e85d700d2182403f8097000e02142eb8073006a0a7414d823306ca0312039c33506ae00e201ac03504a20d9405280c680d303dc03980b91d8601a2053c0790eb2054432f82dd014e02b46c788e10f121e2c3b7878d08ae14e2053c65f02a202843bc8509086e1cfc37483cb0f11014e0e980531b8a029c16e8759189602f2061c01d076e0dfa029c08300a6029c0e98759017b007430780bd0172002205ec0bb068a04f2053c01d014e3f547db829b079902b610d863c814f07946a0801d0bae09f436187590ef201e43c690070f11014608e8050814b068419985d70465028e0878078808b15d4022409d9a6e15c428c823b04e5002e2cf86110015024607885d5075100ee6a283030076319c0a980a719ae0482033c3b506f636fa000c5d300ce168c7db800101e215c4071851901221af418c88aa80cf02740528da309da00440968fa518ae3edc2e980010ae2038c208831300ce00e405140a580660074369409d80821d62046caaf03b227e2045c581003501361548dbb0099005e0b980168107007416e808a80ef2fd423f8b4080a7007462340298052167c0294075870e0c1429b406f887e337c3158ff704ed00ce019878a80bf017c5738a23022a2dc202fc08d03d90166284850700bd00f623281fc806700cc3c180790f2e00f43bb80590d3a1dba02cc0330f2e116401e87770f0601e401987970b221abc3a4869f05f21de431582c700b2364c3c782810e0a12fc03c87830aaa15e405e87930bb60f541a787ee80b310ec02c878d007a1ddc3c1807900661e5c22183b70f0e31d4068872480b300f43bb878300f200cc3cb85910d5e1d2434f82f90ef218ac66f8cb70f0e31a47fe878e807b00cc3cb807907c61e0c01e878d005e0ebc7f2804b0e961d243c3862b1df61de402c8c690f1e12442bf81c880b300cc01e878d0f2e3f943a4862b0d3e1d3429483e3005e01e43c1802700f61dbc0fe8081083a191201ec0330f2e01e42ea804301a6004c800854506720cf428f87490f0e1e3c31581fa80670f8c002807900de1d643c1845b007a074c03a859b00661de402c80c3042e3bec39b8cf3190e02fc3c6827301a621a41628235180a0bb45ed8b4b050e39bc21d8409073e09a409884e30c6206fa019c0750b3601bc3ac83e30ba613d4056808300ee0edc12e8e09043e00ca03bc06f00ee1d62041c06f0eb203346a780778f1a0e0c0c8407580de1d6422d83e3000a01fc68b8792807b01bc3ac83e3000a1e0c3bb82cd007a01fc3c9840705c2306201ec0790f0601bc3ac8777008e1e3416683e3000a174c2cd84f505c221a405680cd154200f4627406f80221e2400880790f0614240668d4f0f1a01bc0a5857f004e030c634878e80df142433a801b01e61e2a035c07f00b202d40a1401d803a172403585a10b3601dc203806f00ea197c16e81510226363c13a88350ef205845f887b30f4a))) (q (ReplayFast.packedGroup 5 0x2400a8079000a1d64236804b0a52002c00685930ede17ec3a687490c5631943bc86430f261e1c2fe80230076144c3c74009801600043cb4005801600043cb800b01ee005400680790a12001c2948009000a077c7a082a90f2615e474c85fd1cf211a439f873d0e061b7c3c48ff301621e4200bc43f02c900260038008802b003c3c6400b83f201e400780070bea3504005878d00421e22008c59f076a34dc1bf8272801f01e42ea841707c6001c069837d18da316402d843b088a0d3c3c380b70f26167c69b84110ae203c4071801d1c96037c6384007801e353c021800100fe02843c685a7001e00cc3c18079000e18f410985e502f61dbc634878f1ffa1cfc39b87410d9e1ba46798c870c5a36dc02480110eb1003e0218001006601fc06680110122000a003c01b000d002e00580010005002e427808f00220094005883d001e1014284843f00de11441d28d7c801f0cb40088fa5102e14240378451074a1b2c03a400b800200ca001c0ef00050026003800d00ad000e00180150066005c004800b1cea007c1ac8da90066001c01c80c7076a0f741ae852500320d6c1b085e503a2003c0be860903c2011200fc0150ad2159c019859f07b207e200bc00900160fca00ac00b00120fcc00f800900160fcc0048e75002e000c00a8038803f000400f4017802e002200fc0430489005e1da856c802b0f741b0801b03a1002e2eb800300160e0c47f400b8ba6000c04f40098eb2002c004400f86ea0304119400980fe0022005c00b01e200ca005c7590002010c00440038056005c00a800f077a000c7b2806300f9000e0078015002e39d4001800b000e3aec03e400f8172005419c84f909e2003c2ea875900ba03541a881bd006e07bc00f80ab004e37a40214027867e1404278800700f6072c09f82490062381a00fc0c91ed2375c0134017867e0ce400b80650eb1005e2ea83f2802b175400a83f300121d6200ac33503a1000e2ea80b3012a10cc1f983391ed2005c06180030d3200540e840178baa0ea47b4800d003d005619983aa801b00d441a8275001a00540418017005a010400a8083006a003475480f704ea20d42eb81a303a601fc51d805513be00fc02783851c4500fe01a8835001a00b403f8275002a03dc0e981a3147601544ef81971bee067c0e081f4802f01c400b402d80820054041800d1d5200b40388061009d005e03e8be4802b003401a8275106a01043ac8015008200d441a8275001a005c3ac802d022e042c56f810d015e01f45a0402d806a003401640178eb2005c7ba8a36802f047c0858a18802b06b40858014801b0b1401a8275106a01043bc800d0106) (q (ReplayFast.packedGroup 3 0x1d2402682048017000c01980091b1e1de42c0878b00021e5c3c680a118b90026001878b006600043cb8005000e077c02b8f4104363e541548fc301a21e34017804b007a206c3c3843b0e6e0d2c699877900761e3a002c0030f161d64001800701721ada001c079001e001c002800900261e340c980031f4a1e5c05084530146012c2a28787137e06ea001c009001e000a002c00d002200042eb800500f2001c0ef807100521de42c0800500f2001c3cb800b1b29004600387770022059c3cb800f0f1a114c2694011800a001c2e9809c801b1ddc03c800f0eb200243c180470f19002e21d853e801300140038010800b) (ReplayFast.packedGroup 2 0x3006600043cb8079000600cc003800500120b640ef800b1ed6336c06880170f19002e00280030066002416282d90eee164c7e087490c5601e43bc8437069610ec154828f0141002603c8005000600cc000878b0f2e14a42c880091b1e1de4005841301ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21225 : (runProg 6 (evenMask 217) (s21225,get4 s21225 0) p21225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h100 h106 h111 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u80 := (R (R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96) u112 112)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u48 := (R (R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96) u112 112)
  have u56 := (R (R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96) u120 120)
  have good : Claims4 f s21225 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5184,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,Z6915,Z1182,Z1182⟩,⟨(R Z2240 u111 111),(R Z7758 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨Z387,Z5866,Z387,Z387⟩,⟨Z1450,(R Z7172 u64 64),Z1450,Z1450⟩,(R u48 Z2465 48),Z3540⟩,⟨⟨Z710,Z6286,Z710,Z710⟩,⟨(R u106 Z1746 106),(R Z7380 u111 111),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2751 117),Z3787⟩,⟨⟨(R u4 Z987 4),Z6582,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z7525,Z1984,Z1984⟩,(R u57 Z2953 57),(R (R Z4797 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5352,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z6940 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z7827 u111 111),Z2313,Z2313⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R Z6018 u111 111),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1496,(R Z7193 u80 80),Z1496,Z1496⟩,Z2581,Z3593⟩,⟨⟨Z742,(R (R Z6340 u80 80) u111 111),Z742,Z742⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z7423 u80 80),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,(R u117 Z2787 117),Z3837⟩,⟨⟨(R u117 Z1069 117),Z6653,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2032 48),(R Z7624 u111 111),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z3036 121),(R (R Z4846 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5607 u32 32) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1322,Z7003,Z1322,Z1322⟩,⟨Z2356,(R (R Z7850 u64 64) u111 111),Z2356,Z2356⟩,Z3380⟩,⟨⟨(R u4 Z554 4),Z6130,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7245 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u56 Z2667 56),Z3649⟩,⟨⟨Z864,Z6414,Z864,Z864⟩,⟨Z1919,(R (R Z7443 u64 64) u80 80),Z1919,Z1919⟩,(R u117 Z2846 117),Z3878⟩,⟨⟨Z1116,(R Z6710 u64 64),Z1116,Z1116⟩,⟨(R u121 Z2125 121),Z7667,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3100 u122 122),(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨Z327,Z5657,Z327,Z327⟩,⟨(R u27 Z1363 27),(R Z7074 u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u48 Z2411 48),Z3443⟩,⟨⟨Z639,Z6218,Z639,Z639⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7297 u80 80),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2728 53),Z3737⟩,⟨⟨Z917,Z6502,Z917,Z917⟩,⟨Z1961,(R Z7474 u80 80),Z1961,Z1961⟩,(R u57 Z2928 57),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1157,Z6842,Z1157,Z1157⟩,⟨(R (R u106 Z2188 106) u122 122),Z7701,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R Z3181 u64 64),Z5030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5236 u32 32) u96 96),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1203 u32 32),Z6923,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2249 48),(R Z7763 u111 111),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3246⟩,⟨⟨(R u65 Z415 65),Z5962,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1470,Z7178,Z1470,Z1470⟩,(R (R u48 Z2475 48) u64 64),Z3550⟩,⟨⟨Z714,(R Z6306 u80 80),Z714,Z714⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z7392 u111 111),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u56 (R u53 Z2755 53) 56),Z3801⟩,⟨⟨(R u53 Z1027 53),Z6594,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2000,(R Z7556 u64 64),Z2000,Z2000⟩,(R u57 Z3001 57),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z5513 u32 32) u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1299,(R (R Z6945 u64 64) u80 80),Z1299,Z1299⟩,⟨Z2321,(R Z7836 u64 64),Z2321,Z2321⟩,Z3327⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),Z6050,(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨Z1500,(R (R Z7199 u80 80) u111 111),Z1500,Z1500⟩,(R Z2608 u122 122),Z3599⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z6350,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u53 Z1874 53),(R Z7427 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u56 (R u53 Z2808 53) 56),Z3858⟩,⟨⟨Z1088,Z6666,Z1088,Z1088⟩,⟨(R u56 (R u48 Z2050 48) 56),Z7633,(R u56 (R u48 Z2050 48) 56),(R u56 (R u48 Z2050 48) 56)⟩,Z3072,(R (R Z4858 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u72 72) u78 78),(R (R Z5623 u32 32) u96 96),(R (R (R Z275 u66 66) u72 72) u78 78),(R (R (R Z275 u66 66) u72 72) u78 78)⟩,⟨Z1331,(R Z7024 u111 111),Z1331,Z1331⟩,Z2382,Z3412⟩,⟨⟨(R u4 Z561 4),Z6150,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1565 27),Z7259,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2677 56),Z3680⟩,⟨⟨(R Z887 u2 2),Z6430,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1939,(R Z7449 u80 80),Z1939,Z1939⟩,(R (R u56 Z2880 56) u64 64),Z3882⟩,⟨⟨Z1124,(R Z6776 u111 111),Z1124,Z1124⟩,⟨(R u106 Z2164 106),Z7676,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u72 72),Z5679,(R (R Z332 u67 67) u72 72),(R (R Z332 u67 67) u72 72)⟩,⟨(R u27 Z1396 27),Z7089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2415,Z3472⟩,⟨⟨Z645,(R Z6236 u80 80),Z645,Z645⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7304 u80 80) u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2735 53),Z3756⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6538,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1966,(R (R Z7478 u64 64) u80 80),Z1966,Z1966⟩,(R u121 Z2938 121),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z1163,Z6885,Z1163,Z1163⟩,⟨Z2196,Z7718,Z2196,Z2196⟩,Z3199,(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5244 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z6930,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2271 106),Z7782,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z424 65),Z5978,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1474,Z7182,Z1474,Z1474⟩,(R u57 (R u53 Z2512 53) 57),Z3574⟩,⟨⟨Z718,(R Z6316 u80 80),Z718,Z718⟩,⟨Z1808,(R Z7399 u80 80),Z1808,Z1808⟩,(R u53 Z2759 53),Z3826⟩,⟨⟨(R u53 Z1043 53),Z6614,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2010,Z7582,Z2010,Z2010⟩,(R u57 Z3011 57),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5572,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,Z6976,Z1310,Z1310⟩,⟨(R Z2342 u111 111),(R Z7840 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3352⟩,⟨⟨Z532,Z6074,Z532,Z532⟩,⟨Z1518,Z7221,Z1518,Z1518⟩,Z2623,Z3620⟩,⟨⟨(R u48 Z767 48),Z6366,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u117 Z1903 117),(R (R Z7431 u80 80) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2818 53),Z3862⟩,⟨⟨Z1100,(R Z6678 u111 111),Z1100,Z1100⟩,⟨(R u57 Z2100 57),Z7647,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3084,(R (R Z4875 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u72 72) u78 78),(R (R Z5630 u32 32) u96 96),(R (R (R Z280 u66 66) u72 72) u78 78),(R (R (R Z280 u66 66) u72 72) u78 78)⟩,⟨(R Z1339 u122 122),(R (R Z7035 u64 64) u111 111),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u48 Z2403 48),Z3418⟩,⟨⟨Z599,(R Z6174 u80 80),Z599,Z599⟩,⟨Z1569,(R Z7282 u64 64),Z1569,Z1569⟩,Z2694,Z3686⟩,⟨⟨Z897,Z6449,Z897,Z897⟩,⟨Z1947,(R Z7456 u80 80),Z1947,Z1947⟩,(R u57 Z2916 57),Z3886⟩,⟨⟨Z1128,(R Z6791 u80 80),Z1128,Z1128⟩,⟨(R u106 Z2173 106),(R Z7681 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5731,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),Z7126,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2419,Z3495⟩,⟨⟨(R Z649 u78 78),Z6260,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R Z7340 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),Z3762⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6549,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1971,(R (R Z7483 u80 80) u111 111),Z1971,Z1971⟩,(R u121 Z2942 121),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z1173,Z6904,Z1173,Z1173⟩,⟨Z2210,(R Z7724 u111 111),Z2210,Z2210⟩,(R Z3207 u122 122),(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5267,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6935 u80 80),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2299,(R Z7790 u64 64),Z2299,Z2299⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u65 Z431 65),Z5998,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z7187 u64 64),Z1481,Z1481⟩,(R u121 (R u117 Z2550 117) 121),Z3585⟩,⟨⟨Z722,(R Z6326 u80 80),Z722,Z722⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z7412 u80 80),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u53 Z2763 53),Z3830⟩,⟨⟨(R u117 Z1059 117),Z6634,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2027 u111 111),Z7600,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4838 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5600 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1316,(R Z6989 u111 111),Z1316,Z1316⟩,⟨(R Z2347 u111 111),(R Z7845 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3359⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z6110 u80 80),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1535,(R Z7235 u111 111),Z1535,Z1535⟩,Z2660,Z3641⟩,⟨⟨(R u65 Z845 65),Z6382,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1911 117),(R Z7438 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2822 53),Z3874⟩,⟨⟨Z1108,Z6694,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7657 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3095,(R (R Z4891 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5641 u32 32) u96 96),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R u27 Z1347 27),Z7042,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u48 Z2407 48),Z3427⟩,⟨⟨(R Z621 u14 14),Z6202,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1593,(R (R Z7291 u64 64) u111 111),Z1593,Z1593⟩,(R u53 Z2722 53),Z3730⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z6478,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1954,(R Z7466 u80 80),Z1954,Z1954⟩,(R u57 Z2921 57),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1135,Z6823,Z1135,Z1135⟩,⟨(R (R u106 Z2183 106) u122 122),Z7691,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3158,Z5004⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5823,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z7142 u111 111),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,(R u48 Z2458 48),Z3505⟩,⟨⟨Z706,Z6274,Z706,Z706⟩,⟨(R (R (R Z1734 u2 2) u36 36) u42 42),Z7353,(R (R (R Z1734 u2 2) u36 36) u42 42),(R (R (R Z1734 u2 2) u36 36) u42 42)⟩,(R u117 Z2744 117),Z3778⟩,⟨⟨(R u4 Z980 4),Z6562,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R (R (R Z7487 u64 64) u80 80) u111 111),Z1975,Z1975⟩,(R u57 Z2947 57),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1178,Z6908,Z1178,Z1178⟩,⟨(R Z2236 u111 111),(R Z7738 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3231,(R (R Z5122 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5195 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u56 Z1186 56),(R Z6916 u64 64),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2241 u111 111),Z7759,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3237⟩,⟨⟨(R u1 Z389 1),Z5947,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1455,(R Z7173 u80 80),Z1455,Z1455⟩,(R u48 Z2467 48),Z3546⟩,⟨⟨Z711,(R Z6294 u80 80),Z711,Z711⟩,⟨(R u106 Z1755 106),(R Z7385 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2752 117),Z3789⟩,⟨⟨(R u4 Z989 4),Z6586,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,Z7533,Z1986,Z1986⟩,(R u57 Z2955 57),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5370,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R Z6942 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R (R Z7831 u64 64) u111 111),Z2316,Z2316⟩,Z3317⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z6022,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1497,(R Z7194 u80 80),Z1497,Z1497⟩,Z2582,Z3594⟩,⟨⟨Z743,(R Z6342 u80 80),Z743,Z743⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z7424 u80 80),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,(R u117 Z2788 117),Z3839⟩,⟨⟨Z1076,Z6654,Z1076,Z1076⟩,⟨(R u56 Z2033 56),(R Z7626 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u121 Z3037 121),(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5617 u32 32) u96 96),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1325,(R Z7006 u111 111),Z1325,Z1325⟩,⟨(R u48 Z2362 48),(R Z7851 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3382⟩,⟨⟨(R u4 Z555 4),Z6138,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7247 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2668,Z3651⟩,⟨⟨Z869,Z6418,Z869,Z869⟩,⟨Z1924,(R Z7444 u80 80),Z1924,Z1924⟩,(R u117 Z2847 117),Z3879⟩,⟨⟨Z1118,(R Z6716 u80 80),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z7673,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3101 u122 122),(R (R Z4897 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u72 72),Z5660,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨(R u27 Z1364 27),(R Z7075 u80 80),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2412,Z3446⟩,⟨⟨Z640,(R Z6222 u111 111),Z640,Z640⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7298 u80 80),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2729 53),Z3738⟩,⟨⟨(R u27 Z935 27),(R Z6521 u111 111),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1963,(R Z7475 u80 80),Z1963,Z1963⟩,(R u57 Z2929 57),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z6853 u111 111),Z1158,Z1158⟩,⟨Z2189,(R Z7702 u111 111),Z2189,Z2189⟩,(R Z3182 u64 64),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5238 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z6924,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u48 Z2261 48),(R Z7765 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z418 65),Z5966,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1471,Z7179,Z1471,Z1471⟩,(R (R u48 Z2477 48) u64 64),Z3564⟩,⟨⟨Z715,(R Z6309 u80 80),Z715,Z715⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7395 u111 111),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u56 (R u53 Z2756 53) 56),Z3803⟩,⟨⟨(R u53 Z1032 53),Z6602,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,Z7567,Z2001,Z2001⟩,(R u57 Z3002 57),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5516 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,(R Z6968 u111 111),Z1300,Z1300⟩,⟨Z2326,(R Z7837 u111 111),Z2326,Z2326⟩,Z3331⟩,⟨⟨Z493,Z6054,Z493,Z493⟩,⟨Z1505,(R Z7200 u80 80),Z1505,Z1505⟩,Z2609,Z3601⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z6354,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u53 Z1879 53),(R Z7428 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u56 (R u53 Z2809 53) 56),Z3859⟩,⟨⟨Z1090,(R Z6670 u64 64),Z1090,Z1090⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z7637,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R Z3073 u64 64),(R (R Z4868 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u72 72) u78 78),(R (R Z5624 u32 32) u96 96),(R (R (R Z276 u66 66) u72 72) u78 78),(R (R (R Z276 u66 66) u72 72) u78 78)⟩,⟨(R Z1336 u122 122),(R Z7026 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u106 Z2391 106),Z3413⟩,⟨⟨(R u4 Z563 4),(R Z6158 u111 111),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1566 27),Z7260,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2679 56),Z3682⟩,⟨⟨(R Z888 u2 2),Z6434,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1942,(R (R Z7450 u80 80) u111 111),Z1942,Z1942⟩,(R (R u56 Z2881 56) u64 64),Z3883⟩,⟨⟨Z1125,(R Z6781 u80 80),Z1125,Z1125⟩,⟨(R u106 Z2166 106),(R Z7677 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z333 u67 67),Z5717,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R u27 Z1398 27),Z7112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2416,Z3488⟩,⟨⟨(R Z646 u78 78),Z6238,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R Z7305 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2736 53),Z3758⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6542,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1968,(R Z7479 u80 80),Z1968,Z1968⟩,(R u121 Z2939 121),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z1164,(R Z6886 u80 80),Z1164,Z1164⟩,⟨Z2198,(R Z7720 u111 111),Z2198,Z2198⟩,Z3200,(R (R Z5075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5245 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z6931 u64 64),Z1235,Z1235⟩,⟨(R u100 Z2276 100),(R Z7784 u111 111),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z427 65),Z5982,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z7184,Z1475,Z1475⟩,(R u57 (R u53 Z2518 53) 57),Z3575⟩,⟨⟨Z719,(R Z6318 u80 80),Z719,Z719⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z7405 u80 80),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u53 Z2760 53),Z3827⟩,⟨⟨(R u117 Z1053 117),(R Z6618 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2024 u111 111),Z7586,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5587 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,(R Z6979 u111 111),Z1311,Z1311⟩,⟨(R Z2344 u111 111),(R (R Z7841 u64 64) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3353⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z6078,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z7224 u111 111),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,Z2634,Z3633⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z6370,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u117 Z1905 117),(R Z7432 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53),Z3866⟩,⟨⟨Z1104,Z6682,Z1104,Z1104⟩,⟨(R u57 Z2102 57),(R Z7649 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3085,(R (R Z4878 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,(R (R Z5631 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1340 u122 122),(R Z7036 u64 64),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u48 Z2404 48),Z3420⟩,⟨⟨Z615,Z6178,Z615,Z615⟩,⟨(R u27 Z1570 27),(R Z7284 u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u100 Z2706 100),Z3719⟩,⟨⟨Z899,Z6454,Z899,Z899⟩,⟨Z1948,(R (R Z7458 u80 80) u111 111),Z1948,Z1948⟩,(R u57 Z2917 57),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z1129,(R (R Z6792 u64 64) u80 80),Z1129,Z1129⟩,⟨(R u106 Z2175 106),(R Z7682 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5738,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),Z7131,(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,Z2421,Z3496⟩,⟨⟨(R Z650 u78 78),Z6262,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1703 65),(R Z7342 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2741 117),Z3763⟩,⟨⟨(R u4 Z973 4),Z6550,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z7484 u80 80),Z1972,Z1972⟩,(R u121 Z2943 121),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z1175,Z6905,Z1175,Z1175⟩,⟨Z2225,(R Z7729 u64 64),Z2225,Z2225⟩,(R Z3209 u122 122),(R (R Z5118 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5344 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1268 121),(R Z6936 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2302,(R (R Z7795 u64 64) u111 111),Z2302,Z2302⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z436,Z6002,Z436,Z436⟩,⟨Z1485,(R Z7190 u80 80),Z1485,Z1485⟩,(R u121 (R u117 Z2551 117) 121),Z3586⟩,⟨⟨Z723,(R Z6330 u80 80),Z723,Z723⟩,⟨(R u100 (R u68 Z1857 68) 100),(R (R Z7420 u80 80) u111 111),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,(R u117 Z2784 117),Z3831⟩,⟨⟨(R u117 Z1062 117),Z6638,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2028 u111 111),(R Z7602 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3026 121),(R (R Z4841 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5603 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1317,(R Z6991 u64 64),Z1317,Z1317⟩,⟨Z2348,(R (R Z7847 u64 64) u111 111),Z2348,Z2348⟩,Z3373⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6114,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1544,(R Z7237 u64 64),Z1544,Z1544⟩,Z2661,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z6390 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R Z7439 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2843 117),Z3875⟩,⟨⟨Z1110,(R Z6702 u111 111),Z1110,Z1110⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7661,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3096,(R (R Z4892 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5644 u32 32) u96 96),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u27 Z1349 27),(R Z7053 u80 80),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u48 Z2408 48),Z3428⟩,⟨⟨(R Z622 u14 14),Z6206,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1594,(R Z7292 u64 64),Z1594,Z1594⟩,(R u53 Z2724 53),Z3732⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z6482 u111 111),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1955,(R (R Z7467 u64 64) u80 80),Z1955,Z1955⟩,(R u57 Z2922 57),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1137,Z6825,Z1137,Z1137⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7694 u111 111),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3176,Z5007⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5854,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z7160 u111 111),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u48 Z2459 48),Z3527⟩,⟨⟨Z707,Z6278,Z707,Z707⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),(R Z7359 u111 111),(R (R (R Z1736 u2 2) u36 36) u42 42),(R (R (R Z1736 u2 2) u36 36) u42 42)⟩,(R u117 Z2745 117),Z3780⟩,⟨⟨(R u4 Z982 4),Z6570,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R (R Z7488 u64 64) u80 80),Z1976,Z1976⟩,(R u57 Z2948 57),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨Z1179,Z6909,Z1179,Z1179⟩,⟨(R Z2237 u111 111),Z7754,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3232 u64 64),(R (R Z5124 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5222 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 Z1189 56),(R Z6917 u80 80),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2242,(R Z7760 u111 111),Z2242,Z2242⟩,Z3242⟩,⟨⟨(R u1 Z392 1),Z5954,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,Z7176,Z1459,Z1459⟩,(R u48 Z2469 48),Z3547⟩,⟨⟨Z712,(R Z6298 u80 80),Z712,Z712⟩,⟨Z1765,(R Z7387 u64 64),Z1765,Z1765⟩,Z2753,Z3792⟩,⟨⟨(R u4 Z990 4),(R Z6590 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,(R Z7536 u111 111),Z1995,Z1995⟩,Z2999,(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5384,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1282 u91 91),(R (R Z6943 u80 80) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2318,Z7833,Z2318,Z2318⟩,Z3319⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R Z6042 u80 80),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1498,(R Z7196 u80 80),Z1498,Z1498⟩,Z2585,Z3595⟩,⟨⟨Z745,(R (R Z6346 u64 64) u80 80),Z745,Z745⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z7425 u80 80),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u117 Z2789 117),Z3841⟩,⟨⟨Z1079,Z6658,Z1079,Z1079⟩,⟨(R u56 (R u48 Z2038 48) 56),(R (R Z7631 u64 64) u111 111),(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,(R u121 Z3039 121),(R (R Z4851 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5620 u32 32) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1326,(R Z7021 u64 64),Z1326,Z1326⟩,⟨(R u106 Z2379 106),(R (R Z7852 u64 64) u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3384⟩,⟨⟨(R u4 Z557 4),Z6142,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z7251,Z1553,Z1553⟩,(R u56 Z2671 56),Z3672⟩,⟨⟨Z882,Z6422,Z882,Z882⟩,⟨Z1935,(R Z7447 u80 80),Z1935,Z1935⟩,(R u117 Z2848 117),Z3880⟩,⟨⟨Z1119,Z6725,Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z7674,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3102 u122 122),(R (R Z4902 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z5674,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R u27 Z1367 27),(R Z7076 u80 80),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2413,Z3469⟩,⟨⟨Z641,Z6226,Z641,Z641⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7299 u80 80),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2731 53),Z3739⟩,⟨⟨(R Z940 u3 3),Z6526,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1964,(R (R Z7476 u80 80) u111 111),Z1964,Z1964⟩,(R u121 Z2936 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z1160,Z6872,Z1160,Z1160⟩,⟨Z2191,(R Z7704 u64 64),Z2191,Z2191⟩,Z3183,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5239 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z6928,(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z7767 u64 64) u111 111),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3259⟩,⟨⟨(R u65 Z421 65),(R Z5970 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,Z7180,Z1472,Z1472⟩,(R (R u48 Z2478 48) u64 64),Z3566⟩,⟨⟨Z716,(R Z6310 u80 80),Z716,Z716⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z7396 u64 64) u111 111),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u56 (R u53 Z2757 53) 56),Z3806⟩,⟨⟨(R u53 Z1036 53),Z6606,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2003,(R Z7575 u111 111),Z2003,Z2003⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5518 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z6970 u64 64),Z1302,Z1302⟩,⟨Z2328,Z7838,Z2328,Z2328⟩,Z3337⟩,⟨⟨(R u27 Z512 27),Z6058,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1507,(R (R Z7201 u64 64) u80 80),Z1507,Z1507⟩,(R Z2610 u122 122),Z3602⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z6358,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u53 Z1885 53),(R Z7429 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u56 (R u53 Z2810 53) 56),Z3860⟩,⟨⟨Z1093,(R Z6672 u64 64),Z1093,Z1093⟩,⟨Z2083,Z7641,Z2083,Z2083⟩,(R Z3074 u64 64),(R (R Z4871 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R (R Z5627 u32 32) u96 96),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R Z1337 u122 122),(R Z7031 u111 111),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R Z2398 u78 78) u112 112),Z3415⟩,⟨⟨(R u4 Z564 4),Z6162,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1567,(R Z7262 u111 111),Z1567,Z1567⟩,(R u56 Z2684 56),Z3683⟩,⟨⟨(R Z890 u2 2),(R Z6438 u111 111),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1945,(R (R Z7452 u64 64) u80 80),Z1945,Z1945⟩,(R (R u56 Z2883 56) u64 64),Z3884⟩,⟨⟨Z1126,(R Z6787 u80 80),Z1126,Z1126⟩,⟨(R u106 Z2167 106),Z7678,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5719,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1403 27),(R Z7117 u64 64),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2417,Z3489⟩,⟨⟨(R Z647 u78 78),Z6242,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z7306 u64 64) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2737 117),Z3759⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6545,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1969,(R (R Z7480 u80 80) u111 111),Z1969,Z1969⟩,(R u121 Z2940 121),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1169,Z6901,Z1169,Z1169⟩,⟨Z2200,Z7721,Z2200,Z2200⟩,(R Z3205 u122 122),(R (R Z5102 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5246 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6933 u80 80),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z7785,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3291⟩,⟨⟨(R u65 Z428 65),Z5990,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z7185 u111 111),Z1476,Z1476⟩,(R u121 (R u117 Z2538 117) 121),Z3579⟩,⟨⟨Z720,(R Z6322 u80 80),Z720,Z720⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z7409 u80 80),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,(R u53 Z2761 53),Z3828⟩,⟨⟨(R u117 Z1056 117),Z6622,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2025 u111 111),(R Z7587 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3013 57),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5593 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1313,(R Z6981 u64 64),Z1313,Z1313⟩,⟨(R Z2345 u111 111),(R Z7842 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3355⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6082,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1531,(R Z7226 u64 64),Z1531,Z1531⟩,Z2635,Z3635⟩,⟨⟨(R u1 Z814 1),Z6374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R (R Z7433 u64 64) u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2820 53),Z3868⟩,⟨⟨Z1105,(R Z6686 u64 64),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7655,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3086,(R (R Z4881 u14 14) u78 78)⟩⟩,⟨⟨⟨Z291,(R (R Z5638 u32 32) u96 96),Z291,Z291⟩,⟨(R u27 Z1343 27),Z7037,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u48 Z2405 48),Z3422⟩,⟨⟨Z619,Z6182,Z619,Z619⟩,⟨(R u27 Z1571 27),(R Z7287 u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2714 u84 84) u120 120),Z3726⟩,⟨⟨Z908,Z6462,Z908,Z908⟩,⟨Z1950,(R Z7459 u80 80),Z1950,Z1950⟩,(R u57 Z2918 57),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨Z1132,(R Z6817 u64 64),Z1132,Z1132⟩,⟨(R u106 Z2177 106),(R Z7684 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5795,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z7135,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,(R u48 Z2455 48),Z3498⟩,⟨⟨Z651,Z6266,Z651,Z651⟩,⟨Z1712,(R Z7350 u111 111),Z1712,Z1712⟩,(R u117 Z2742 117),Z3775⟩,⟨⟨(R u4 Z976 4),(R Z6557 u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R (R Z7485 u64 64) u80 80),Z1973,Z1973⟩,(R u121 Z2944 121),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1176,Z6906,Z1176,Z1176⟩,⟨Z2230,(R (R Z7731 u64 64) u111 111),Z2230,Z2230⟩,Z3211,(R (R Z5119 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36),(R (R Z5346 u32 32) u96 96),(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36),(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36)⟩,⟨(R u121 Z1270 121),(R Z6937 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2304,(R Z7820 u111 111),Z2304,Z2304⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z440,Z6006,Z440,Z440⟩,⟨Z1487,(R Z7191 u80 80),Z1487,Z1487⟩,Z2576,Z3589⟩,⟨⟨Z724,(R Z6334 u80 80),Z724,Z724⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z7421 u80 80),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u117 Z2785 117),Z3833⟩,⟨⟨(R u117 Z1064 117),(R Z6642 u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2029 u111 111),(R Z7617 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3027 121),(R (R Z4843 u14 14) u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z5605 u32 32) u96 96),Z228,Z228⟩,⟨Z1319,Z6995,Z1319,Z1319⟩,⟨(R u48 Z2350 48),(R Z7848 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3375⟩,⟨⟨(R u4 Z548 4),Z6118,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7239,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2665,Z3644⟩,⟨⟨(R u65 Z851 65),Z6394,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R (R Z7441 u80 80) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2844 117),Z3876⟩,⟨⟨Z1113,(R (R Z6706 u64 64) u111 111),Z1113,Z1113⟩,⟨(R u121 Z2121 121),Z7662,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3097,(R (R Z4893 u14 14) u78 78)⟩⟩,⟨⟨⟨Z321,(R (R Z5645 u32 32) u96 96),Z321,Z321⟩,⟨(R u27 Z1358 27),(R Z7070 u80 80),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u48 Z2409 48),Z3430⟩,⟨⟨(R Z623 u14 14),Z6210,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1595,(R Z7295 u80 80),Z1595,Z1595⟩,(R u53 Z2725 53),Z3733⟩,⟨⟨(R Z915 u66 66),Z6486,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1957,(R Z7468 u80 80),Z1957,Z1957⟩,(R u57 Z2926 57),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1146,Z6833,Z1146,Z1146⟩,⟨(R (R u106 Z2186 106) u122 122),Z7695,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3179 u64 64),Z5009⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5855,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,Z7161,Z1447,Z1447⟩,(R u48 Z2461 48),Z3531⟩,⟨⟨Z708,(R Z6282 u111 111),Z708,Z708⟩,⟨(R (R (R Z1738 u2 2) u36 36) u42 42),Z7364,(R (R (R Z1738 u2 2) u36 36) u42 42),(R (R (R Z1738 u2 2) u36 36) u42 42)⟩,(R u117 Z2747 117),Z3784⟩,⟨⟨(R u4 Z984 4),Z6574,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,Z7495,Z1977,Z1977⟩,(R u57 Z2950 57),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1180,Z6913,Z1180,Z1180⟩,⟨(R Z2238 u111 111),Z7755,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3233 u64 64),(R (R Z5125 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5235 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u56 Z1192 56),Z6920,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u48 Z2248 48),(R Z7762 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3244⟩,⟨⟨(R u1 Z398 1),Z5958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1469,Z7177,Z1469,Z1469⟩,(R u48 Z2472 48),Z3548⟩,⟨⟨Z713,(R Z6302 u80 80),Z713,Z713⟩,⟨Z1782,(R Z7389 u111 111),Z1782,Z1782⟩,(R u56 (R u53 Z2754 53) 56),Z3794⟩,⟨⟨Z1023,(R Z6592 u111 111),Z1023,Z1023⟩,⟨Z1998,Z7555,Z1998,Z1998⟩,(R u57 Z3000 57),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5512 u32 32) u96 96),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1288,(R Z6944 u80 80),Z1288,Z1288⟩,⟨Z2319,(R Z7834 u111 111),Z2319,Z2319⟩,Z3323⟩,⟨⟨(R u106 Z476 106),Z6046,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1499,(R Z7198 u80 80),Z1499,Z1499⟩,(R Z2607 u122 122),Z3596⟩,⟨⟨Z748,(R (R Z6348 u64 64) u80 80),Z748,Z748⟩,⟨Z1871,(R Z7426 u80 80),Z1871,Z1871⟩,(R u56 (R u53 Z2807 53) 56),Z3854⟩,⟨⟨Z1087,(R Z6662 u111 111),Z1087,Z1087⟩,⟨(R u56 (R u48 Z2044 48) 56),(R Z7632 u64 64),(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,Z3052,(R (R Z4856 u14 14) u78 78)⟩⟩,⟨⟨⟨Z264,(R (R Z5622 u32 32) u96 96),Z264,Z264⟩,⟨Z1328,Z7023,Z1328,Z1328⟩,(R u106 Z2380 106),Z3385⟩,⟨⟨(R u4 Z560 4),Z6146,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1564 27),(R Z7254 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u56 Z2673 56),Z3675⟩,⟨⟨(R Z885 u2 2),Z6426,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1937,(R Z7448 u80 80),Z1937,Z1937⟩,(R u56 Z2878 56),Z3881⟩,⟨⟨Z1123,(R Z6733 u80 80),Z1123,Z1123⟩,⟨(R u106 Z2163 106),(R Z7675 u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3104 u122 122),(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),Z5675,(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨Z1394,(R Z7080 u80 80),Z1394,Z1394⟩,Z2414,Z3470⟩,⟨⟨Z644,(R Z6234 u80 80),Z644,Z644⟩,⟨(R Z1603 u96 96),(R Z7303 u80 80),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2732 53),Z3741⟩,⟨⟨Z956,(R Z6530 u64 64),Z956,Z956⟩,⟨Z1965,(R Z7477 u80 80),Z1965,Z1965⟩,(R u121 Z2937 121),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨Z1161,(R Z6873 u64 64),Z1161,Z1161⟩,⟨Z2194,(R Z7715 u111 111),Z2194,Z2194⟩,Z3198,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5242 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R Z6929 u111 111),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z7779 u111 111),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z422 65),Z5974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,Z7181,Z1473,Z1473⟩,Z2507,Z3568⟩,⟨⟨Z717,(R Z6314 u80 80),Z717,Z717⟩,⟨Z1802,(R Z7397 u64 64),Z1802,Z1802⟩,(R u53 Z2758 53),Z3823⟩,⟨⟨(R u53 Z1038 53),Z6610,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,Z7576,Z2009,Z2009⟩,(R u57 Z3010 57),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5520 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,Z6973,Z1305,Z1305⟩,⟨Z2330,(R Z7839 u64 64),Z2330,Z2330⟩,Z3341⟩,⟨⟨(R Z515 u3 3),Z6070,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1509,Z7218,Z1509,Z1509⟩,(R Z2611 u122 122),Z3613⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z6362,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u117 Z1900 117),(R Z7430 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2817 53),Z3861⟩,⟨⟨Z1098,Z6674,Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z7646,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3075 u64 64),(R (R Z4873 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5629 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R Z1338 u122 122),(R Z7034 u111 111),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u48 Z2402 48),Z3417⟩,⟨⟨(R u4 Z566 4),Z6170,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,(R Z7280 u111 111),Z1568,Z1568⟩,(R Z2690 u36 36),Z3684⟩,⟨⟨Z895,Z6442,Z895,Z895⟩,⟨Z1946,(R Z7455 u80 80),Z1946,Z1946⟩,(R u57 Z2914 57),Z3885⟩,⟨⟨Z1127,(R (R Z6790 u80 80) u111 111),Z1127,Z1127⟩,⟨(R u106 Z2169 106),(R Z7679 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5724,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1404 27),Z7122,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2418,Z3493⟩,⟨⟨(R Z648 u78 78),Z6258,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u65 Z1692 65),Z7332,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2738 117),Z3761⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6546,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1970,(R (R Z7482 u64 64) u80 80),Z1970,Z1970⟩,(R u121 Z2941 121),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1172,(R Z6902 u80 80),Z1172,Z1172⟩,⟨Z2207,(R Z7722 u64 64),Z2207,Z2207⟩,(R Z3206 u122 122),(R (R Z5115 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5263,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u57 Z1242 57),(R Z6934 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7788 u111 111),Z2295,Z2295⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u65 Z430 65),Z5994,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,Z7186,Z1479,Z1479⟩,(R u121 (R u117 Z2544 117) 121),Z3583⟩,⟨⟨Z721,(R Z6325 u80 80),Z721,Z721⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z7411 u80 80),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u53 Z2762 53),Z3829⟩,⟨⟨(R u117 Z1058 117),(R Z6626 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2026,Z7599,Z2026,Z2026⟩,(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5599 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1315,Z6983,Z1315,Z1315⟩,⟨Z2346,(R Z7843 u111 111),Z2346,Z2346⟩,Z3357⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z6094,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1533,Z7232,Z1533,Z1533⟩,Z2639,Z3639⟩,⟨⟨(R u65 Z840 65),Z6378,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),(R Z7435 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2821 53),Z3873⟩,⟨⟨Z1107,(R Z6690 u111 111),Z1107,Z1107⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7656,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3087,(R (R Z4882 u14 14) u78 78)⟩⟩,⟨⟨⟨Z301,(R (R Z5640 u32 32) u96 96),Z301,Z301⟩,⟨(R u27 Z1346 27),(R Z7038 u80 80),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u48 Z2406 48),Z3424⟩,⟨⟨(R Z620 u14 14),Z6185,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u27 Z1572 27),(R Z7290 u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u53 Z2721 53),Z3729⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z6470,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1952,(R Z7462 u80 80),Z1952,Z1952⟩,(R u57 Z2920 57),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1134,Z6821,Z1134,Z1134⟩,⟨(R u106 Z2180 106),(R (R Z7686 u64 64) u111 111),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3149 117) 121),Z4991⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5802,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z7139,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,(R u48 Z2456 48),Z3500⟩,⟨⟨Z705,Z6270,Z705,Z705⟩,⟨Z1718,(R Z7352 u64 64),Z1718,Z1718⟩,(R u117 Z2743 117),Z3776⟩,⟨⟨(R u4 Z978 4),(R Z6558 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R (R Z7486 u80 80) u111 111),Z1974,Z1974⟩,(R (R u121 Z2945 121) u122 122),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1177,Z6907,Z1177,Z1177⟩,⟨Z2235,(R Z7732 u64 64),Z2235,Z2235⟩,Z3230,(R (R Z5121 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z175,(R (R Z5349 u32 32) u96 96),Z175,Z175⟩,⟨(R u121 Z1271 121),(R Z6938 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,(R Z7822 u64 64),Z2308,Z2308⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6010,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1495,(R Z7192 u80 80),Z1495,Z1495⟩,Z2580,Z3591⟩,⟨⟨Z725,(R (R Z6338 u80 80) u111 111),Z725,Z725⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z7422 u64 64) u80 80),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u117 Z2786 117),Z3835⟩,⟨⟨(R u117 Z1067 117),Z6646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7620 u111 111),Z2030,Z2030⟩,(R u121 Z3028 121),(R (R Z4844 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5606 u32 32) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1320,(R Z6998 u111 111),Z1320,Z1320⟩,⟨(R u48 Z2351 48),(R Z7849 u111 111),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3376⟩,⟨⟨(R u4 Z551 4),Z6126,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7242,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2666,Z3647⟩,⟨⟨Z859,Z6410,Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z7442 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2845 117),Z3877⟩,⟨⟨Z1114,(R (R Z6708 u64 64) u111 111),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z7663,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3099 u122 122),(R (R Z4895 u14 14) u78 78)⟩⟩,⟨⟨⟨Z322,(R (R Z5650 u32 32) u96 96),Z322,Z322⟩,⟨(R u27 Z1362 27),(R Z7071 u80 80),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u48 Z2410 48),Z3441⟩,⟨⟨Z638,Z6214,Z638,Z638⟩,⟨Z1599,(R Z7296 u80 80),Z1599,Z1599⟩,(R u53 Z2726 53),Z3735⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z6494,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1959,(R Z7472 u80 80),Z1959,Z1959⟩,(R u57 Z2927 57),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z1151,(R Z6838 u64 64),Z1151,Z1151⟩,⟨(R (R u106 Z2187 106) u122 122),Z7699,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R Z3180 u64 64),Z5010⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5860,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1449,(R Z7162 u64 64),Z1449,Z1449⟩,(R u48 Z2463 48),Z3536⟩,⟨⟨Z709,(R Z6284 u111 111),Z709,Z709⟩,⟨(R u106 Z1743 106),(R Z7367 u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2748 117),Z3786⟩,⟨⟨(R u4 Z986 4),Z6578,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,Z7516,Z1982,Z1982⟩,(R u57 Z2951 57),(R (R Z4796 u14 14) u78 78)⟩,⟨⟨Z1181,(R Z6914 u111 111),Z1181,Z1181⟩,⟨Z2239,(R Z7756 u111 111),Z2239,Z2239⟩,(R Z3234 u64 64),(R (R Z5126 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21225 ok21225)
