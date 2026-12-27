import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 963883575726948380) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1117010363385856086) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 1153025967607234572) (lf 1941733) (lf 1941733))) (node (node (lf 1646761) (lf 136348502523932) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 7600977388355065577518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836819) (lf 9372063008604333998182) (lf 14832836819) (lf 14832836819)) (node (lf 2089207) (lf 8191345242015231868948) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1144026464464650316) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 9371873833230728282170) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961242) (lf 1022431474957811738) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304291885304) (lf 999902482107449404) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14966595739) (lf 126451354222599) (lf 14966595739) (lf 14966595739)) (node (lf 98530627489893313900199942) (lf 136347495825472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022439174357893188) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 8191291218610912624696) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 1400971) (lf 1144031961552699420) (lf 1400971) (lf 1400971)) (node (lf 43435743043599) (lf 1135024762163953750) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 972865489972428814) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 1026916381478387758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 9298122879135705120814) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 1022425976460066828) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 8560226081394077073430) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777027746147745798) (lf 1144027563976278094) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 102262098362426) (lf 1564735) (lf 1564735)) (node (lf 16913244364) (lf 124809066578008) (lf 16913244364) (lf 16913244364)) (node (lf 3227913) (lf 990910676015480920) (lf 3227913) (lf 3227913))) (node (node (lf 14966841487) (lf 1144052852743716988) (lf 14966841487) (lf 14966841487)) (node (lf 5436416071) (lf 8486466156383682871372) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 1044959922079203408) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 8560289152679581302844) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 15906250893) (lf 1117018059967332380) (lf 15906250893) (lf 15906250893)) (node (lf 122609439662223) (lf 138546787516506) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 8191291195521168441358) (lf 958547) (lf 958547))) (node (node (lf 9961593105863934074886) (lf 102263641817146) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16577405079) (lf 9371972905825460846638) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 1022431474152505358) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 7010609509406131847194) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 125353251864666) (lf 10805780631) (lf 10805780631)) (node (lf 35738356260913) (lf 963882476215304256) (lf 35738356260913) (lf 35738356260913)) (node (lf 17114587343) (lf 1022425978204897318) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 8117360117232259432486) (lf 3195157) (lf 3195157))) (node (node (lf 1315106069458231300) (lf 918836583665713180) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 14564335817) (lf 1144026463994773580) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 140754334498910) (lf 909421) (lf 909421)) (node (lf 3408207) (lf 8191291226307494019142) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598041) (lf 9060220956) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 7896044228741662457902) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 1135043453861691488) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 936836693356052500) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 126452763508800) (lf 9731956877) (lf 9731956877)) (node (lf 1515689) (lf 1116994970222854202) (lf 1515689) (lf 1515689)) (node (lf 53332287348761) (lf 124805308399638) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544365527102) (lf 936839992696242214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15944730714125) (lf 136348502524000) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 6443188288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 140754334122032) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 8191210149419573297200) (lf 3178789) (lf 3178789))) (node (node (lf 127005338427555) (lf 125351036977180) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140421) (lf 1035941170838765646) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 846764700271607820) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 1153043564893814872) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 1035941170838618140) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 1035945568885276758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153035863212032012) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 7896134300734210031662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832787605) (lf 9372081032898448162936) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 828750302433181718) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 113258758094926) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261210) (lf 8486466146488078221370) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 1022439171539320858) (lf 1810525) (lf 1810525)) (node (lf 17249059064) (lf 990896382364319806) (lf 17249059064) (lf 17249059064))) (node (node (lf 12819112079) (lf 1144040758250029158) (lf 12819112079) (lf 12819112079)) (node (lf 127007486189767) (lf 1144050653250650176) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1022431477910601798) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326265) (lf 1153042463234687032) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 7516930076) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 9372081014206750490710) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 8117315068041846112270) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797105876965343236) (lf 1116988373152940039) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416491669) (lf 95665028546606) (lf 12416491669) (lf 12416491669)) (node (lf 47834326425623) (lf 1022439170599796748) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531562716496056) (lf 1153043560464629782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429659287) (lf 117654187327493) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 8486529196882861523002) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 17181728928) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 999920074293493852) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619568782) (lf 918829986595848220) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286981) (lf 9371909871923351961676) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 140754334384208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 8191291221909447508030) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 15906349197) (lf 1117019159478976540) (lf 15906349197) (lf 15906349197)) (node (lf 8781587041621250719886) (lf 1035953265466703968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 1153042460416114702) (lf 974899) (lf 974899))) (node (node (lf 11745222795) (lf 1026922978682372154) (lf 11745222795) (lf 11745222795)) (node (lf 16577257623) (lf 9371981913024715604014) (lf 16577257623) (lf 16577257623)) (node (lf 135804653068487) (lf 140752723230734) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224653533) (lf 1153024869035114522) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416393365) (lf 136347495645191) (lf 12416393365) (lf 12416393365)) (node (lf 1441187619047702584) (lf 112157702848576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332690018385) (lf 140752723427366) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 1153025969352065062) (lf 3162391) (lf 3162391))) (node (node (lf 1384613) (lf 102261024309276) (lf 1384613) (lf 1384613)) (node (lf 1663051) (lf 8486466157483194499150) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 1153042464174211142) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 8486340039101441851438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 9150621013826612281444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 140748226986004) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 138547391594560) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 7896125300132025040954) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 1022424877619511318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358887647) (lf 936845490254381104) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129237069837) (lf 139646903238752) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940561512800755716) (lf 126450683084864) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280612) (lf 1022439173821022268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 8117450194722365145136) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 138546787123228) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1144027563506270286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 999887087602483212) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 1153049062854688862) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1144027563506122780) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1144031961552781398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1153043559793541132) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 837765197262700590) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446959) (lf 8486430111093989425198) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564237461) (lf 1022401787203895308) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466033208) (lf 140748227002390) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1243006692703223812) (lf 1035941172919189582) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738222026781) (lf 9371909862027747311674) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605901) (lf 124805711134758) (lf 68725718605901) (lf 68725718605901)) (node (lf 3252619) (lf 972886381901316166) (lf 3252619) (lf 3252619))) (node (node (lf 12819062935) (lf 136348502524016) (lf 12819062935) (lf 12819062935)) (node (lf 127008023109831) (lf 927853679867445324) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 1044959921408114758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 8560145037491505184828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 125351037239324) (lf 11879669901) (lf 11879669901)) (node (lf 131405666967751) (lf 136347495694426) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 8560081961807954444302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472331) (lf 102263507386426) (lf 13758472331) (lf 13758472331)) (node (lf 12617973908) (lf 1035923578652721198) (lf 12617973908) (lf 12617973908)) (node (lf 103367511432038939215052822) (lf 1022398488803180558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007707) (lf 936836693758705690) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 1026938371710943318) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9298194943326812946490) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 1022418281489170468) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 140753058922600) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 95663954444316) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1144026463994593356) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 140752723837016) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260743) (lf 8560289153779092930622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000844) (lf 138546787516444) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1712209) (lf 1144039658134208608) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153003977911222292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842263877932630150) (lf 1116994971229945914) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252279607446) (lf 9298276001523035996206) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061571270) (lf 1130511268542185492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606910140) (lf 1153035864151556122) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14564139161) (lf 139647037456474) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 113257214492736) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 936845486160740400) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 1153042462026727462) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 1116994970222805020) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 9371909873022863589454) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 6936642381429482881036) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 8191327260602071187536) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 125351036682245) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 9371783754641110941742) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912656949392) (lf 1135032458745348196) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 7010609506107596963860) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 963882479369502796) (lf 14027071633) (lf 14027071633)) (node (lf 34638710399019) (lf 918836586081779770) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564384921) (lf 1022438071759241238) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 140749300826160) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 51131384569877) (lf 1035953267681312868) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758963909) (lf 139646433230912) (lf 13758963909) (lf 13758963909)) (node (lf 1062977070778040484) (lf 1022438074443595838) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260711) (lf 7969930285327948841008) (lf 3260711) (lf 3260711))) (node (node (lf 7046766631) (lf 112156226453532) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 9371981930616901648462) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1035945568885194780) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784587) (lf 1035945569556414550) (lf 52232238784587) (lf 52232238784587)) (node (lf 8523735119) (lf 8191029986742780477454) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 963865986695086126) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333628944) (lf 963865983809404974) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 118761350267028) (lf 1022413881831981068) (lf 118761350267028) (lf 118761350267028)) (node (lf 136905775325369) (lf 8191246163922941165590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220755) (lf 1117005966212005966) (lf 1220755) (lf 1220755)) (node (lf 1548475) (lf 1135009369000984634) (lf 1548475) (lf 1548475)) (node (lf 53332555702301) (lf 124807321747518) (lf 53332555702301) (lf 53332555702301)) (node (lf 3547567) (lf 990906277968969808) (lf 3547567) (lf 3547567))) (node (node (lf 14966841499) (lf 139647037456496) (lf 14966841499) (lf 14966841499)) (node (lf 8486466157489772093574) (lf 9371873843126332932172) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 1022438075651555408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 8191291220809935880252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 138546787385372) (lf 12685025445) (lf 12685025445)) (node (lf 131405666967695) (lf 1144039658134208602) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 8117423154432903200782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43433863553039) (lf 927843786880041018) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819308695) (lf 1144009971320225838) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881991) (lf 1022408384407977998) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 140748227035162) (lf 2056379) (lf 2056379))) (node (node (lf 3825410069) (lf 1135024762768031830) (lf 3825410069) (lf 3825410069)) (node (lf 17114325167) (lf 1144016568390123578) (lf 17114325167) (lf 17114325167)) (node (lf 12913153249393756520526) (lf 140752723410980) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260687) (lf 1153035864822644772) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 1116988373152940060) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1144026463994642508) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 140752723869788) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 1153035866970128452) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598023) (lf 3539327) (lf 598023) (lf 598023)) (node (lf 34637904994347) (lf 1144052852273938460) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434513) (lf 1144040757645852768) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 1153006176934510612) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 66524816023577) (lf 963872580610555962) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061472918) (lf 1022439171136667668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975096895) (lf 1153043560733065242) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10404368996933625331722) (lf 126452897726560) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13624713411) (lf 117655261069376) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1022439173015715888) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 8191201142220318539824) (lf 3277083) (lf 3277083))) (node (node (lf 10847144907794660253702) (lf 113254932676636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893197963) (lf 113257214591054) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 6936669403027247153164) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 8560289163674697580624) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384593) (lf 8926396444) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 1026916379263500334) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 1117019159479058534) (lf 1728707) (lf 1728707)) (node (lf 16712130775) (lf 1153025968144105492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 7896134307331279798330) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 124805308432410) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 140749837697080) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663780156267462668) (lf 1135032459349426276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 1144039658134208576) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 1153042462697816112) (lf 3457327) (lf 3457327))) (node (node (lf 3825606697) (lf 112157702848540) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 117654187360342) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 7010609501709550452748) (lf 7315693645) (lf 7315693645)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 12416524455) (lf 113255738097692) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 1135024762163773526) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 8191237151226128269324) (lf 16980484301) (lf 16980484301))) (node (node (lf 7379454317793767374980) (lf 138547391594524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 7896125293534955274286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 1135043453861691504) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 1153042460818767892) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 963883578881130574) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 963872580879171642) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 1022435873004388378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304291885304) (lf 140750106132540) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10805764239) (lf 1117019160351539302) (lf 10805764239) (lf 10805764239)) (node (lf 98531217785703672605851654) (lf 138546787516480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1044959921273897028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227961) (lf 8560226100085774745656) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 6443188252) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 1144031961552912470) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 990879888481943566) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1035923580733145134) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 9371909855430677545006) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 1022431474018287628) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315186392) (lf 1153035863883120662) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1252047977019793414) (lf 1144027564110495822) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 35738356244527) (lf 1116994970223116346) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 124809335013468) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 999917875270238296) (lf 3260681) (lf 3260681))) (node (node (lf 855771900466610318) (lf 1144052852877934716) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286983) (lf 963882477960216652) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 140751447810128) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 1153043563014766652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 12684927117) (lf 1135032458745249820) (lf 12684927117) (lf 12684927117)) (node (lf 131406606491791) (lf 139646433362010) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 1153035863346249742) (lf 958515) (lf 958515))) (node (node (lf 9961593105863866925062) (lf 102263507648570) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12819161239) (lf 1035923579323858990) (lf 12819161239) (lf 12819161239)) (node (lf 135804250415255) (lf 1022438071222370318) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675216444) (lf 7674692296060883664922) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416393367) (lf 8926396506) (lf 12416393367) (lf 12416393367)) (node (lf 35738356228145) (lf 112156226453568) (lf 35738356228145) (lf 35738356228145)) (node (lf 139652943757518) (lf 1022431475763118118) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925))) (node (node (lf 1351843) (lf 927843783054671900) (lf 1351843) (lf 1351843)) (node (lf 15638077641) (lf 963883575995449422) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 140753059471464) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 1153035867104346182) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598057) (lf 112159246352412) (lf 598057) (lf 598057)) (node (lf 25841409253391) (lf 837765194242801710) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461164236816) (lf 1144050653250650208) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131109) (lf 972865490375082004) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 7516717061) (lf 10805715087) (lf 10805715087)) (node (lf 1515673) (lf 1135009369000771642) (lf 1515673) (lf 1515673)) (node (lf 12691900407449987498056) (lf 1022407285433204758) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 115457101795695841518534718) (lf 972868789715271718) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537051025429) (lf 138547391594592) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 7516930112) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8560145030894435418160) (lf 3195173) (lf 3195173))) (node (node (lf 15503515811) (lf 126450682822684) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 113257214640206) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 936836692819181580) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 1153049062452035672) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 113257214492700) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 117655261151318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 1153040261258608652) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 139646432673799) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959233624260750) (lf 927837186790375470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 1022395190134030348) (lf 14161584277) (lf 14161584277)) (node (lf 66527500640313) (lf 891800697216483350) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 945840594210685075) (lf 113258623926350) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1126003273486385306) (lf 963872582355566650) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332555817037) (lf 140752723329050) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249042680) (lf 140750240350270) (lf 17249042680) (lf 17249042680))) (node (node (lf 14966595727) (lf 136347495825413) (lf 14966595727) (lf 14966595727)) (node (lf 127008023060679) (lf 1144052852273938496) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 8560289150480558047288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 136347495645212) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 125351037239386) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712428351662) (lf 1153012773601722382) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887797112474035109892) (lf 1135002772535476270) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12684927125) (lf 1116988373153300526) (lf 12684927125) (lf 12684927125)) (node (lf 52232641372183) (lf 1044959917515800588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058409375531192) (lf 1153049058022850582) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1237139) (lf 117656670437462) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 1026922977138868282) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 17181925536) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 140752253616220) (lf 3195149) (lf 3195149))) (node (node (lf 999903581619536014) (lf 927837185984806940) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047028805) (lf 112156629221452) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 1022438076188426328) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342661) (lf 8560226103384309628990) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 846773498378748044) (lf 1135033558256893980) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8781650092566125297806) (lf 125351842578528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 1153043559927758862) (lf 811091) (lf 811091))) (node (node (lf 13892706443) (lf 102263507779642) (lf 13892706443) (lf 13892706443)) (node (lf 104465954029718) (lf 1116988373153480750) (lf 104465954029718) (lf 104465954029718)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653501) (lf 1153025968546758682) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877013) (lf 138547391594586) (lf 14563877013) (lf 14563877013)) (node (lf 1441187619047702576) (lf 1135019264605519936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332555800657) (lf 1022418282294476848) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211543) (lf 8117504232420335550502) (lf 3211543) (lf 3211543))) (node (node (lf 15369314469) (lf 1026922976333217820) (lf 15369314469) (lf 15369314469)) (node (lf 5302231115) (lf 963883577471844430) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1152999579327774732) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 1153043563685855302) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 8926216220) (lf 1384583) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 837765195719196718) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 941365585509941392) (lf 9298194966416557129828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 7010555462912068419604) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 139646903238720) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 918836584605384762) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987383320) (lf 1022425977131155478) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304358887615) (lf 972874287273410608) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51131384569883) (lf 139646433230855) (lf 51131384569883) (lf 51131384569883)) (node (lf 13758931139) (lf 7516979264) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076771388835266596) (lf 1044959920737026108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 1153029268558086192) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 139646432968732) (lf 2751782949) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 1026933972255146062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1663147) (lf 140748226920460) (lf 1663147) (lf 1663147)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 117653784674332) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 1153049057351761932) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 95666437619758) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 927837188266770478) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832672917) (lf 124805308317708) (lf 14832672917) (lf 14832672917)) (node (lf 141303956300009) (lf 1153018271696814102) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1243008891927830532) (lf 1035941173053407310) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723839311931) (lf 102261024571450) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398229021) (lf 124806382223408) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 999907979665588294) (lf 3326211) (lf 3326211))) (node (node (lf 14966546583) (lf 138547391594608) (lf 14966546583) (lf 14966546583)) (node (lf 7896134315035445444742) (lf 8412643151291691417676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 140752723689542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 1153029269363392572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 12684976293) (lf 126450683084828) (lf 12684976293) (lf 12684976293)) (node (lf 114912858267791) (lf 138546787385434) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 1153018271159943182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 102263641604154) (lf 13758505101) (lf 13758505101)) (node (lf 12349374612) (lf 95665028595758) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 990879889287249946) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 1035945570965700694) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866543) (lf 9371981919621785370682) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1022424878559035428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 8117360116132747804708) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1026916379263352860) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 112157703012428) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 140754334449752) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 1153043563148984382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 139271) (lf 3441023) (lf 139271) (lf 139271)) (node (lf 1062952877562298508) (lf 139646433361948) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 53331750412365) (lf 126451354222688) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056439) (lf 720660612706942996) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 1187857) (lf 1187857)) (node (lf 135252682260630) (lf 9372062977818008420398) (lf 135252682260630) (lf 135252682260630)) (node (lf 8191327264458147414166) (lf 1022425976996937748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606779068) (lf 8191345245313766752282) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 125353251864672) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1144027563506122816) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 1022431476434206768) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 8117396151526836600880) (lf 3326231) (lf 3326231))) (node (node (lf 10846892702916925472774) (lf 1135009369000722460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 113256140849230) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 8191020978444014092300) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 1153040265822011472) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384581) (lf 125353251864604) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 918829986595995694) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1144039658134306916) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7674692292762348781588) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 112159112249420) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399003) (lf 9150503897146556252218) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 1022439171270885398) (lf 136903762043081) (lf 136903762043081)) (node (lf 140203773386943) (lf 936849888300892216) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569869) (lf 125353251962980) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369609413) (lf 1035953265466703936) (lf 15369609413) (lf 15369609413)) (node (lf 1044961022799544484) (lf 1022439173955239998) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309863) (lf 8117504237917893689392) (lf 3309863) (lf 3309863))) (node (node (lf 3288670245) (lf 112156629106716) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 1117005965339525198) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389533805) (lf 8117360102938608271372) (lf 8389533805) (lf 8389533805)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 1433771) (lf 117655261069340) (lf 1433771) (lf 1433771)) (node (lf 52232238784583) (lf 9150621006130030886998) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 1153003977508569102) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 963865986829303854) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 963865984212058158) (lf 11879702697) (lf 11879702697)) (node (lf 120960373522580) (lf 1022418279878557708) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956185305) (lf 1153030366324899862) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253525) (lf 1117005966346223694) (lf 1253525) (lf 1253525)) (node (lf 16980091067) (lf 1144016568389943354) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 124807724400708) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 999913477223727184) (lf 3383707) (lf 3383707))) (node (node (lf 12819030159) (lf 1135043454465704056) (lf 12819030159) (lf 12819030159)) (node (lf 8486466157489704943750) (lf 963882476483821644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 990906275485941840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 1153035866433257532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 139646433230876) (lf 11879620749) (lf 11879620749)) (node (lf 122609439695047) (lf 126451354222682) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312604388730732592) (lf 1153025967741452302) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 963872583764852794) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16577454265) (lf 8486529190285791756334) (lf 16577454265) (lf 16577454265)) (node (lf 135804653084887) (lf 1022413881966198798) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 7010555466210603302938) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 2089151) (lf 9298276008120105762874) (lf 2089151) (lf 2089151)) (node (lf 140202699579599) (lf 140754334023716) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293455) (lf 1153040262869221412) (lf 3293455) (lf 3293455))) (node (node (lf 1315073083908046852) (lf 1135002771930857500) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14027399365) (lf 1035940071998275660) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 140754334482524) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 8191345268403510935620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 95666437472284) (lf 204817) (lf 204817)) (node (lf 26941189349391) (lf 837765192497971246) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192781) (lf 136347495825504) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 792721505279934484) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 117656670355520) (lf 3288473613) (lf 3288473613)) (node (lf 1405158271937216536) (lf 102261024358458) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 9076798001593970114710) (lf 1044959918052671508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529118) (lf 1153049058291286042) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 8926396512) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 1117010363385823296) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1044959919931719728) (lf 1876195) (lf 1876195)) (node (lf 3375389) (lf 1153024870511509552) (lf 3375389) (lf 3375389))) (node (node (lf 11745435815) (lf 117653516058652) (lf 11745435815) (lf 11745435815)) (node (lf 927853687049044106) (lf 1117005965339344974) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958115) (lf 8191048000041778364428) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 1153043564356943952) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646737) (lf 9060614172) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 95665028333614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1135033558256975974) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 8191291198819703324692) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 112159112429644) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 927843784262795322) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 1022413882771505178) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445881521099197104318) (lf 936852087324147772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10805797015) (lf 1144039658604183652) (lf 10805797015) (lf 10805797015)) (node (lf 56630151028807) (lf 126451354222656) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 1153043562209460272) (lf 3211569) (lf 3211569))) (node (node (lf 7046832169) (lf 1117004865827602460) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1026938369496268886) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 7674692288364302270476) (lf 8389501005) (lf 8389501005)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 15637749927) (lf 113256140750876) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1144031961552732246) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072813) (lf 1153029266142167052) (lf 2072813) (lf 2072813))) (node (node (lf 1138699) (lf 138547525812252) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 918829987535618094) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352149) (lf 1144050653250650224) (lf 14564352149) (lf 14564352149)) (node (lf 2023655) (lf 1153043560330412052) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 963883579015348302) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 963872581281824826) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 1022438072027676698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304291885304) (lf 936853186835775550) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12819112087) (lf 1135033558861054054) (lf 12819112087) (lf 12819112087)) (node (lf 98531217821732469624815622) (lf 139646433361984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 140752723673156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 1153035866164822072) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 125351037190172) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 9298276023513268551766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 999887087736700942) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887580933094851559428) (lf 95666438012974) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685090981) (lf 95663954804782) (lf 12685090981) (lf 12685090981)) (node (lf 52232775720983) (lf 1022435872064864268) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 1153040261929697302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1252047976952643590) (lf 117656670388310) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 69823350956091) (lf 1135009369001033786) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 124809469231198) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 1044953871544025176) (lf 3293449) (lf 3293449))) (node (node (lf 999887088542466190) (lf 837765192095219740) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028807) (lf 9150548943038434689100) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 140752723771472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 7969930293024530235454) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 15906349221) (lf 1144039658134208540) (lf 15906349221) (lf 15906349221)) (node (lf 8781650092566125297862) (lf 1144050653250650202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 8191327224318187470862) (lf 974947) (lf 974947))) (node (node (lf 11745239183) (lf 102263641866298) (lf 11745239183) (lf 11745239183)) (node (lf 16577454247) (lf 9150620984139798331438) (lf 16577454247) (lf 16577454247)) (node (lf 122609976631495) (lf 1022439170734014478) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020088513050138345532) (lf 8117414153830718210074) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14563877015) (lf 9060614234) (lf 14563877015) (lf 14563877015)) (node (lf 35738222010417) (lf 112156629106752) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332690051161) (lf 1022438072832983078) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277077) (lf 1153018272770555942) (lf 3277077) (lf 3277077))) (node (node (lf 15369281699) (lf 963872580610506780) (lf 15369281699) (lf 15369281699)) (node (lf 15638143177) (lf 963883576398102606) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 140754334580840) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 8191327255104513048646) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770743823) (lf 837765194645454894) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858316945) (lf 1144052852273938528) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 990879888884596756) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 136348368306240) (lf 11879456911) (lf 11879456911)) (node (lf 2039993) (lf 1144016568389730362) (lf 2039993) (lf 2039993)) (node (lf 12691792317210438467608) (lf 1022408384944848918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358953183) (lf 999890387479543846) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 51129237069845) (lf 138547525812320) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953832472922519257092) (lf 138546787336256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731139018789) (lf 1022439173552586808) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 1153025970023153712) (lf 3227941) (lf 3227941))) (node (node (lf 15503581351) (lf 7516717084) (lf 15503581351) (lf 15503581351)) (node (lf 51132727140365) (lf 1117005965339394126) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 972865489838211084) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 1153043565162250332) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3506535) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 1117005965339246620) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1117010363385905238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 8191345237617185357836) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033385995) (lf 139647037456412) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 927837187193028654) (lf 1450033) (lf 1450033)) (node (lf 14832836805) (lf 1022398488668962828) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543863466164312) (lf 972865490509299734) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 113258758144078) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 9150548933142830039098) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057755) (lf 140754333941786) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 140750643003460) (lf 3162371) (lf 3162371))) (node (node (lf 14966841505) (lf 136348368306288) (lf 14966841505) (lf 14966841505)) (node (lf 118211393151171) (lf 7896134317226884448332) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 1022438074980466758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 1153043562746331192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 11879669925) (lf 138546787336220) (lf 11879669925) (lf 11879669925)) (node (lf 114912858300559) (lf 126450683084890) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 7674638246268285353998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797112474236461060) (lf 1135002772669693998) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103366442385556) (lf 1135002771931217966) (lf 103366442385556) (lf 103366442385556)) (node (lf 103367511432038939215151174) (lf 140752723214348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 792721505682587674) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 117654187327495) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1035930176393625658) (lf 1564859) (lf 1564859)) (node (lf 69825498701911) (lf 1022408385884373028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 1044957170078908510) (lf 3244301) (lf 3244301))) (node (node (lf 999903581216882830) (lf 963865983540641820) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973352521) (lf 112157702963276) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 1022439175700070488) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 1153035866567475262) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000868) (lf 1144040757645852700) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8781650092566125265038) (lf 1117018059967332448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 1153049057485979662) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 102263641997370) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252682408102) (lf 1135002771931398190) (lf 135252682408102) (lf 135252682408102)) (node (lf 135804653068439) (lf 124805308383252) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304224522429) (lf 8117504225823265783834) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416458905) (lf 138547525812314) (lf 12416458905) (lf 12416458905)) (node (lf 1441187619047669808) (lf 113256140750912) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1022424879364341808) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 8191291208715307974694) (lf 3227927) (lf 3227927))) (node (node (lf 15369314469) (lf 1035930175722176540) (lf 15369314469) (lf 15369314469)) (node (lf 6107537483) (lf 9150548944137946316878) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 720657313635139596) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 1153049061244076102) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 9060433948) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 9150422825756193669166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912791199888) (lf 9371981942711529554020) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147479) (lf 1153018271562596372) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 927853682350473292) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 918836585008037946) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 141304358756543) (lf 990888685782925360) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537050976269) (lf 139647037456480) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840311491) (lf 136347495694400) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 140752723607612) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 7674737344151785357360) (lf 3211559) (lf 3211559))) (node (node (lf 3288670247) (lf 927853678659469340) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 1035941171509903438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 7010555458514021908492) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 117654187327516) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 9150611998930776129622) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1153002877996924942) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 918829990421299246) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132681310224) (lf 9298086850338686091310) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960776290500) (lf 1022407284762116108) (lf 120960776290500) (lf 120960776290500)) (node (lf 141303956299993) (lf 1153022669743390742) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10268876947) (lf 113258624057422) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 1035930175722438714) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 124806919094328) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 140750777221190) (lf 3416479) (lf 3416479))) (node (node (lf 12819062927) (lf 138547525812336) (lf 12819062927) (lf 12819062927)) (node (lf 8486430125394151096454) (lf 9150512914241415659596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1153030368875036732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 7516979228) (lf 11476967565) (lf 11476967565)) (node (lf 131406606508239) (lf 139646433230938) (lf 131406606508239) (lf 131406606508239)) (node (lf 111225344864161882050265136) (lf 1153022669206519822) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918813498284261508) (lf 918836587491065914) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12617810068) (lf 1116988373153349678) (lf 12617810068) (lf 12617810068)) (node (lf 122610110882003) (lf 1022401787338113038) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 999887088542007322) (lf 2072827) (lf 2072827))) (node (node (lf 3825410071) (lf 117656670568534) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 1116994970223247418) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 1022425978070679588) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 1153018272636338212) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 1035923578652311580) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1117004865827766348) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425608) (lf 1022439175968505948) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342663) (lf 1153049060707205182) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 1062952877964951692) (lf 1135043453861691420) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843434573) (lf 1117019159478976608) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 1135009369739460666) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1022431474555158548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548160517701820) (lf 8560280126788628873242) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 50031738724379) (lf 125353386082400) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 117653784674368) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401323098192) (lf 1022435874480783408) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162395) (lf 8191183127821809025072) (lf 3162395) (lf 3162395))) (node (node (lf 88859811084653856798556166) (lf 1144016568389681180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1026933971449757774) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 1153002877862707212) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 8191345275000580702288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 125353386082332) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 95663551938606) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 9298276031209849946212) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 8117414150532183326740) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252850316) (lf 112159112298572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115755) (lf 9298077849736501100602) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043033) (lf 1044959918186889238) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445881521099734106334) (lf 972878685319921720) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164998020038606868) (lf 125351842578439) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412634141899923931268) (lf 125351842578496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 140752723623998) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359023) (lf 1153035865627951152) (lf 3359023) (lf 3359023))) (node (node (lf 3825541157) (lf 1026932871938015260) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1135020364117442638) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1117010363385823260) (lf 1400995) (lf 1400995)) (node (lf 44535523106831) (lf 9371981935014948159574) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 792721504877281294) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 95666437832750) (lf 11476885643) (lf 11476885643)) (node (lf 11879702673) (lf 963865985285799982) (lf 11879702673) (lf 11879702673)) (node (lf 120960776175764) (lf 1022421578413490188) (lf 120960776175764) (lf 120960776175764)) (node (lf 141303956185273) (lf 8117504223624242528278) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 1135020364721520718) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1026922976333529146) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 124807858618438) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 1044949473497514064) (lf 3178761) (lf 3178761))) (node (node (lf 14966513807) (lf 1144050653720461432) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 963882476886474828) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 999913473130086480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 1153040264479834172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 12685025421) (lf 1035953265466703900) (lf 12685025421) (lf 12685025421)) (node (lf 122609439694991) (lf 1144040757645852762) (lf 122609439694991) (lf 122609439694991)) (node (lf 974965) (lf 1153030365788028942) (lf 974965) (lf 974965))) (node (node (lf 9961593089371192508422) (lf 963872583899070522) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416508055) (lf 1026916380069101614) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022424877082640398) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329366109) (lf 1153018271965249562) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5973155865) (lf 8926265434) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 9372080998813587701818) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1022413883576811558) (lf 14967038159) (lf 14967038159)) (node (lf 3326223) (lf 1153042461892509732) (lf 3326223) (lf 3326223))) (node (node (lf 10773348921001831055364) (lf 1144009971319816220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 1117004865827897420) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129196200) (lf 1044959923018727518) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490125) (lf 1153042464039993412) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 95666571690012) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 7527109347266800336942) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 138546787516512) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 828750302298963988) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 8926265408) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058262794264) (lf 1035930175722225722) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1777753) (lf 140752723279892) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 792723705108496420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 9060614240) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 1135024762163740736) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 140749300326448) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 7674701315354766327856) (lf 3490077) (lf 3490077))) (node (node (lf 15503532199) (lf 6040322076) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 1135020364117262414) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 1153006176397639692) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 1153049061915164752) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 136348368306204) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 1116988373153087534) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 1144040757645934694) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 1153035863748902932) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1117004866700378188) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 8486430117691059191866) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 1022424877887946778) (lf 52233044189211) (lf 52233044189211)) (node (lf 9408965512754617893054) (lf 972880884343177276) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805797007) (lf 1144039658738401380) (lf 10805797007) (lf 10805797007)) (node (lf 56630687899719) (lf 1117019159478976576) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 1153049059767681072) (lf 3244337) (lf 3244337))) (node (node (lf 7046897705) (lf 1135019264605519900) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1035945568885227606) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484325) (lf 8117414146134136815628) (lf 16980484325) (lf 16980484325)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3408231) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 1026933971449659420) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 1026938369496318038) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941709) (lf 8191291194421656813580) (lf 1941709) (lf 1941709))) (node (node (lf 1006739467) (lf 139646432673797) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 918829987938271278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787653) (lf 1144052852273938544) (lf 14832787653) (lf 14832787653)) (node (lf 2023639) (lf 1153049057888632852) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 113258623877198) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261226) (lf 8412679170193105797178) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 104576584825607806998102042) (lf 1130524463084568602) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059068) (lf 972881983854805054) (lf 17249059068) (lf 17249059068))) (node (node (lf 14966595735) (lf 1144040758115811430) (lf 14966595735) (lf 14966595735)) (node (lf 118211393167559) (lf 1135043453861691456) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941383) (lf 140754334285892) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309881) (lf 1153040264211398712) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 126450683035676) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 9372062999808240975958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 140748226936846) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 1116988374025961518) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685090965) (lf 1026916379263713326) (lf 12685090965) (lf 12685090965)) (node (lf 48934106488855) (lf 1022438071088152588) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315055288) (lf 1153042460952985622) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253527) (lf 117656804606038) (lf 1253527) (lf 1253527)) (node (lf 69823350956079) (lf 1144016568389992506) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 127558583844968) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 140751985180760) (lf 3326217) (lf 3326217))) (node (node (lf 999903581619568790) (lf 95661806960668) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436416069) (lf 9298122895628379537484) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 140751448006736) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227973) (lf 8117504245614475083838) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 15906152589) (lf 126451354222620) (lf 15906152589) (lf 15906152589)) (node (lf 8191291231262545068174) (lf 1144052852273938522) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 1153040261392826382) (lf 974931) (lf 974931))) (node (node (lf 13892722831) (lf 1026922978548154426) (lf 13892722831) (lf 13892722831)) (node (lf 16577454231) (lf 9298194936729743179822) (lf 16577454231) (lf 16577454231)) (node (lf 118211661586583) (lf 1044959917650018318) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 8560136011600552755226) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780629) (lf 136348368306266) (lf 10805780629) (lf 10805780629)) (node (lf 11806208975238779568176) (lf 1026932871938015296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 53332690051153) (lf 1044959919260631078) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293461) (lf 8117423167627042734118) (lf 3293461) (lf 3293461))) (node (node (lf 15369281699) (lf 102260621656092) (lf 15369281699) (lf 15369281699)) (node (lf 8560262142083443769540) (lf 8412679181188222074958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909387) (lf 720654015100207116) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 1153040265150922822) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 117656670355484) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 8412553062806469427246) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791199944) (lf 1035953266137808996) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023543) (lf 999887088139354132) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 136347495432199) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 7600977394952135344186) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987498008) (lf 1022413882503069718) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141304358953151) (lf 140748629737510) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 33537051025421) (lf 139646433230853) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940559313576148996) (lf 139646433181760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 7674728336952530599984) (lf 3260709) (lf 3260709))) (node (node (lf 8486285992611741450374) (lf 136347495432220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 1135020364117311566) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 990879888347725836) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 1153049062720471132) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1135020364117164060) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1135024762163822678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 1153042460281896972) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 837765197128482862) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622121) (lf 8412643134799017001006) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832836757) (lf 1022399588180606988) (lf 14832836757) (lf 14832836757)) (node (lf 13872496543863466164280) (lf 999887088273571862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 1026933973664432206) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 9298122885732774887482) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 124805576917028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 936857584882286662) (lf 3195139) (lf 3195139))) (node (node (lf 10403111055) (lf 136347495825415) (lf 10403111055) (lf 10403111055)) (node (lf 127007486173379) (lf 927853679464792140) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 1022439174492110918) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 1153049060304551992) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 12685025451) (lf 139646433181724) (lf 12685025451) (lf 12685025451)) (node (lf 122609573945543) (lf 7516979290) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 8117360104038119899150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 1144009971790233646) (lf 9731940491) (lf 9731940491)) (node (lf 12617973924) (lf 1144009971320176686) (lf 12617973924) (lf 12617973924)) (node (lf 103367511432038939215151126) (lf 140754333827084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 846764701211131930) (lf 1040507) (lf 1040507))) (node (node (lf 1761431) (lf 117656804655190) (lf 1761431) (lf 1761431)) (node (lf 17114325179) (lf 9150620990736868098106) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 1022413883442593828) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 140752387833950) (lf 3260685) (lf 3260685))) (node (node (lf 10805772432) (lf 95663551791132) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 1135019264605634636) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1044959922616074328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227975) (lf 1153042463637340222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 1062946280492531852) (lf 136347495825436) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8781650092016033906830) (lf 1135032458745249888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 720658413683654676) (lf 679987) (lf 679987))) (node (node (lf 13892968591) (lf 1116994971095728186) (lf 13892968591) (lf 13892968591)) (node (lf 135252682408086) (lf 1144009971320356910) (lf 135252682408086) (lf 135252682408086)) (node (lf 135804116066455) (lf 1022424877485293588) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606910172) (lf 8191291202118238208026) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14563942553) (lf 139646903238746) (lf 14563942553) (lf 14563942553)) (node (lf 1441187618913452080) (lf 1035941170838618176) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348696) (lf 1022425978875985968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277079) (lf 1153035864956862502) (lf 3277079) (lf 3277079))) (node (node (lf 1876133) (lf 102262098051100) (lf 1876133) (lf 1876133)) (node (lf 6107553867) (lf 9298122896727891165262) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260753) (lf 8117540284307098763344) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187973) (lf 9060483100) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 9297996778346138517550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912791167120) (lf 1117018059967430756) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 1153022669609173012) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 927853682484691020) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399027) (lf 8486421110491804434490) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885015) (lf 1022435872735952918) (lf 16711885015) (lf 16711885015)) (node (lf 140204310388959) (lf 999895885037682736) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 51129237020685) (lf 1035953267547095140) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543875) (lf 138546787385408) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040516) (lf 140754334220348) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227943) (lf 1153030368069730352) (lf 3227943) (lf 3227943))) (node (node (lf 3825541159) (lf 963882476215304220) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 9298194954321929224270) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 7231916387398939181068) (lf 1941613) (lf 1941613)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 1026938369496236060) (lf 3959775267) (lf 3959775267)) (node (lf 44535523139655) (lf 9371972927815693402198) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 927837189676056622) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 9371873826633658515502) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960776290452) (lf 1022408384273760268) (lf 120960776290452) (lf 120960776290452)) (node (lf 136905775456473) (lf 1153024868766679062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268876947) (lf 113258758275150) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 102262098313274) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 124807187529788) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 972891879459455056) (lf 3514795) (lf 3514795))) (node (node (lf 14966546575) (lf 139646903238768) (lf 14966546575) (lf 14966546575)) (node (lf 8486466154191170060422) (lf 9298086866831360507980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 990906273875329104) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 7969930291925018607676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 136347495694364) (lf 12684976269) (lf 12684976269)) (node (lf 122609573945487) (lf 125351842578522) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 1153024868229808142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 918836587625283642) (lf 1171471) (lf 1171471)) (node (lf 12819308711) (lf 1135002771931267118) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748167) (lf 124805308334094) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 1044923084815794202) (lf 2089211) (lf 2089211))) (node (node (lf 5972893719) (lf 1117010364258517078) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 1135009369001164858) (lf 1564847) (lf 1564847)) (node (lf 69825364418639) (lf 1044959919126413348) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 8117396144929766834212) (lf 3244303) (lf 3244303))) (node (node (lf 1017906985415508131) (lf 95665028186140) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14564270279) (lf 1135019264605683788) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425576) (lf 1044959922884509788) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375437) (lf 8191291225207982391364) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 1433647) (lf 1144050653250650140) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1135033558256894048) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 8191048004439824875540) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 66524816023593) (lf 918836583665762362) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076770979996205891734) (lf 1022438071625023508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 1153042461221421082) (lf 2089087) (lf 2089087))) (node (node (lf 10404224881745549475850) (lf 126452763508832) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13356277955) (lf 117654187327552) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1022438073504071728) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 1153022671488221232) (lf 3244315) (lf 3244315))) (node (node (lf 10847144904496058220550) (lf 112155286831132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198019) (lf 1035941170838716494) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 720660612170072076) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 1153042464845299792) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253521) (lf 126452897726492) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 95663954591790) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 9372063007504822370404) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 1153024868632461332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1026932874152804428) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 9371864826031473524794) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 140754333909014) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106302) (lf 990893083829436472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478164998020038606860) (lf 1117018060839911524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 1117018059967332416) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 140754334236734) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 1153040263674527792) (lf 3408175) (lf 3408175))) (node (node (lf 7046766629) (lf 1035940071326973980) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1144027563506401358) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 1153022669072302092) (lf 8389501029) (lf 8389501029)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 1532075) (lf 1135024762163740700) (lf 1532075) (lf 1532075)) (node (lf 52232238784527) (lf 1117010363386036310) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 936836692953399310) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 95666437881902) (lf 13624369291) (lf 13624369291)) (node (lf 97318457376912) (lf 9150548926545760272430) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 1022424876948422668) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 8191291199919214952470) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1252013892092182534) (lf 1135020364855738446) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 2072765) (lf 1035930175722487866) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 124808529707088) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 140751448309840) (lf 3211529) (lf 3211529))) (node (node (lf 14966841495) (lf 1144050653250650119) (lf 14966841495) (lf 14966841495)) (node (lf 4899528773) (lf 8412679180088710447180) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1022439175163199568) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506497) (lf 1153042463503122492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 15906349233) (lf 125351842578460) (lf 15906349233) (lf 15906349233)) (node (lf 131406606491847) (lf 136347495825498) (lf 131406606491847) (lf 131406606491847)) (node (lf 958563) (lf 8117504219226196017166) (lf 958563) (lf 958563))) (node (node (lf 81605370723237347941498886) (lf 102263507599418) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577405095) (lf 9150611976940543574062) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1022425976594284558) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347548) (lf 1153022670011826202) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893333) (lf 9060483162) (lf 10268893333) (lf 10268893333)) (node (lf 35738356260921) (lf 927853678659469376) (lf 35738356260921) (lf 35738356260921)) (node (lf 17114587351) (lf 1022424878693253158) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 1153049058962374692) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 102258876825628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012101) (lf 1135019264605814860) (lf 15638012101) (lf 15638012101)) (node (lf 1117020815994978472) (lf 140752723886174) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359055) (lf 1153049061109858372) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598033) (lf 102263641554972) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 7600896323561772761134) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 139646433362016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 137455464104146) (lf 846764700808478740) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 5436219409) (lf 125353251864640) (lf 5436219409) (lf 5436219409)) (node (lf 11511308769138242289688) (lf 102262098100282) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 66526963769431) (lf 140754333892628) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902398014) (lf 140748495519780) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102264984453258) (lf 136348368306272) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161633475) (lf 1144031961552699456) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 140752723509296) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 8117423173124600873008) (lf 3522845) (lf 3522845))) (node (node (lf 11745419427) (lf 6442975260) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 1144027563506221134) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 792721504743063564) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 1153042465382170712) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 136347495137287) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 1135002771931004974) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9298276032309361573990) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 1153040261795479572) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 927843785336537146) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 1022425977399590938) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304359002361) (lf 990895282852692028) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12819112091) (lf 126451354222597) (lf 12819112091) (lf 12819112091)) (node (lf 56630687948871) (lf 1144040757645852736) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022438074846249028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 8117504242315940200504) (lf 3309873) (lf 3309873))) (node (node (lf 11342766245) (lf 1144026463994478620) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 117655261102166) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1153024868095590412) (lf 15906676941) (lf 15906676941)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p35326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13bc26a47eb8ce214cc23a85010fd61ff43c8885705fe172437150678c3619c4833510985fe4424283510d83e606ea885c35d06ae1252884c7930f461fb2883c6b70cfa187c37b500ba0161f8a3eac8370fa91f1e3fe87c6a20b03cc041502d8d660554289902ca2071e8c3c9480b904e202a426c84d0f161b7635786dd0c920bea880d025107d43fe319828d050543f62ea85d106763faa87dc4750a4a13fa87cc8430fe943de41f87bf909e1efa836c55920d943d633786130db542561bf857a8ff71fec84a50f38b2e18ca3aac83b0ea943c639180648f0720bc3c150ef841616f23c3c7ef0f0d43b623a84aea1d71c6c36d50e98c1a1b6a40bc8170b9d439e33f86f4a1cb1ab433886de8e2b1c54420506588aa18da38dc5150d622134428871b0e2a20fc3f290650b861b12840c6b1079a17ec84050e38e3620fc36050e1844a17b286fc3d30bd94376067844aa1b31ac43fd90d9212942e685c87d4a1b711dc26a50d98fc61b6c38d863d107e1afa86bc84f0fc5425635885030a02171c84a46e18d5e1b8286ac45b0aa1434e1c88feca1a3186437050cf869621044218798a19b402c3df47fb8d5a2134428871b0e2a20fc3f290cc8e2f1c5c3fd500d8d724032866c5030a02170c32086bea19708ac0ae90c9865a4242186c6b9066a0c32863c7e30e3643163f9855086131ae41968308a17f178485f50c38d720c22860c47908f600c285fc6b9065e3faa85ec6b9065e1bf285dc687025e0b4a26cc12f09a7136432b84d2a17320dc42950b787b20f5c01850b58d5e19bc30986dc8aff15642bf50b38aba18841c886830b2542c61e89084a15f0ce437b50ad8aba15840f348118e3620442e750ab8b9e20fc4278810a1531c5c3f550a78bf61444852c5350d5e428c35f883f0e361f8c4269018a14714d41e786190d5e18f432086db08da13fa850c8430fc9427e10f83078d720c1a1e9c3d507a600c2236c46d0fc9427632f909b813e0d7c0848030a13309d414f5097a0e2214a84ac6470db5424e2af85610061424635c830ca11f19c429b86da8f77209c3dd508d8c66422e4208843104142267f8881ea10f1dd4427881ea10b181c8245083879a1abc840c8510e2a1f94426871b107e144435f864109fd41fe306907d8d5e1b7283dc0cf20f308941988286a0ef089414350758d0e04bc1675073a0ba2132838c837101141be10a82689027204c2e7506d86fe15fa835c80b104e1f5a834c0eb053d0c1e1968306a0cf1ac410a832902aa319e63386e2a0cb1ac428a84ff0c821b0a831c5c50b9a18dc12d84268db71abc36d47b789fe0fb43f1884f0f6d418610a829104d1417e3f1905d909e20fa3bcc8270ef1416e1a182da8e47207439150598cbe041c167505786ae0e5282ac0ef035d040e081865e9fdb1a147f6446b876a10c42354f11896a12ec32f4f0f9e1e3c441d08f169e4b3c7479283af1e2d3c761d883ad1e393c3e1d183ad1e1d052601e81490105414e2ae85890bd94146028835b07a20e4a827c20103fe0932826cd1d0742347a21dc43b06b60e4a825c3b3076a1022824c6b9043e17b2823c151078a4102822c62120870f442f6503d843640f276ec1fb03ee3b72820c04f0406020a000c00d000207d40dd44c98992131432f503f876a10bc237503d8c460a1281dc0510772020a81ccf310c5e3c7a81bc55d0d6e19f432f5035816a40ce303824ca0630f0c34e85bc8ec720f43b1502f8d5a1e2c3c8871b0e2e20fc3f585010a0619042e186c6a05b0c043278504a057087c129824d0616024407580b4a0530f0c04147118e2230ea813c629089d4096427878aa047401c2a6500b909e1fca236c71510a1119e233807b08d93fee09781ac9fdf0e340184c1988a61542388ca470e22054c0aa897f16592eee35c821f061925fe35c821f06320c2a388cc7d148e306438d87f30f2e1d6c5dd8b2d16f6143c29486af12fe260418883250aa2153c0ba817706960d241d6813b01ba07e403287210e221df414b861b042a1b84633d01305fd2eee63e8a4718321c6c41f8bbb18ce31ea5ddcc7d148e143c18d86b90a521abc7fb8fef10a21c543f28503079a2eec28f86030da930662878529109a1f8c357900b18321b7c36d83210b8e3fec28181551659306633386690ce231e460c84ef08ee408609784d4a03f069c13d81a48adf156c2b7501d8e9a20bc39b501b8d0e197a805c6af20322fb429e8c190ce211d480550198d5e18641e786db0c8e13fa805c6db0b8e13fa3d0c85906961c6638c87a0a00f3fc43f94fef8d5e3fbc8054fff8d8a171417d4c678d5e401c7ff86c30d8a19942f785fb18ce2eec0e790178ab60dcc2ba50158d720c1a807c6cd0e0d1e36357900f0e3620fc801878d0e2a214436f86e10c7a1704360500385fa190c801501390a24046421878ca01f1abc3c5884d05fa192436f500d844a0c1a805c32b15854026229854ca00f146c523500589ba154a801c2ff0b8a1b02800c3bf0b793ffe523831716f53ff635787e30fca1c6c38a883f10a21afc2e086da9ff71ae435786db0b8e186c2818ac302a608941864ff98e6620ec3e44ff78d72087c18348139086204a7fac6610bf61b027f9c7971fe3213c4264fef8c361b841938b7a9fdb157431181e50b253fae34086fc8b6f14ac1e5837f084916d62da80810b6d) (ReplayFast.packedGroup 6 0x469e33091a58bf614448ad905f0d7d468e18a86c72343440417f519f8f8a1fa28cec62521cd466e301851f0d9d464625c84faa2bb1c5c2a6515b88ea14448a3c3cd09fd450e10785b8a26b0f3c27f42998e3e1dfc14c512d81c6020a886c5f70d8d442626f868ca1f7083c2de50af8cea425631286f4888f177c22350839f1a1a2c7f0506b86ae0e5a831c5990d1941760199146a0b71ab48ad50358d664422816c61d20c51ede35887b6a0571ae48154fff8d5a3ffa80cc01d2269400e2ac906a909f0f3481647eb8d661faa421c03b206920f63569002907719cc84a483783f2416a41ac5f3210520be29a90188b6f18542db48278ab24642412c6b7215d20760229142903715648ae4275809e09d240cc20d2259205e357905c900b1ac487d47ff806e443217fc6b305fd159e2ab85668af715642bd41bf806e06fa0ddc03703750d9601c836486cf00e41b340a9806602a2055c0330155029601980a4814f00cc05340ad806602b2090c04502410496022812482470114091411f808a047a088c035022102ee02180ba817f010c05f40bd808602f2061c0430185030602180c083ab011c0ea41d7808e075a0e9c04703a5044e01a811286d300e41b441c1806e07020ecc04703b1043e01a810e870701241c1438580920e121c0c04907011b7e35786de8afb15642be47b990861ee23fec8430ffd1f3e42788048ee320743b84767903a1d9a397c81d0e5d1ce640e87388f6320743e747af903a1ec23d3c82f0f4d1dbe417876e8e9b20bc3a64743905e1d0a3d1c82f0f5d1d7e3d1875e8fb31ff43ec47bd8ffa1ef23aec7fd0eb920564138816901f209c4124801906e20d23f8c83710011e563ca87f08f571e543d547e18f2a1f823e8c7950fa11ed63ca87b48fdf1fbc407477f8fde1dfa3b9c7ef0ee51da63f787688e1f20f438747a5907a1e92386c83b0e191dae41d876a8b9f206c2e747279032173a392c8150b9d019639380648e3f1c94032471d8e3e0192389c71d00c9005638980148e1f1c3c00a4c678652186c3578155042a319a3c9c7930f46216437147e590a2210c3f28506a1a31abc86842fb8d660bea181c6b306050bf635982fc86031acc18046bf8d5a1afa363c6ad0d8d1b1635686c49feb1ab47fa46e38d5e1b8a281c6b10a05141e358850689ff1ac427f45018d621402282c6b10a0915a62ab85688ad7155c2b550e78d6e439a82bc05120ad41ee314907aa11f1864847443b80a210ea818c2112061079e02781e6872f01441cb439b80a20e6a1cac05107290e4e0288392873301441cc46f98d6e1be237bc6b70ded1bee35b86fa8deb1adc37a46fd8d6e1bf27f5c6b71fd51b4e35a86d2816b00ec05a41b78ac206da1b0c55f06c1034602580d08b2715742c945718ab615c22b9c55b0ae516462ae85908b1f15742c7458d8aba16322c5c55d0b150dd6020837486171ae418545758ab615d236ac6b50da91b4635a86d08d9f1ad436750ad809e42b2386c70d0029466604d85eca32f0e5c2af835d0cbd465632f810b232511f623e847f0061464e2f285e30142424a898d13105994646309857ca31f1954351518d865a42ea8c5c05109a53d261e58453084d0ba671d825f1e910b9e17482e6a31319e427786a6a26b00a41ec9134a30f11dc24c518587b2032c0505183829e06ba8c0c4870cbd45fe1e8844a85cf0b9c04141278cf60ba409382ce8f171ab43c550f9842a0ca48bf45558aaa210687c8840a2ff186c426c6ad109945f633285f70d831ab4360517b82c233e28bcc37f1b1d45de01e803f056945d67568e5b02c2377a361c6ad0d8545ce73481611bd545c611785eca2df39a46f581611d71417623a85330a012136360905d10991f1641387c4a2db14cc36d516b8f320d2a871cde102c23aba3c5d0e30f1545a64258719068d12de25b865ea2cf00f401f91648eeb213c3ba516585ca0aca8b1c5651b8545860f58d46a28f01948a380ac901300f4020849909361374284854c8fc71f8c42787f30a991f0e40488370f85457e27784d09007209c4014733808620ec39980bca2bb184c2bd4721905e1c840325117a22e0192891c065224606ea8adc6650bee155c15982b103720c3c2b486c122b3200441b884484eb09d40f35157897213040d551558fb61d2641d8748a2a7202c3f4512d829a44b28a8c50d2149453e20e914d894e24123a0c83d0e81452e2888bb8a29314846dd51478e561c7a8a2c77f0fde1cea8a1c0f9024144fe6e086b7227e2f468a185250a4e14a45e85143a2862fa42988c10a28714cc29a8bc4a27f1adc89f8c3522832f4c29b8bf8a27f1adc89e8bdf980a14ac5ef513d8a5a14bc5e1513b96e22d842998b56a273319489bcc330a66303a89ac397089d2b5656a8329064a29fa56acad506462e2a416c04d009e0b4a328c837105a19423eec82f0fb944ce41d8732a0d719cc256906b0af51f2e3e5872b907a1caa898c19f05a144be09782d0a25b03bc041512b809a013c168512981e2020a893c72b107a1d2a5fdc52917f5449627c86a692ab254c4aa8082837b01940de91238ec61c7a890c0ed049d447e0a6911d81e206ba391c0650e461f7a88bd1170e41446e0779119829a06ba88bc82f0f994456025828a8ecb20bc3b2497d92f625f4041511381ce020a7f9cff3068d44460a88082a21f)) (q (ReplayFast.packedGroup 6 0x2a3c35f851b268b269419289a694e729741928a72a67717cc28b91af0d8a18f499d860d26892a3e99c83210be62a3c9a48517268e1b129a4d3490d8a146c4d4534986424d1e1878ff6a68b4cfc99ed0070db52a3e99c83210be6183454785290a1a43643628153061e430a547c4ef09ba17cc30689af0a361b1435f830f062e18f4332934725561b6c42b87170a9a114422b933d092212149a28a8ea68f123c99e5343a1121b6a99cd33926854d1635c855b265a46aa9a1c4dd09de4aac30692050dc12a3e54783d12683181c204533f88b6145c2a6533d85621a848d58a78a67714b4530831513594aae29692aaa673146c99bc50d135d4cd61b9849aa66718049135331a11218c2388c71118a54cbe233847101ce113a996c6970cbd4cae0b492bc820f041c32f532987a218a497b531f8f6a1cf2141c62305051c4e98f8712a64f03e408844138ba2177c206440b8826175c2055325880e0fdc2f647a98ed21ea2991c57903a94c863008570a63f1d2408f531d80660374389531b8bb217ac2075319878611c2977c3c525dd11363da8752888f111c226477f8c3e1bf214bc71f0efe0a5a98bd245053d4c561b287ab0e614c4e2de931180fa13ea987c4810cbd4c360798470a61701dc27d530987fe11c2983c0ed08dd49ce03e9272a60b047c00881d2a58b022c96292988d570a7c106820f0d554ba634092e8a6071a0437c5301829e4bd497fc07b035d4bf6313833d0df54bee2e885df081d4be62a48f74a5ef181c91d4ea589563a9297ac14f09f54bce03f81ae8b3f18bc7f441bd806e167c2cb81bca5e3020403c846ea5df1a842de473381161cca976cf2f1e3e151c79552eb81de0a7c03e81aea5d30cec37c52e781d2460a846c5f321194b961d28720a5c703cc2378081053d4b86342862303ca163296fc5d70bd6093296ec6050da94b6e1f884010bd94b660fa8037008a04d487852d784220f1435085bea5ab1a2c16e52d389f619dc32f44838906197a968c13301f2043c05e87430e6d4b3e07c810ea59b043c93f881c8adb15b42df52cb8e5a02a2964c10f00160292160c2c10cbd4b1e07d8161021d4b1639a80a8a587024405a52c183ae4afe3b58760a57b021c05e80a70e6b1cac39a52bb810e02fa94ad2950e6d1d5e07e815902421d343ab46dd9fe2409436e52b98f321e5c8088ff10db94ade32a82d08c8b1acc32288150f1e215436e46458c8a193495ad07d2567404c17d4fef88fa4a44268812d1fdd423684686bea56319ec16652af8a2214544f94013a1e201943a787b50242004c1c04cd1806a00e466852ad90021a3a901c53324054aae2948a98a55319b426f852509594a9e8608498a54b14b42998c2aa54745642b352a18c920bea94fc315062e2b7294ec0fd023d4a6e06b8ee8a533022c05e529781b2387294ac74d023d4a4e3428592a52311f426a528f8cde42d484b881aa51b0854136506b876641aa945c66f216a471c944c80110a5305e0d981ba97f7305c5fd8c06a50f401c2a852858d72406a941d0730d8944b68968286a503043c93fc7410e9549f62298ba2a4f707dc87852798cc21b0a929c32f24a6495293bc32f218549d63978744a4e701dc14f432b86560894848526ba1e249aa938c61b15651d6e86b875aa4df19a436f526d8ff21542935c7df09d149a63029267863a1b42932c1e505a51f2e3e580a8a4c717ec36252618c8e497e2e384fea4bb07a42cd85b91a4d496e17282b0a4b334a432f525795fe114c57852558d020cbc37b52538bc24242928c6050da1490e33d9242a49f0b948c4524d8c421a0c1c8858aa4970f142df52498b9a0c0a923c61b0dc1491634088258c4e2092328c66b0ca1490e17286a6a4830b94157523f8436094291ec21b050d48ee10d85eca473189c19986fca46f073c15a5235840e0a7a919cf0b060a3ae23c1c77d0f060b7a918d0730dbd48be2fd8bb2a45b19d437c522b811e00c2914c31502aa1faa8ddc5fb2375489e0e78570a44b16542c65223839e15d2910c7210e6d487e33091aea43b17ac128521b81d2103290cc07b06e9427637586e7213a412290bc47709a1485623b8496a4270dac24a521180ee11c2907c2450bd948363a0871ca417073c904c6010ae9481e31485eca40b401c2a75117a22e1182901c6690cc247ea900c5f70cca1afa115c229045643028ffc5ad235547f633e861f0de947ee7fe84ff0b86171c35f90730db547e626f854e8f471e8c3e651f78fea1fcc38a8ff10d7e170436d51f59fe213fc2e386daa3e716541bb858aa3e342a428051ef89ba1a328f6d0730d8147ae311858aa3d3039c14351e786ae0e4a8aec517235e114c8ae8848a3cb187c33e83b7078a162a8f1c61f0cfa164c2c582050b7d478623b8494a3bf3c7c78a841d1c4d477685084fea3b70d943d58064a3b317f436751d790761a343e78830a3ab3c9c78a84a71d21474e112828aa3a30b5415751cf8bfa15ba8e6c4f70d4d472e38a8832a39308442dc51c78cc6166434751c5842216f28e1c50909fd470625687d50fcd46fe8dd8502a37b073c1575083a1063fa28ddd05f0d8d46e63878734a36f1d2438951b58c061b3a8d9c6750de946c628583cd1009451e2859146a017402c2a751af8a2e46b62fd86bea35717fc1b9856ea353417c36145b788a616da8d1c2152345) (q (ReplayFast.packedGroup 6 0x4dea93bc4990806125a3acc7390eb147ee33d82ce907719c423a883aa3af141c8548857211d46ee8ad85112375410e8f686da94cf11d49ca483b8a1a47ea1b6c55910750c364d791d706da0c3453389bd0c4a26ac2989042a3af0db4291927686db26c4186847314ce26f49a3836d1372475c4d5939713764e6e37f9268a72f17cc9cac50d250b1afc82f9134a3af0c3432b8a6710b626f2821c4771359216e312854121790db64d8830d0cae11cc53389bd268e0db44dd9285135a19b426f91d7272a26ac42d854f0fee1f5440093970959216e32e885b10ba1ae428589a90456180c8215395861a11cc22b93950a164e144d453958fc644d28ebc66d268e189430f89ab23ae26d2942c477061949de186865714ce42f44de436d8d1226c4186865708e6299c4de93470d7617cc28686bf107e435c89a89ab0c4a0db44d6853b0e1646721b6d3470be6143435f88450faa4e6493b92a8861b4d1c4d79285135a11d41b689bb0be64e5453389bd0d020c329ccc66d0a1a137c35f91cba3961a32186ca67137a26bc1e789ab0c4a0db44dd830d13724a144d6866d0be611d49a389b10a1a137c35f88450faa200495493978d1a49de1bb85950b3a162c4da430d86da26ec2f99285135a26bc53389bd061a26c423a93470a4a143435f883f21ae14040a99276a72b26c4292850d0d7e417c27f430d861e299c4de867506da26ec2f989af250a26b423a93470d721b0441f90d713621494286850102a6197c2f2830c86db0db493453938d024cea1b6c31b14ce26f437f836d13714a1653389bd0a7e4a121b6c60506d94e4638b8550a50b299c4de867f065e1bf42ed9284a71f15ec346837709ba13429c6c5950b4a46ac4d951d78c1e15642ce91d68f9f1f3c41f538b908e203c318538987221a0c268516d8ce245b2533ca6713614e1e33d933aa6cf0f2c21253538b4a1a32533ca670cde26d4338937f1359299e30693530db6214438a8a671376215440787bb06364e1c4d4845b0bea18dc1468605043e094436a80a30a124d9c1f653878c1a4d4c36d88510e2a299c4dd938586364e0e30193818a3e1b529bfc55d26af11dc94250458aba411299dc6b90cbd4b7e7f890f489b314f426c52278d0e0b3a911c0db052a0294395877a86db1a249a38709244e0db40dc81cf136617c42b4880326ad0db636a89b127020db44d985f1244e1b5428486b510b621749ab880f0c6218ec2e386090c16183c146933b136a26ac96f824d04aa26a42ae867d043a08841ff938300620e3c2a0844486db489c36a868924460db49ab937f101e17042fa863913520a34201825486db15c491183bf0ab626c435a885b10ba115c22d89ab135218941e8836d080617b412a821d044243ec018867d2707040c15a537fa44e1b549bf9356a44f16542d29226a703116c28f89a8a6ff0d8c40787bb0a1218c431d85c7051a0fa412a840313514d5e4d8934726ad4cee3dd880f07da18ec051933aa6fb1a3c9bcc8011045489e91389b2a68f4d1c4d8535586fe423c29b88550f8a10929a3d355137a1adc9a389bb0cc219944dc89b30cea156c4d7933713524de429289ad26f711dc32f5379a68e26ec33289af0a1a26dc2f989b30c82451c1e6845b0fd21eec1f4836324154dde286913526eb42a442486c4a6e7417c28053718a423caa9a3c60526aa26f49a389b90dfe4dbe18f86d0a6c7150484a500386fe400a9a3d34726c54db635b86810cbd4d1e18f851f135226bc2849355137a26dc9a385230a4e14944d589ad0c4a19fc9b5c33b0df94d1e22d85f5079a19048a393470fd14d569aa863d0c8226bc29491472152215c87489b6a6d3142c4d75367879a26ba9adc60d0bea116c3185355a6b6214431e89b70c1a4d529adc9a921424d6c4d753658d3646aa9b0c595051a18ca9adc7150a5219049b089bb26b6180c9b1c31f0da94d8653389b6a6bf16548d5535b8a124d6a9aec6850cbd4d6e27f851f079a26a29acc68105994d5e41c87d726ae26b433684df0d1a1a442ca859d05aa26d430f867d0676162c7f582cf206e0ddc291811d08e612ca9abc67f0a7e4d5c9ad868f0b3a4d629adc53f0cfe19ac9acc9b506761dfa9abc2d5067641d29aac6db26a714a44d7534790061eec40783e907da0d8c051922313661694331863b268e15a28e8c60d0cd21694998907c94f317cc53c917d0cca0c5c35f851514e92a9e40085690d1e06e48e84a7994f22a9c18b831514b52a9e2f986c50a2a14745429337154d4d3e547885494f3299c2f98a79061e4d3c36253518556127253cca6714f24d3e28a8aa4a66f0dcc2ff922294f317cc36286bf062e18f42f9860d043e4054190907d10aa203c99b85950c660a3453c934d839e18041265337a66e073c53c5337a64229e2533c5f314ce4cdc28d86c50d7e0c5c3308a7c8ffb1ff441052ada55a214a99bc5f3269a198499b86bea69b299c4dc534b88ee13ea9a4c5a50acd20d63068529106a1b6a9a3c1b926770a3412a533984aa09440e1822100612a3e407863294cf299c35d86d714e71c1c9214a67a6720c8427784dd0be61834547933b14e64d1c320863d14ce1b1428692ab0db6214c3ea84dd268a04742578a98a68b19ec17282ce94cf199453383152689299e1908a6723fe0dcc8d585ff0aea1a842d981c703ce4ac29a3c5f32672) (ReplayFast.packedGroup 6 0x47aa07c65505a620b49dfc12b23254b2632a818903060b4a5b9c59d16e545869648d83074e368269bd3bf22c234daa06d0f10e8a043a792c03f0076094a0a1c605063e1b5479281432817123c158540980fe4bfa792c605063e1b54792814328094e06302831f2701501e28f8374a80b124c15853d38caa0b32792c1430c0a0c7c79286d0a79b4fe40a3905504a13c9632e84990bca1c24792940327f20942792c55d0ab616d468a8d171a42349c3458f251a260d149e94f258aba156c2da8d27055e4ed468b865d093200f4103823b192604640b38cf9279a501414f80f31e494f362ed855d0ac24f3413a81931fd550162ed85e5256e0134849809703220a2aa01c0ef035e50060a382b0a7ff051c0d753fd83160a2a792c5610aba079c68a8d211a36349c68f8f251a2204f401c81fd0d16011c157823b1926037487893fb8f0a0b729fcc14727ef03a40d741438ab615742da86050bca0c7c1798142a7df0ffc05a53bf83ee07c469652c9875e0eac6bd4b078366448a1e3c74125910bce0a681af01de03a412841438c0a0c7c36a851f0ab6181418f86d50bca4efc1298143049a083436882b5092603ac14f803b0bb640ac6a392c3016a0524047848f0e120f1c19c84671fd60a2c29d82bd1a2e349c68e8d0f19c2346c6908cf91a32129c2b282f3160d4efe302831f0daa197415493bf27de4fce9d79309078212629dfc2a9063e4efc11d93ef9a2e349c6668c9302da4ed29dfc2a9041200fc0a18605063e1b442ed865d0bca09449f7804f056e0af49df808f0e12424c7f5819702154fbe2ae93ef1a2e349c68f8d1d1a22344c2bc862f0e221bb45bd83411a314fbe2ed85e3088a15746938d1f1a3a34446928d130c5e4fba9dfc5db0aba15840f382b72479351e00e80670169050e302831f0daa17940a18d47277e0aa412653bf8c0a0c7c36a86d10286351c2f2820d0552094c075829f0aba157c3848339277e21fc1cd53bf8caa176c29f86fc828701442f2855d0abe0ed41cb930904a6094401f820901e625640a180829ab7023c0684d478cba15742af8d47072a0edc1d984989a8f351c2b086050bca0c7c827855d03ce095c15e8d27199a347c67083af006a01140998d5b1a2607ec06f862f052d356e2f2831f0c0a413c2b0855d03ce1b442ed85e304ee112c2a087089a8f0144302831f0da2351c384820d0caa345c6938ccd276a05b40b18c9319f200ec0758091053e424c082833905a5351e302831f0da24fcc22093c11a7a3c946908d27199a347c6898d11196e04ec01a80df0c5e011c9df4d3d9a7a356c0f68d469a7b07ec0f88d3ca7830edc9e053f38caa176c9f953f59a4234942a48d1ea7e74dac38453f18e9e04829f7c41b0af22fb29f6d3b51b8547462f891d0a76b156c2ae93b4a7d705fc0bd82cea7d304848aa84e480b3128c02c53d397022ddc5bec59716f94ed69da93d327cf16742d28a3ca7cb035487853e38be24d3a9efc55b27be4f862cc859d18954f7e2ad855d1892169462953dd8cba12529edc43307294f662b28d1a8287050c9ebc6550cba15742af84d709aa10bc1ca53d59b8636c43458d66a7a7156c2ae93d1948e166451f53cf818e112a9e6c6550aba15840f38339059d4f2e2ad855d0b694f263768708a78f14949e2c4750a014f0e2bc862f148d1fbe3f7871ea78315742af84b9072d4efe12f8296a77b0fe41dd8374a7770814166512b8caa44aa71dc03d1c754ee60d7807d02824ede32a855d0ac20b3c168833703cd4ed62ad855d27672904527859714911eae2a0853f07824c2c237406580ca1eac1b453b1939a165c4e553af877603b41fd8470a75b214480882fca757156c2ae806d00d616e29d4ca330b2e28d2984c0ed261125660a88083041a082412748e78caa176c2f1865d0aba0134025805112b2136c227892f11ce24328a0c6d717a2450296ac55b0aba47228bcc55b0aba16e2679cd8f1b5a129c6794e478cba125a71dc1011c6b02448494e1b8ab6157403f807d0b71385603c81ae96071b346944949879e140a473c53722f122a6079846e90ff18942a08fea8f471834334907c8f1314cc2948b048e472c0c2968b12801301140048e1a899f1c8c2724059875a152420d83810f46117a02bc5d10bb20a1a02ac6010add00260248e3d1996332426780471c56012471e8ccb1992015c0048143028a4eac71a8e470b0a1a2c726400980ae015400480471c56012471e804d19960b2415e91971c6a1614726868b09f6391a02bc0550012011c71580491c7a013466582c3059238ec8cb81e5220e22a44cf832711cd015600480471c56012471e8ccb1992133c9d74009808e38ac0248e3d076e00249d480588013012471e83b91c9a0edc72380471c56002402a80571c2a04443a38787057a4b5471a4059808e38ac9d680491c7a0ee472683b71c8e011c715805500b2015c6658cc90d160b2416e887f0cbe1e2424487e11292392428784eaa75f013416482bd0d4a16148cb53ad857a38d2267c4c7099e197a9d5c07f072e0d74164865ea7530b2415e86a6a74f08041078590a55311d495453a58d0a0b3a114c22920294e8e2ba820b0add2a0622d845715014d263319348a43703c490d53a181d2103a99ed33d0a9d4e7e026804b03594e760779182a72f11d4283430d861a26da9cac55d0d06)))) (q (q (ReplayFast.packedGroup 6 0x52163089484a99f181c20854cd838606da956d2ad0f45532e10885bea69f18342f887a30b4a4d3a92ad2550bc252f287fc62325c207942ca90fea56b20fc2e492b4a9933fb497094c787720e4a879c29121e51e8630d82910f421b828dfc3cd0a2246fa9bed37d0c655316013821d275552be94487a2a3db47b483e41bd8b4206f2969c55d25a5000e02280029fdf14f47f754a7841e529a3b4c1f50ed152061d99480a3b70e7c8ed541b83e2506a0a1c06b02854dde2939376a32f01448cb47b7879a1edaa56c3ad295d52461d894aca90b17cca48546d83e251b2a31d0ad28c551ce3349484a8670364a394789811650ca391c7890e454b1606a92c4a657035499553558c324d52977c21125dd4c4e1e2931289d70ec427541138272044a894c04d2251507609c941ca8eb0364a3a54c381b602a2a1ac0d9286950c61d59430a983156c32f541f826e507aa17c0d9285d2e7e01d8b9ea57b035495e532383e24c8a957c50d255d471e33591c6a9730ee4a5c54878636521a7e8c3d51fa14a9e08c92a68adb082c2b64c1783d6305a9a4c5f126914aee17292b086db18541b6529b81aa4aea94bc0d92535269606f9296904f19bc413481d8266207240dc66f103509d61008274861b0c344d24009808600226adc0e11ab521fe19d887e8eff19f43bf51e78766479a82bc3b320ad52fe31480cf051552f61979014a56b409417d511182aa140a3d4c5350a05139e34086f689c711b4371448b8b82171495a4369841a4442030c4e300c2139a0dfc3ab0aca02d41ee83690f5206fa009c3b5085e0e62002c48b0cbd000e009800500064fc2a5dc08100f60a7a8ccc045026e1c820dfc1f10aca06fa04cc0e501a202648cc54b98b0a0e52a5bc41f018152d62eb844aa96718a422454b181f604ec0b2810ea95f152420f845ea95b07f4a55c13d0e4113ae09e868b09d552a62f085eb089d529e98690170b7d529607683ff2585528e3a28110a94303c48c15029841e40a2a4fc09f013a17b2a4ec72d0e86044aa4dd4390cbd52660788470a8df03b4a375497882a4a62894c141225152561e583e8a927422c31b5491852218caa47c55f0aba197432a84d1291b0ed41ca530ba53203f494a428980f64c2a140c2890bc20a02136c61104d9522e29f8bc4a91317f436a5487a02a176436a5007908e200c2b54553a1d2401c2a954858cc2410a7e8c0b11f8b08840504e459c8a3f4420e8fc4a90705643aa873ea50303e4940544b874e0d4c20d944aa59f04cc96754818992479aa1dc39328760e5aa3fc1090cbd51ee043947aa8fb16d480bc5ff202d51b6133946c9c2b01f470a547b81aa029a11ac2350bd914e62a384fd0a7151e60d981d2a5b74b6c05a4019803e00640a583c1010551de1db8082a8eb022ca1a547387ca4caaa38d3e10e2151be1fd80b4a7df03b49f7546d8af20762083c695020d516620f80bca62b0f8c98a9458a5a3021c968546b878a519212ac74f023d092e12585d904a951a624f8120a54f009400f801900564a9a226c121089a0e12a33d295279951960a7942aa8c700ac9ae81e6a8af0584a2b546187720e5aa2fc3c509f5517620180b4a8b703a405a446987f611a2a2cc0dd07c6029aa2bc089014d515633f853b2845504610880828f0f1e1c3a8528182664a04a08545381aa0f8c20f92bca8a3021c06a80bc858f0b1c32f544f876e0e4aa26c08f01c202d2a25c4ab07010aee15d865e8df7189437d5449878213ea421c09110854b9602492e4a88f006400f8082a88b005c00e8082a8870e8420d845e878f1cac1e3544180ee01ec9a5435986b20dd2a1fc6790cee0e5a8edc04906a6476aa1ec2110b7550ee310858ca87304240af4093812602542f6543784ce02eaa1ac41d017950ce12f80baa81b00d4a06543186a615e41c1542f810e0f8c054542d88ee136aa15c03b01d2020a3e5c3a701b20f8c04387cb08c150a621684390bd9509e1e08470a84b0e7c1a9838106ca1e943d654238c4a1bf2a10c6610d81467629d919c84ff0c7c96e427384e609fc2f6541f894e0482a0ec0fb021d15b61df856c8ed306cc3b481baa24706cc0239122a837011c1d285790e3e075e3b981d6a4f700dc09b8045076249eaa0cc6cd0e09505e0f581bf836606faa0ac211041215c2a02c47709de1262966c13301f2059496640058f5e43c400283808133026413980d0a7c70ecc22091e6a05303cc81453cd811602ea9d5c24d04a603ac05a504fa09e09d416753a9812e424a71ad3a914612e7e6a38e348287012c033828b053d0166302831f0bca016417993cd0561016602c831f2482050a02cc31f1a2e181436881430d121b542ad855d00b208ec6898b9f1a3600e49d58d270d3a082c68a94150b720d140fc82df073a0ee41e187851a3a347c02480df21e14eae18f860502861b5432a859505ca502c35452cb8c5e347a5cfc605063e050c36a82e5280901660a182e500b11e9e32e83630931016630285e5063e09441468c930da2050c37f8f250daa19542f1865d0ab61574158848f1a421aa42ca914327560ee41df83c3073a347468d8d1f081a0d4c1f180dd00b22e7c67080ff21260d9404287a725952e7e08e84a709ae2e845d48b9f1746182c9f190f4a82b50541588d15027a123c690541585521a7c666813b1a41504e099941181f2) (ReplayFast.packedGroup 6 0x1844599955514d100ae013802b02bd587e0678448ac3b19d437e4b0783d62c1a982c74d0ede4c12b0dc087017558661de8041009603941b45617863a4b72aecc13b01f65762b0ac8450d81481e11292068da742a4369561388ea14c489a5159a9a24564900561182aa143c2938948a6a3405c1b99350ac1f03e4a0655af8ab656bab06c6b50cbd536e19394daa95b0364a5654b781b252da3c4c0d70f1120ee294883a8aff19bc2bf557b8cfe55ea91dc6b5247555362f2954c8e27011c389509d8d724272891c0372245582e03c85be958f0f3428583ec952b2a84563837f152958267948e6702de37a2a79c67d29e5581e2fe955cac0b1694afd5603819e409ab00c80f2bf557fe2f893798b4a4d4c9bc95faabfb1fd42a655fb8c1e115c31855f98c1618c2afbc3630b2a473aafac21505f541962fa9064abe70c441898a58ab9f1a0cae755f1a2b21afa1abc35706e9492680890a1249157be3a192cea7fb06349fe55ed88ae18daaf5c45b0bea18daaf4c60d0c61579e1098250983314bc60c536788a64d9a8f7d1ab06e616548f78494a7d3055451c5361826e4fa29a6d33326c24d32af1c495092e0dc4af15249a492141aaf2c5df082153160e194c4a6a7198c9a94b9388ae116c5c955c18d6a5702af1c11b010553ae10d94eaa6df18149b755d38c52574aaf0c6292479577e26f854cabbb440c42c8791215211d429986e32bb7171c28355d9a41a0442aebc529228d57562ce836caba7033c14255d182aa53ee28994faa01314bc80455cf8722136aae6c6190a6a1b8aae5c21b050957260b38deaab8f0ddc21255c5862a277aae1c48b23d9535614694d504995706314923a8ffb16943fe55bd8ba256f2adfc5f30d7d56f697d8411077611baaddc20d029147ce306861917c54376026804b03451f5e1e5863123e610923c9d0dd0fad0c0e3c98302ab4b0854ad25267863640542ec9266ab7319a487455b7902e56d6236916cab6718348b655b1a93e057aad7c55d0b6a370aaa3c6852a8d516e048945aab5b0ca43d155ab819e18a4ad4c84f0bd60a1aad3c0b70515569630e83cb102154e61e79538ab471784128457f8c2615fa8d0d1a10d8531262d28c48838f071c15955a18e16441aacfc5f110295666ac9959913915676192878cab3701649b65599862628e2acbc67f0cbd565638586f89ff70c9cac746d3909246b20e6c7090da5071e0e681c703cd1c3619b8ffa8547033c14042a185460a8438687610375564e18b8311164956460749118ab1f186c83e558d9fe21e8aac5c1ff03cd562630685f323d9561e18b86c2ab0b28e49008a30ab070cdc1675581864e2992abfc08701aa02a2abec32506462ae2870c6b70c4e4382abdc53f0df1139e19d84e6a9171504a45557986763faaabbc1a30dda0692abac33d2ae71504a11555b8636556aab8d49f293555be0b68dd6aadb21fc4d54ff7865e0c747fb556b823a12baab4c5f11f9d53ce30f858aa477181402c923a9f9f0a44a794f979f2e1b347e7556788a2111aaaac67f0c4e5552ab2c80f0ff120ae191882b2ac71c64a9955618bfa15d2aafc2912abd555629f9554aabf184431b555d808200fc2ba555b86664032aacc67f09a1555e3139555867a1bf2aa9c33b025e14fc0d5555180ce00c2aa7c5590c2a0f3c40a46518ab21942897c687225d553632a832d21920574416815b2125552e5268801238e2912aa4c33721fd551e310858a8b97172c32682fa9f6318bc7d85545823a074416955438cf60b94354554182c2379aa9fc6770b150bde17b8814aa7b541c554553b90fe2fcaa9cc61d102954de02780510b2554d62f5824e8ee3074c3b8874eaa670a441a554fd8c1653f2a98d06b088954be0da81e6aa5b182c2ce866b0af954ae1979500aa530d0c78455278b3a19ac3475525862e2732a91c59d2909539e19794e6a97b087ca5e47d98ce615641e7853106fe1f64393552188aa5252a8fc1552a31547619b9264aa370cdc83a55198646085417f551790160db2a8ac66b0af5544e19094deaa2314149a4c5cd05fd489630792248eb702440af41798eb605e2912c4550c611ff69a487fd0c6109a63bc880f04d218cc0e89224a777073c9dd550f8f1e40943bc879704d20d1c0e882d50599543630f867d0b19533610e94ccaa170f3c81a5509807e00ec12555078c4e0ce47f547998f32404417f550587a2103a735c31929e137b67358ebb02c237b2a81c1c304a5540618c8ff6a9ff0f3c28350658c1e4192a7ec59d0c6531c66418c710b3231ea63fc5a518fd42fe19790bf212110161fa84050bd953ee1e68504a5371cd494d54f9812602d29d5d3ab0122094aa7bc31d213d53d62e885df08113ab67568eeca9e7184431954f186624032756ce5b02ca3ab2a77c20303cd0a0e0f28282a4cb1a149324c6d8b3a31b2a76c09f0122103aa75c251289a48f2a74c04d009606aa2b7d3a30b7a15baa73d0150bc23faaa72c40b081e01041e954e38ae240042ba53bb8ae215d41df9001238a4eea3ecc7d909654376405857e909f18a486e45cf879a173c40a91030fd2213a8eed16d08ea14cc8ee8850a9c3204440f54d38386534aa6fc1e50d0a4b84166859505aa1a3aa6ec5950c65536e148934ea9b3031c22354d78b4a5212a6ac1b929a1534e11181df036d53462fb86650ad1)) (q (ReplayFast.packedGroup 6 0xd2aaedc36f093556567f890d708ea14ccaed916ca1c31a04195933b21364382836c61520d9539ea7395948f530f3c3d4565bac26535643f8be4a13b3fc483f502b863240ac5da9337189a4e0cb2d8c3118c240ac5da860718b625fc0a98319043e1ae43329201108e20fc84e880321ae14142e383cf17ca411462a859729aa4232b2dcc312cb23182815d02b1861570e407934ca13b20fc7f88c5b2a020c84323907f2cb540ae4bf8153079a40ac2e986050c0231846268511240220fc86b850508e611d499d8687181940ae1ee8c5b12fe054c18c821f0d7259748158c61146e4eac0dc81cf189a4804423883f1006435ca6894fb0b2e11d4ae1502b86320f744bf950112c2257c02c936f2056070c84e8708acbf0244018565d8a12144436a8c60acb754ac63156598a2a28dab2bc61b064e1b8ab2ac513146d570e62a939518194ad62848503079a147c5da448b8c9e191c3208313064a122cae192b50d81594e41f86c0aca3069c04b81aa967b57cc4ea83171679593e01f803d05654f3e23293ce97bf2f445ef564daaf2176c9b654e78636539a880d1012be94aa61bb92a8ac9714fc38591fca067087c18c903296f716942cc8b7aa58306cc9608c16ac93011c58356478cd657fab22d08b2bf5590e880917cac83193c28351098cda4422b1fc3b90729569635995a4a71f19ac9c7563d862a27aab1dcf6b0aca3cd2a57c669295d47b6189832523d952bea579352ac7318343348847108a20fc40788011fe218cc34783430f4558de19f917cac6b1424b0951f5a1ae47d2b19c46d102d48c63348313064a48c48be52898cd256e49449352ac63146c0aa85290ff5491e1939246ac5f41cc370562b86262742950c6e10dbe17249505545aa8a12cab14c2152a71589e10f8319060d589629a90d0ac4704740e887938f2612cab10cb23064a2db2ad4c60d0dc1561e2cb836ca447169c91155598b2e57e2a92c29106260c8c867917caa2f17dc94255138676441aa11d5170fd150462cb95faa4eb0c4ca8c9101284142be82f9586a12b04bcae74c75aa261b7a599c61f2af115fe02480470afd20ae415948496630cecaca4b2fa1e21e1416d48178c3214d436d44e38a66138c40b47ef8b3a165c63a45ab8fde16aa596c445163f0edc1cb4b1585224192584c36309292bf693a92ce95bb137c7ef49cd8786504226ccb1f15ba2bf426c8b09165a2734a9287f2939b2cb458a89cd08b62b7457e8b3109b22c2429291b10a1642a42a68857253e2ccc2a0909509be2cba84ac6750dfe4252577c541215d2b764e68b3109b22c242958453162a46c428587e92152435c40788570fe6423c2a68b3309ba137c59786750dfe1a8c2ca8b2d0bea57ea4e6c4d916122bbc4e68ff1165a4a7c599942315b954967f8929f10fe2ccaa11cb310dfe466a94fc52d165319c48744add939a2b7457e8b1509b22c2486b96252c252b765988aef233621fc38449cd939a2b72534d35f0d1927365988aef27060c3c8cd87f30d6a13645848b2909be2cbc37f8b33165a14b402c89cd253e2bf49948a690f430c9c3d0533d8cf61aa294fc4570aa2143c58a4b2996622bbc9c1919b0a3e20c426c8b09253e2ccc37f8b2d165e19b49a98b2923564c4c9a8529f89b22c2429687f3162a273460cc50f0a9d2cc65988b1f18322ccc26c8b09139a4a7c58a86710a5a43ac3068b2ca017115c2f9854d10821afa60ccb311832402c948c33b0d025652805cc19165e13645848b1f09be4cf4291854115fa2c548059612a2ff1fcc2a74c19965a2b7499e8b1f09b22c242f98c1925d24a44190833d0dd629a41489423108e20fc3bc880f21ae557c22d8aef22fe02dc13685cd100a2c52a11c5f32c514cf6b158b1ea52317cc33a86f90dfa508c3138afd14d2115caaf962710422bbc3dc87150a2e588ca4a4c19963e1364584854115fa2c5423a952526ed204633486da89b32c7c4088b33162a589426c852f2c424cf459786690db6215c38b854f25222cc426c9621267a2cbc58a847718322bbc28f841509ba125482b8687025e135a60cc52f0cd21b6c42b87170a16306299ec4d925222cc433c8811166614bc20a962108ee13bc58a83cf025e135c1bb9057092a142428f8aef08a610948668c18a52313644088b332c564a4441f90d71fe220bc58a5291a522428c58a52918d7e17cc59650058a1a480226ccafd10fe2ccc58f812f0d0e14f4b10847709aa2c544e684dd09de2cbc1c3c6690a52143c99e41db825e1a1c29e8629019e0cdc38681ab1b3a40140ef81db2ab24a4426c809d070e0a1c40c82ceaab3053c04183b70782111a802c33721753676067862901e203bcad448118cfe14fc19d942315fa2cb458f900515de119c2fa83cb0a7e19fca118afd08ae5554534962115ba557c40f8b150f7e1ac42938fa91b3a109c1328810a00b14fc33f942315fa2c7c22b955514d2588480285f11652273458a8add0a1e149c14885510ff2203c9af8638a00b14fc33f942315fa2c7c22b955514d2588458a83cf0a4e2b74aaf881f10521efc38b842506ee11dc8029558ac5b4bec209c48d0825589e37f8add1662557c41087152c4e58ae2868b14a2ff114422b917f15f9443e23b910eac470d8cb115629aa4a1b12b13d2012c460dcc59456258a1e2732b11d20124162ca2b10cb2d0c1a) (q (ReplayFast.packedGroup 6 0x2324462806b00da137464188d9187e13647c888cd0b72115c2cb8fdc9f2330fc26c86ff119a591c4684c838c3210546414c85918a01a4028804f00da22f427d908f0d361a5442a8591119a203c26c85f12821320e36b88c50a461374460854309de234433486db10ae1c5c60c885e98f313bc4684c6f8b2e136261fc61f0cfa54da60fc3b707821112606c84f12c2580a547cf2d0af23c4a1a0c6610be618343348c0d151e0cfc1a0937c951f303433085f30c1a19a43d192ad10aa0d145474c0d8be61984b1c942097e7188c0f2966524752f965f2852d0a6630ba5f2cc0b0a522ffa5dec04d00a2136a5c0c917122a00c25b6c31715bd2cd6277870a9597128c2538ea8949f0f9420f92bc932314f40d3498d80a251da147c28f187d262e86b87fa851f0064527850f17020a3c64287090a522f9442890a10e2a30346418b6d02aa49a459a428f80320a3c293953a851f0a3c5659245051e2b2c385898b2ab62cd24c5c0190e1626345278b810a1e0554188898b0fda1d7c38c81750692043416a898f863e0ac24c5c28f1596293c00c850f0a0211d4aaa8c1e851f263452780191702143c4c7898b13222cd40aa83112a321e4481290a90e2e1d743cb96110a0630642a8817502ee0d2c1e683ad02760374147911693233e444c68b81177a264459a4b6d8032293c2878b6c977b0064527850f02aa0c44a8c8791205e42a46418b6d8a060f348cd8bbc93230cbc92992552606054c0c09232931b293c00c8b810a1e26444c68b6d166a055418883231596189c922950710fe1c2c6378bf30fda435c3af87f302ee05d460c85510146043426e845108a62ef428f8603092e4c6c207847b07aa0f4c0af81df27fa3aca618c1d12b4d2db652780190a1e26444c68681205631e46188acb29e248e4922832b0e16060436686cb1a462db2618c321149e0064287861710fe2fcc84d8c1f06fe41b41338c30a1371a0429f94e6a0db0f3c402915312bd40ae19091071f233fdc3854be5803214a45f290f506420c941938c79166a2b2c19582250c460794932818f051531be29f8541183e584c5f9435f8c360d7a631c5112359303618b8c0c98c34b7c41f478d862a1e3262dc2cd03220b4262ac6712b1d30363628c0d0d853136405895e98630f3cb09919f085130363328c6f0bf64cdc5de4be58dc21b7c85a90d10c3619c463c8bf31596434c60f4bb588ea53fa5b6c32b0666189c37e822521c2077c0cb828a964742d451bd097104d25861da839692bf19cc8364019803230c2426c66f0dc5193630f82f583c64a4a00cc64d12c240ac5918a3702aa00644268c6105ea42a495a81cc8c9b2db48158b23146e0c4400c8c63064a055417a90a912c221346309383176a574432782fd220621643268c0d08ee14d45f2852312bd2ad623b909492c3213418f8c6092bf425485a8c548f7b0f64065844e8c9b006463182f5215240ac5918b6d146e172619285330ce211d418881550a0e57749a44019909a31848158b2305ea42a400c8603176a19342e48c0c8c9b00642e9847726d9172623a8f9080330bd4854902b164621fc5f283cf00322ad4aaa909b1819006662d887f17ca183c1e78b6d20562c8c35982f50f7a08541488019176a17d483284552caa2084a4a881306c6155c2e4401996da40ac5918323042a316c43f8be50c1e0f3c359864d0032313487f879d2a6500664268c610d6a25844af93830a3e405c1b981cb0486006420850ff8aae567a855c33b2af5426e23a85312cc2141a0e2c3231ec9006680b83d50bc6071412183d32182102c24a849b0032040c33f8288909b59644264b318aae17dc855917c909b0a0c35d884d181a14fc598478b8f160c027c8d5d1146d2cc633f8b30909b0bd4854965a8f3f03b498c47278aba156c2dd45c9a4163132141c28318b50d7e426835f0c864aca1afd07d0c7a2132141cc630c1a17cc8158b2306be211c41f880f1fe217249998b6d0b2a0c4c1928fcf0c6642d436e8ab5051a31541098337050517262f98c6306be20fc7f88847101e18348158b23189a199451b831521f22ad410d8b6d064a42d4aa48c5486bf28dc8158b23062a59b217cd10703cd0bd65b682f518c2212462d85f320562c8c189966d146d0bd617a8c5b10ae20a43c8902b16460be4631860d146e2db41928311216a0becafa8c5504261714aa48ab485f32db43408c5b101a40ac59186052b360be4190832310fe2ad45f295550c4e48ec606835f299231549dd836d0b2e313217cc2f50f2240ac59185c90b8a0be417d45c9863e0bd462d88290f2240ac591864d2bea0bec55a82130b920ce49a690ff189a31542da85971f21193681582f916450bd68158b2305ea2db417cc311146d0bd68158b2305f20bd4393864d18b61acc3cf8c6310fe2f94307966918611e7e17c902b2c411c9e3cf8c5a85f3190c62d88492cde318cb388c6105f21c9c3cfc5f10bea59ac62642f9a0562c8c4b0895f042a0be455a86270672566c18f923b29a6426c7604727acde318c4248c5b0c8659c46308b6d20562c8c326879f0d6654cc55a862724760f24393860f29a959c62f986c0acdf192462d885720fd59b68be86c5189a1474b35d337176959a61e78726accf42a442b87ed22064a8619292a0accb164c2c6835b298d598e30093baacc3055451b565d8f3a) (ReplayFast.packedGroup 6 0x413e32a85e50ba615742b0904ea56b195413d827705994ace07f9192a4674acc91981ff24bd4ace87082b1228f34a432a85d3228d4ab668b8d15068a344a870c23924724384694923324bf42b42ed85e5066e4edc0c18286a467195491950e183fe195487047d988ea1f62929c0590e0548e602c8706a40b349c9658d12a36f0b0c14351478e121aa424786d50e0d35ae4cb8d6b2a9a2ce2870c2cd05a20614694504fa09e4ada6b5d1471ad646dc87092390e0e43843668a53240a317a91cc655228e46dc6b590e10e121aa43838c5f0d9a294c8c1807918864edc287815502f63412870c55b18e6157463e865521c146de8a386550ab615742da91b70d3641e6694907924670b340c282d0a36f451c6b5855d0ab616d470d86550cba1a9c8db86cd14a6317c24a83bf0b7201e40d792059a46143c62151b78aba156c2da8655228e44b638386a69ad7451c5c2912d0ab631cc15781b91ad6165402c8c870bee1994a6887f12c2935ae32a91470aba31f42ad8c73170a44b46b586a9236e480c9ce8d16a40717942e98250a36f4b9c68b4d6b8ab615746b551ad8cba46361de8496a28f156c639855d18fa0b94147859905ca016438195ae9ad70a3c2cc85b51ad544b61898059190d444e08293a8a1c31a9414785991b85426e2ed85e5225a42b283cc6550ab615742da820520db1a9c815c3c50b71402603c85b89f870f042374fab87861c9a7c8ceb902d237aa772cee51cd13e0e1e091129e9b17cc8524ee582de37aa642c52f21e91f2e7eb8fe71ef23ef47078e491fca107c31787ca990722f4aa6935698f300bc0f1839493231744a5a48bd80e21ae44c888bd0d0e4dec82a8d28917b04bc19688c924ca22f400d80750d0e1ae483d839508ee136c0cb9079151f176c9bd499193222324aaa87069323232418d94f091b30eac8db48c9865a463483a8203215a4d5a460c6010b5a15c245ec06f065a41d4097832b223201bc00b899101a2068a45cc3130d8922de5478ee4916716dc3e1836c8fef11d4901458f8bf619842ce938b2359098e13188c4896b390c2118fc289533f6c7e5841d1c95098e131806700a2013c025806b00da137425a88d50952236461f84d9119a23042c78c6f117211bc22b85271f823f6c7a686ff0af216f47ec458f919a019c028804b00da22dc238845b0a16111c45c852711661532254c26300d201b426e858f117a13ec29688c9116e12a434a8c78895314b4028804d1d523f2c25488c1228e142c86b87f30fed31e645b826300ce0144027804b00da1a6c46684710b22116c22384d91f820dfc45c48c980da01a42c784fb117a12d446a826300a2013c025919b0d2a1a6c46691ab0b22183494f88c909b221542cb85f1190a203c45c95670c61163e13186870b1d1fde028804b0a9a40242288447117112d6460826300a2012c3fb88b7096a14a429388d9117231be31283d1089d12d63fb88b70a1a098c028804b09ba31bc45c844707a21144227854d0c4a18843f984b511b131be286826309ba22cc815854c91670f3c028804d0fea1fcc8508ff1226a20144178473117a236433f84da8fef098c028804b09ba1fdc22388b90a4e114c21047f784c6137422884210a4a14a445e88d90cfe163e23b8bbc884314342fe95fc84c7137446282631172108446a88c10b1e22dc28685230bfa1fd42a6845b119917f68508715228e1904631458f8a1a148c028804b07a223342f985fd089211442a687f90fea203c85087150d7e190492f858e8bfb143429186250c42236426c920521e9163e4668051009e012c22484510c6216548d5858f18de232225ad2df09b1108646088cd118a148c26e84b5117a108445b845b0a1617f2210c06d00d213ec45e8421119223342f8826311722314028804f00960f448cd88b30d2a1bfc34d88d90b22183494f84d910aa165c4078fcf0c62224422894b2896b233421088c904c622e429184dd0a7623649448c788843233421088c50a46137425a850909de147c45e88c1116e116c2fec7e3236112d621085fd0d9e1bfc46c804f00a21a5434d859109b2148c87a88570e2e231426e91ab116e116c641854c8843098c45c806900da14f427d4263918a148c26e84b504c623547c886410c7a13bc81588bd084215343fb87f30faa3fc4256908f06fe3e0a131c263096a23142918051009e13742fe84ef117a40ac7d585090d9e1a6c34a86ff2356164446c88b709b2418e1e593549f573eac2a6502b88ae23327d5c7f52142584c4604f91918a148c26e842120162332210c42111893e0e46c8c3f09b13d3e7048ed102c239f225ac06900da13ec25d84b511a2098c7a7866111aa1ad4a604f4f80d201b427d8f4f0a7e23627a7c26311a2231429184dd0cd22044429885710021c5c3468595235622dc8048c838a32217a131c41500ce01b423788c9118a148c26e8c8311aa199413188d11e9e211441f88011fe2204446c8c3f09b219ac83148118c3220427a7c8c92402108628d885e84c7232464188d50bee1ab42ab88c50a460144027804b119a183c22b8f8311b23e4426c86770b22164c2ca869b0c4657ec7218fc31e9e2244410842104c6204a7c8c5f721ea165cb0088549f07231446684571906235446485f700d601b461f84d90b72165cafd8fdd10421bb434f87151f5622ccb1b8f829907))))) (q (q (q (ReplayFast.packedGroup 6 0x1c667803d1a36051c0c081af0316063403d807900ce03a4077909b281d2ebe516851713e1258628c851b175d02162f185d31b0202146bf896119fa13f46018c9f082205a451189f10a8a4f646be94a11a35300e6c080851afe258467e84fd0bc619740038ccf007a19542e9855d0ac2157c65e804b011e51340188059081203fc67495671806136c1da93da98072fe4509851b180532f604285db0bc632f4225844f076a361432e92b7092932f665e80851b0219746c2849520f2107c2118d7b1af20f0495b50799b0202146bf896119fa13f45e985471a3652846bd4d8592c2001c66793f9034925862f1865d1b02001c66786550bb604046998961193e38ec048804d00a22ef40af8ce9089e42f4ab38bd1124d25860038ccf1a66028c4b085e30ba602142088cbd1afe36042ed8d7b08964f642a3841f172125864b080f11a3525860038ccf1b0a052c4b04d85810a4f726c1c0590a4102166c280849ac7051c88e4d338096539a4b0c1af1a351f6e0dc8d928f1315742af8960810b346c3c48d7b1b02001c66786550bb6178c32e855d0abe051c0d7807b01c6021465e844b19fa107c1ca817b1af2136c67484ab17891e266bd8d81000e333c2a48d32810b001c6678d7b1b0200f40a9848f1afa358c3c487db22661d2483c8ce9009a03fc6c19093011e021465e80d928b141e607e95670241360e01e804d01fe060c8c94d63800e333c2f285d3027a358c15482a704a6001c9fc8cce9a67123c6be47899af636040038ccf075a1394ab3878901fe33a23c4cd81000e333c01e85db0bc615742af849f2ace128c6748d79009a0e6c83c9092800f346c0038c9f01d24ee2003c7891a66001c0b08cfd1a36353632a93ea9a7f03bc9dc4d338f12358c08681f903ea3534a7f8d32800f36146bd87891ac604e40038ce901f2043c69f80df2472353269fc0f9008a35ec3c48d63027200d42ae855f0e7e1d143a490f1073a0e846bc9469072d001e3c4810d000e0aca3d8c5610abe00ecb2f40079b0a35ec3d88035223e1e246b181391a7e32f4021871d0e56001c3a2804d0ac2157c01f810f01ee002c07d803119fa02440528c9e9a7f001c3a287891ac650740c78cfc8f63036465e81831a35001e6c28d7b0ece001c06f80d92a76353465e8d3f0883080413bc2772159001e6c28d7b223e1e246b18139006a19548788049008e010c6bc8d3f197a001c04083b7077242b46be8d830d5209dc3458d4d0c5e0a3a003c0351b0a35ec88f87891ac604e48788043197a01246bc80070e5e1ec42ae855f072a4adc20a84411afa36042a4845f07ba0294a268c9ea23f0e741d683a12a6635f26c2cd1b01e24ee23c4cd1b223e346c88c92531a7e1e246c287632a761cac32a80e901c6327c65e8087014a05849ab8cfc8f13494c69f95511a9a07b46c287632a76011c8b0803502fe33f40c2818919d232f409992210f11554688d8d1aaa7735ec06f80dd1a9a327c11d8c171a65494e8b08d7b040642b492980df01b2353413b8cbca2c30e748b05253a4a60af467481332a7600d4a1ed0f10e9e504a929c203215a095caad874f0e72494c6a68277197a586c0608c9f082a107411d8d791a6632040fb8d82a4a7156c2ae81fb1b060b942da4fab84221a847d551618ab615746bd83ad22c235f4350943c9b0b19542ed95510572567c37e8d8505ca494aacfc1871a3555463a59550aacf127c2ae855f094a12ac6be8b1f1af1556e15e9551a82633a20f8c04703e21c72a9dc047008a34fc15e8ce8aa674adc6bc54ff84720ac28dbc5db0bca46dc8a354f18b32165c14754b58c66422cb385115a96a013c2ed85e506624454a5a520d874a4832a73c03d0ac2157c04b810100614aceb2782af056208ec95954d599ca33d42bc8ceaa98353046c45007a00e34729dec55b0abe4ef2a60cda10af2350a803cd110af2349a6a4cd491b85364e2fb8665200e480269acd790aca34d26a4cd490af2364aa5ac15b065551de6e18d850aca34e2a08d2331a4d056e0ad815d21252b9659e8ae52c7a2e2a185c19906154ee688c93b8a7b3327c1f28d7aa753156c2ae821127514eee93b8374a7530efc2dd538b8ac2157c0379550a6af05ec169535584be34429a4c20503cd45ee8bd8ccca60708048564d2f83ea07e469752df87f60dd2965c65d09354ade2ae855f09820e5a696cd2d0aca34fa95ac5fb0a2e1b128b4d16922f948e632a855d0ac20b3c13a92b6a4674f64687514ba46614348a55233986a145c5d850798196112a2b3d5f10acd2de607080828e071c0c5bc8d6b85ca1c225bcc70320f21c0c6e18d6b05ca2de283cd009223234a2381c6550e0648e483c5147840a42b2870c6550cba19640c2817f2329413e8048e1b9c3606ba804c55b0aba35d603d90089acf061c1674c818aba157cb1f4b798aba2de263bc52516cd31b62928c3896f32de42d2859719012de62ad855d18da31da560c62f1abd1c0e32a805921c20164827912b1ad61c0c5bc8dc305662b0407f803d1ace451c694817b030a060c6ba9193067e08f46b651479ace34a46af8185068635d2560c6550ab615742b082cf256e09d46af8291066e2b042cb8ac896f31c0c2ad855d16f22dfc2cb95aea1c31c1c352504f807e44ac87082b12466081c11d904f01fe4ad48c9817b228d4ad607292b5053d) (ReplayFast.packedGroup 6 0x1cf66db855b0aba2f545eb85992a862f6a29cc5130a3a2f72030c5e3000e04fc2ed80b70892166c32a865d179e3364248849309a2340466b83dd1a062f0c003855b0abe0dd41df94750e6e1cf43ee879500c236ac27e854717a501862ad855d0946152429c8bc7179201842cc8db69a0736246c58d8d0a9235ea66bc65d0caa13442f185db016e11246818d891b16335c7fc94ac9a07340c5e1cd951b32128c27e8bc29a070364a3a873d0fa252b4a2185471b55340632e865509a2178c2ed80b70892340c67f8d011a0a128c2a38bc499b303a466c8cfda306391a66cccd5000d2f3e6848bcf19b205946da8cd58806360a5e7cd09179e35a46c7813f1b3e0e8406c859b0ab6157c24884931b5a36d42a58cd70e7a1f4422f83dd06ea0efc66a4cd781b24a6266acdbd1b6a367c6d6854b0caa0a9c3548d650d1600625e7c16302d633642498db48b37156c2af8bcf0b3604fc68084031b3205949fc8cd4979f157420a905701d2107467f8a8b080636340b293ff19a52a5688c86a89517156c2af859b86ea01fc9fb413f8ab6157c1dd92de800702dc00385db0bc6157409f80030b3636bc048946f0896415c6c286551b5e041432e855d000e176c2f180b7012251bc225905709b633f402c8041179e335c5458d710e0605fc37e4a8b8caa041432e84db00b233646c781711ad208f40bf8d59016e176c2f2855d1ae60a1c1308a950a2a2a2a6b8c6d720f2001a66bcdb51b1a12ac6784bcf8bb6178c05b844b0caa24145e18bcf0a2a335c6da8d9919e220743a7817f02b61ce437e8d7115f252dc19487029b5f001c2f1865d0ab6174c2af8daf235a0dd424b94a1081d41e638186550cba157482b84db17a2413689e91409b6333646da816f195136be05b80070bb6178c2ae93bd0896415c6798d859af236066cf841d1b1d33ce003848d0aba415c32e865509a205ec675855b178e2f245e28cf30b2e2f2a679c007091a197432a855d20ae13442ad8bc7277a14242af8cf3077e501c5e785678cca159a679cdbd1b4215246d745678bee159a677cda51b7e15246d84ceb99e633bc25184a519d533be6c584ab19dd166e001813f016e001c32a85db0bc619742ae8d25199a0fec2258d1f20ae107c68e859b091a34849fa84d109462f1267ec55b0abe0244201921928b9166e2ae9057199a0fec68f8d251a4605bc2a3859b1925041602681048b37195432e8d81121a136c082c1050f610fee2ad855f07764ef41ba8d2307f6166a001c13f000e156c2af800307764ef41ba83fb03022fae6668d230b3705bc64940038302000a230c55b0aba450a001c13f000e178c2ad85d30aba157c6668d1f01b2000c1de848d2782064c1ba8d23209a347467083dd081e05c420e813301f2345c11e859b0f9a11849028d290d3616d22cdc7430221000e05b80070bb6178c2ae8003089214f483540039a3e34841d6813f199a04ec67e80d9000e195432e855b0aba415c68e841d17d61ec408284d719c2129c5e38bc91afe349c2cd80029aff19742ad855f077e4eea5f5c55d000e415c68e8d21027e33342ad855f192605b40b78d171a4635fc1ba83dd1926347c1d68ccd0276036401a8beb199a00d42ad855d0b7208141058d112c92343a5f5c0871a3e10741d680d90086349c5f592050472343c0fb931d226650d25f5c55b0aba2fac5f6859b222d35fe1b88d291afb1b34290413f816e001c02086550bb6178c2ad85d30abe12440808493027e35f46bf81811a42348c68f8cfd212638eca768c9306ea05cc1f283bf0766345c69384491a3a0a9c20e8d150d521a2c5ca4cfd9a3e348405b85db0bc601340288cfd19c211248a78d1c9aff35f408084930922010c05b85db0bc6156c2ae855f1b5a36d46928d9f0896152c1d680d920ae363c20e8d7f06ea2e7c1df8ca91b7a00cc1f2817308be35a43e682a7292235926bfc1010ba653b40af817f2a0135f624984910ab615742af83bb06ea0fec6be90571afe358c6924d7f87ba010c0c08d211926348c68e808701aa05cc68b8181054e345409e83a30066064c1558ce11a1e129c0fa92d90e421f7c39684e929861a243458d13294e349a6bec55b0abe0eec1ba83fb0926124405b84151afa10bc0c08d211926348c68e80d502e6345c1538d15027a0e8c0c982ab19c2343c25381f5000535f624886550bb6178c32e855d1a4a35f4227413f800e124c09f8d231ac62ef26bec17b09aa41aa5dec5230bc6124c05b85db0896124432e85230caa157482b84d11b3236ac2a48d80827f148c08080070caa176c2f1865d027e38ec0488051177a51bc0af84451af242f448289090a661c0a09fc0071afa12446bf83bb0ab6157c1ba85230922010c05b80410caa176c2f1865d0bca174c2ae844f08ca0144835849f09aa04fc04181e902f634846498545006603540b98d17054e0aac68a813d099e0ec46939029049d35fe291948f1afe360629186550bb645049b587029aff15146b18d209afb148c2f18509000e124405b85db0ba61574225840f20ae35e46bd85450a8e36526bdcb910a262f4a6bcc41f0846362239ac7350149346e3ac815899fb195432e8ce9809a014426b4ccf809648aa65ec14b2891327e3448708976f03fc8494085a55e02142878513176d300e00c850d0a1e2952042d2af1472142c4fe4007810a)) (q (ReplayFast.packedGroup 6 0x14e42ad855f07660dd41ee855d20d6415c02880b70bb6178c32e8d1f08964f042658d2119c20eb42cd840324ee348c71d854b172e33e22cdc3dd0bc6174c649840f28f6124c39695ef199914e62ad855f1a3a0ecc1ba83dd027e4af464940bf800e156c2af80bf077604fc1ba83dd0a724af465045398ab6157c1dd83750aba415c83583dd027e02dc39e817b257a4f5c27785b5276a32aa05fc0b7000e02fc2f185db016e11242ad80070a720efc2ae85b9016e176c2f2820f040a353c6a0828504be26aa29cc0b70bb6178c2ad855d017e112429c8d908acf010432a85db0bc6197432c855b0aba157c0289057076641ac22583752782132c93b81812329044e8c793ec817f176c2f1855d0b35018600180b7000e176c2f1855b0aba0ddc0308567022602fc2248da10a7328245038597141502fe2ad855f07760dd41ee92bd027e010c05b8cab074a14e464c80d703f602fc0bd813f191e1cc4646873b8266583a398c13f191e0eec1bb85db0bc6124465293d7094e28040c0844e817f035c1dd813f0082324405f8c8f25321cdc3a1874d0e6102fe648808b03f6035c1d280f1008602dc02691290282464c07b80ff191a503409c8c9b2082082464b8c9504be06cc05f93230ee61cea29cc13f077602dc02087db1922022c29c805b017a1cdc3a1874d0e62323c0269193103203fc64d8139191914e609f93bd194e14e412b9303192e099c64e81851922022c6478757031a32a23abc4fd09561d5a3edc13f06ee19542ed85e30cba05ec0c08c8f09b6113c65484ab140114e609f80b70082324404580c30e6e1d0c3a68731191e01348c980f701fe043c646411386ee0efc08980d501ae14e409f84611931044e2ad855f077e0dd41ee837702261cb439b947b0a7204fc2308c990182095c12f9147192d14e62ad855f077e0dd405b85db0bc614e2089c55b0abe0efc1ba83dd06ee010c05b85db0bc64af408985398892328c201807710ca50ac10782050a72354c12f8d428e634b3c07e8c8d283e1cc2089c13f0e86156c1df855d0b7247240f4820b1936325401b81130e423234398c491194914e62ad855f077e0dd42ed85e30bca1124651840310ca01dc4d5853928551c861d194aa8acf156c2ae855f1a3e0eec9de813f06ea324c1ee8033010e0354053872d0e5244cc05f82570ace451c688825f2286344a2b3c7430086349c1d2807d1a42124466692cf19c2159c68a813903fa1c822b3c2bd1a22099c15c8d1880fb0e943b780430cba1374a4884971a2a0aa468781f72332338415c82bd1a3251b4688406186ee000c05b85db0bc61144224806100fa001c691848d06ee156c2af8a070fb61cc42ca83bf280e159c50747db9a420ddc32a865d19c2135c2538a008e631574504855b140e195469390070b32283415e86a880fb001c03e80e919aa01dc0d7456b880650241ba407d800e000c03085e306ee176c05b8451089201f42b5848d0302195432e84d102f633ac500456b8bc6174c20787d1177a06046da407d86ee02dc22885e30bb6112443280070082464c08c855b140e016450786650bee219400380410caa19742f286590ba646540a0807d061e1b1c42388030ad606e482a824e80fb0164507855b140e17942e987db04a501861bb83a10006001c030873100f91f4632e855b0abe1f268c683748e6314242f183770bb602dc2288449000e156c2e9855f0e62103c1ba89ed077a0f94652854b14091cc6003850900ee4fda03ec5e30bb602dc228844901b2010c2ad855d19f201f40828ce1140e28244328e3b0f62333407b81330e620ef492e940c8e631424723407d8a12036422885e30ab6174c2af840f19260dd404383e5014e0ef43988d210fa2152c22f40618bc60ddc2ed80b708a21124030807d0a1a280a03ec5e306ee176c05b8451089201f229cc205050901862f183770bb602dc228844900c2280c288807d80b2283a030c3a101b21f22001c0070006018467c807d027e347c06c8af91a46059466684911a42152c1d6853907ba2e5c68e841d0f93117c3e4913328e92e5e06c855d20ae10543994539827e347c05b85db0bc6156c2af83750766112468e80590a712be609f8d1f01b2010c24684931a4235fc6668f1d1a4e00d40b18d17048608f476e95d880fb33e4649917b02d2124c69140618006001c030807d09262be2560cdc31582369257cc007016e178c2f280a10082195432e865915f2042c8ca938b171f01a40d74af9816e010402693be80fb01dc97f807c8a73107429c407d8bc6156c2e9855f06ea103c078918300f92a2e83c8db080fb197424b85d30bc6156c2af83751ac6103a03bc0410cba156c2af807f00fa01a403b814f2bc60dd239ec5e50bc6028402086550cba19642ae856100a241ac8c9812d1fde12448ca4061816e001c2ed85e30aba04fc030859ba0ae41ac29e844a80c3001c001859b027e01846c48cff151603641ee84031b1a059466984911b160eb42a5873388be1ccc3e440618006018400380e90ab6157c39e840325e60dd239ec0e923061cf23cac79517a614545f3473d8bc604fc2ed80b70892166c074873d035e010432e807d00d2578a3cac51b0a1e2f7239ec55b0abe0dd41df805912fe14e468286550cba1cf40c384d68a7314e45cb8515171d1cf66d5873d02aa2be4253818719e1) (q (ReplayFast.packedGroup 6 0x4ef40568496827f1a749d440f7800e01840018cb70226156c05583bf0aba16e468a8d1f199a04e42af855b077e0dd402580410bc6174c2b0820504163444687813f1a421234207808f006203dc08887690e8d04fe0238d1301be333401a83ad160d044e2ad855f01560efc1ba804b0082178c2e985610926044c207808f023200c2089c55f0ab602ac2498d231a6633e42488d21077e0dd41ee855d027e1d5c8188461192616e468e8d151a2605a40f48049074604f427440ab8096044c1dd80e7029202acadd813f19264ef46918d3319f205a42488d210aba1d5c0a48441200e349c32a8d150d521a2c52440ab8156044c0a493bd0cba125cb0c82b2829304fc0dd41139a4e02ac68781f7006e347c1d78113092234840a48d13240a1c9c06f81f10eca466467082bd182e34420f8c0df0f9a124c69184911a42152c23183dd07ca513464941498226347c02580410ac2157c0f880dd1926023c01880ff2472044c025855f0ac2010468f81f101ba324c047803101fe33842488d210926348c2a5844101ca195432e855d041a05241d98d1d200e135c2538c0883e302ac68784411a22039408984911a4234cc6938d1f075e07dc01b804b008215842af81f11926023c01880f701fe338409b871283e3344402384911a42349c68f83af1a1e07dc01b81f121e21f7c13b8d15092613ac2a58d2284ef349c6878d11006e07c40d9820d02920ecca0d8d1c83e31244690813d1a2a08340a483b3200e0dc467c855d0926348c1f2816913ed044e6938d1f075e33340898c9301ba07c413b813902763454b0c8d2084ef02ac68784411a22011c69381f7006e010438e874104ee4b1c67c42778882344402585610abe025c889803119c203dc38941f1822606ee05581318bca174c1274113999a347c02580410ab615842af80e1011e00c407b81bb026204e4099813b1a2a33846909113077a1234b0c869f19f20dd46918d13240a0fec089854709f612f469241bb8096157c2b08041011e00c407b80e1199a347c69380ab1a1e07dc0f880df1a26110468881b304ee09ec1e3911319f20fec08787450ece06ea1fdc16528ba348a1e3c4410caa0b4a13bc4410096157c2b08041011e00c432a865d1ab609dc085819505a509de2ed85e30aba0674096953083e3349c0558d0f03ee00dc68f83af03e21c743a0804b0abe1584020808f006203dc0888ccc83e319742ad855f0092011468e8ce107664adc9dd40ab9a4e012c02085e30ab6174c2ae85610abe02ac68f83af03e234540fe83c71a460fec66694ff0fa200d409c8d13240a103c06f80e1011e00c407b87271a4209dc34485ab281a2604a7889748b5705c41218d1684ef0ef468f8d1301be481469383af0082157413b84ef09f241ac0418d1d03fe012480385aa8e4f3454693865509ba1a2c354827687f70f1c69181f11a2a349c0558d1f0caa178c2e984911a421aa43458277047608e4649840f1a2e05cc1f289fa878f349c0f88d15015619542468d210d521a2c13b849329fd09de902828e83e3349c0558d1f04120aa41528ccd07f6348409d8e4703e2100ca2641f1806a345c1d785e50ba6324c12880dd02da0f1c0f882771a210fee02580410bc6156c2e9855f077a12340a8837516f2103a055c04b008219742ad855f07764ef407383750156082404181512bc502ae68a81fd0aba1d5c68e83a50092156c2af83bb06ea0f7409f8c930156124466694ff07f604e468984e981b64172055c55b0abe0eec1ba83dd027e324c9de8d230cba15746908497076204f43458d3319f205a404480ab0e5a1f7427584e90a8a127c692906b1a3a129c0ce8ce080c3000c0308d28815b04fc1dd84611926344c06d855b0abe0dd41ee84911f56333468a83fb02725274056411387ba347c69383af0aba037c23187cd0e86043c9678131027233840418d15256e080c8038a4680c3001c32a81130e7a1f6c39383bf00c11c9e664818b0e7a1c9a545c7fd06e91f6e003865d02261cf49de8497027e33246998db9195a05a4685473d808219542ed85e50922123439e813f0fb6012c0c5818302fa1cc437a8a8b230a424a3fec5e30ba603c49d047db9962330c0b78c8a8227001c089814f223a1cf23abc43320ad1cf624684910fa201042f185d3081e15842af8cc90096023c01887318cba060c0be810a8227001c089855b077e19542ae93cb23921a9a393d18f1b8633bc29cd3df003101f6078846e80c34f2c96a86a68007001c00180610a7201f22cdc5f10ff914e600385e30ab6174c2af85390b36051c249940906ea4fdc20747218caa197432c806701d246522cdc55d082a415c6bc8d810302063432e8655030e02dc02086590b3620b48ca459b8cba166c66a84968b3712342f185d30ab6157c1de837525ce103a29cc0071ac64ef40788cfc899710542979140817f32842118ca880fb157420a90570caa19742ad855f1a3a10742118d1f1a4a0eec9de813f06ea324c1ee803301aa51ec39687430fba02fc2488d21074601f467084d7094e466409b8a1903d213a42d186890e4e349a03ec76f192603540198043016e01f46938461236e344c688825f03da074c39081b31a2a0aa468740bf8caa176c32e8ccd092e4b3c6708145097a064c27d8cf9258e150c09c819f1a2a1a7c37b40618006001c03080bf1a3a) (ReplayFast.packedGroup 6 0x1c48b3807509f6127428486610cae00fc00d85730aea16542f786bf250a59144a145bba2ce01c401e804100ea1264aaa84fa87b724ac49e890b12a611d4a8b401baaae148caaa801b121e24c426f900b12e5006e90088490e2e006c8fc890280374804423880f0bee58142dd8942802f459c3138071007a005c00d804100ea555427d849d0a3e0f6c91d470fa2ce01c401e804100ea258c48e899b2aaa13ec49c849d09be19b42958509132600fc02084572bfe15344bc87f90ae615d440785950bde57ea386c50f218e584a34ec5ef0bee17ccaae89728b77299c49a45ab88ea4dda2bcc03d007e0c3c15a456b8be625ca2b3c5f30d8913ae32b867f09f61262210c45b0841132e385924488c717ec8df444d8cae126a1e3ce652a823aca1dfc3d108dd0ece0aa8888870b033ca5494be86af19849cc427b810e035439a961a837f06fc041835704f6033c00d8523070a07941cb8c0d088e0f442384385819e0cdc00d803f0a4652fc14085eb181a213c9709167294d09ee1ab80cf037e020c2919445288e09ec3864357837e020c13a81bf0106148ca83892112d2149c4a7427584ea24f4297890684f722f40af42758a5214d448541d58436181479241bf8a46541c0258051037e09d44919027066e075213ac5232a0e06fc0278337217624ec298895083ab013c02585eb0bbe0a2a0dfc1bf03aa075e0eb89050a6624220ebc5370a6a249a0eac04f009a1a1c19b82d2837f0144027804b0a4618a4a548337051502fe1d98356817300cc02193e4815b121432f405f8b4a0d02008c5291fd1001e008800719c2034c70d4011800e0044069800319ea017c67680d901be32cc673808f088208ec67281bf19c5017e008805f07fe360a02fc00719c2034c8c183fa802b02fc0014007802a001c069800306c619748c18498802b09ec003c01101a6000c32a865d015a001c0568cf901fa017c00a40538a2a30aa00accf9002200ec069805b196e035c0458d13047607c46878053002a01443c483b5077e118a029c56100b6157413a81a2802b000c68e83531a4e014c02e80391a22401c0d980150e1e1ed43b6943101720752056c01100060d8c2ad855d015a347c0eb87b100b6013c0288cb701ae344c11d81f12822401c4b841d7800600440568d1f294a040405f41138006529405fc363259502b606c80df196e344c0ca83c680bf197408c810a800f347c06c80df196e344c047844100b608ec688810b1a1e06fc0038d2680b700ec2b0855f199d004605f80db015a159c23187890022353c67380db1aaa129c001835301aa32ec68986550bb613a46998cfb01fa062c0c4811309963562008d239017e035406980110882446465b4011a472159c0f880ad08c61e2405f80d500b6017c02e80d3000613ac2b58d211a22401c68e8353094e0e1422687b30022075a2b5c56b259233222b5c20d0caa176c2f2829f00b24ff4aab870689d702fc06a865519c213ac65944638caa197423184d68acf02fc06d80d501ba347c6608d5308821954275c18905a502b605f80ad01ba347c06d939d1aa502b60699183078202fc06d80d501a632dc68980ad040607c422090071a4e34740258ce10782034c00183630caa19742ad855d1a4a136c2558c13126648cc1b4820729fe052c7c143fb80060d8c9ee40bf817e328464983fb2782062c64580d919461e24231c3b527ad0fee05f8ca11926195432e855d0abe13ac26a83fb076e0e542318c8b01ae4e7464c446380a2324c2b0855f0e62032c067803100e6118a275c6550bb6178c32c855d0abe1e241cd91970896213c0408463a15a4b2205fcc8f0caa19741bb83fb191a03e4231852309b612ac291800306a60ddc64986550bb6044c05f8c8b0312132e37e84cb0e0513a63d3800288c732a464984630316322a231c3fb1926034c06b8c99035e053421bd4ff05650fee649827b828e034c0d7400785a6083c01d86550cba15742af827b000e0684a30903b0296135216dc7630f020b6a089c05b00be044a1dfc3692471080e219820284ef000c1b18d350af234b2101c55d0abe52320f8c3c308c1044e089812083770d4c1c041498ee2047a089c74f0f5e0e02056c43708dd02ae69e823b1a6d01de2ed85e50aba158410181e720820adc07991e880c301345db40078bb6178c6ad81a10889000e00380ab0006018403b80e3035d01860558003015a01840898006827f1b3438541138caa123407191190d52176c2ad855f2812501c382818903161bf2001c007000602ac0568113027e156c2af856b0006001c055813f277a33040a48cb10bb6178c2ae8c8b02c232d40c08cc5089633cc82b841b197d044e09f93bd091a052465880410cba156c2af94090ace0dd465f9277022606ec0a09281196506ee6608cc70aba06bc03c806701de426c65d93c3197104fe0a4813f19f9052624993ff027f156c2af807b151502b605580070ab6157c1df8375015a124c3fe93fe81ef03f49b040ad800e000c03080ab015a03dc1df8461027e010432a85db0bca35fc0898287228e0b32089c18502fe43843908b8e81ef0efc09f855b0aba1244246869b25ea32c466185bb093e08149e9818502fe32cc9668cb4815b02ac0308007077e156c09f86550aba16e4102818305a102ae0308003000e197465b80ab077e044c230813f01ee)))) (q (q (ReplayFast.packedGroup 6 0x56b446140a98506199412c883f1fe200442f983df084202a42b588bf062a43e22b5c259107e3fc4008929f21ae00f402085292c6256e43ab88ba88434a7c01e804110ce21aca0285292b7221f21efc259107e3fc400880010e8e227429490e88153096441f8ff1002222f405495b922ce15aa141c03f202e096441f8ff121ae0044000807100de01cc03a8955128221cc94f96311262232446342598842142400885f30af100ee020828322ce00ec423921f03aa482c4bb403b80de01d400883dd08e200ec141845b0d761b5c8b387011c1201047dc83df007e3ce46d1860d084214243b185f30d5e000440788150c6218dc2ca85650ae625dc45082590f451d8e22d85f310aa214440787150c6e1b14146830f2a110a0e008860d0dae00f4020876305065014495801712791d8e000889f0842142400886690cc256fc41f8ff11ff62372210c421077d1cf628b845b1fad108639e803d0082127426e8011280a02a43b18b2912561084492476390ae420438b933f12791cf600885f3007a010439e88f5077e5014478929f11e6214428687150af315e4362473d808201bc01d8075081611bc39dc3d1299d15ae008860d126e45b44a344eb8ce21cea008d167051e19843348001114a186c39e86d7007e01044ad91af0ad620fc2ca8ff10ae61b6c00889730a5a13ac48a4757a80a233a3a3c001007a01043348671114e501444c435f842a0d7a39ec00100de01cc47d829f007e405c4b986650d3a0004452803b049640cc18790f911951cee29686da8e6b43a4398d0732b7d1c9e42a880f2bd11c8616a91688e2700fc02085ff0ae90ece7f986e0870b18343194001a2ce000213ac0450e75075633291ae815302a44958529124902a629685331279005e1e6851123b9000603980750152158c2df800103aa23d405487130cc6005c334807100de00f4020807300ea06fc97088f90b3243d442988010d1a442426e918711e1075613a81d5002e1c4c054807100de01cc03a81bf0e42250a13ac93d03ab02a4389801703aa0ecc26e838504ea4a244ad438580e201d4054871303aa0ecc27d84dd0cc6005c33487270d1a20e4418880b1fe20e148698956870b005c87a90b51036209c291832106ee07441c247278b2a166492689568767198c00b803d0082127428483cd0cd212642398477125614cc8ee91f509fe184c41890a912ae215c63a41d5802e02a438985290e420ecc0ea47218bf218342d2845b266256e20eac993063e07521d9c0170a5202a438986630cd2158c36b807300ea429c8d29081106a43d448a85bf07651c4e00088fd002e00641df89470a1214a41e6828f0c1a116c8ee893708ee20243fa87f321423fc4aeb870f8c8e43a2054c03f008202a49048976815300fc02080a92412254a054c03f00824824054456b8cd200f40208661243e211441f880121ae1a3488484dd093211cc23b95d7124902a60548001002e23dc4b9860d0bea116c318881f1fe225041edc5292b7102a601f80410b2a15cc4bb89730b3a4b844b740118a5e2042000c0170dae0f6c382801707b600fc80b80010b2a004405489790b324b844c240a9802e0004008803f202e02a44a985a512b502a600b8001002200fc80b870f0ad600fc80b80a88ad7005c2ca856b0bee16648a892e1122115ae00b890f0ad64542387c0110b2a00fc80b86d7015214343fb84eb126225cc926859d12dd13ae2ca85a50b320ece49a924d0e2102a64a185a5128100462ca83db007e405c00c89771336199400894f11306493449b883b128d00461ed899b007e405c4bb85f7003224648a88946800301cc03a803f202e16fc1ed8017007a00ec7098e87000200644bb899b051e17c430680111fce14344a3401187b6266c284894710fa14a40b090d8800300fc0398075202e16fc01e8e870076384c1ed80170002256c4c989730cc217dc1df85090d7e250c43c883f0a5205844c54001807e3cfc01d8e1307b6005c0008963007a3a1c01d8e131296220c00881611db606047984001802e183433483dd04ae19841a083bf0a1256fc846884501b607cc14a88010efa1dec34787650e5600040544017807e01cc03a801722ce0ecc48090170b7e1c844ce83db007e405c4bd8663132e26744d084eb077e1424adf884510021c3a1edc071007a010403a83da876701cc8b380750e26581c2df8721002e26744bd8663132e13ac38788332142005c4a783cd0766144c4444721802e459c4ce866b25c2261a389c017129e005c4cb9167133a268433084eb00e201bc0398075079a14446318845107e200486b870f0c8e06fc27f470f8d1e16ee16a964e89d701c4037803f008201cc03a85950b4a15cc4be43bf80e200f40208075077d0f6e28f83bf893a4d2c24d43b380e601c40378075037e005c281815306560ecc46b401b877e104200bd167002e55d4038803d008201d42754017a2ce01c401e803f008201d400b870f0b7611dc27d849d0a12006c49b8919128e584c8548849240225dc80b85208037005c3878661007a0104038916700ea16ec23b84fb093a142432b803f07b6242c48189070a4a469c476901700350f6e2dd865707b6148caab43db802e1c3c330803d008201c48b380750b7611dc27d849d0a1200fc389892b127a0f6c8d3901711e91c4e00b870f0b7611cc23b803d0082) (ReplayFast.packedGroup 6 0x9ac8438638921f1c0c2f68607263111f629385290a4a148c4878685122a1884a9b8919154642cc1c8812f03c61ef423e84da9233079419b821b297d2456293852917a22a5c488c337025e4992487cac9183a26240ed8bf092171534ab28630921317cc14890cf0d890dbe1b781190061241e017836191860d82481c5f325064a7a480c5c309fd23fe1e691dc91fb184c8b648fb862e145436248f986260c9483e885120221c5436186431ffd0fae0198039079617d422a83ea91ef0db484b908e91eb193c18048f38a2a1b14478d05f2c2523b6300821f063225fc0e7933727551e1e09a811f0f0e20da03bc085111e30ca000c00100ed23ae000909a80c3000403048e980023e0a472c0012229056e000815a91c3000487048df8002263246ec0012a99236e000912886d300041b448d78002503a469c00112b1233e000933884570004115447d800211f2465c00123292326000919285cf0004173481980022062463c001216d0f4e00083d29187000486048bf8002424a45ec001208122ee00090468063000401840838002020a271c61b09c50a0e45d82831ee60f8c7b4428387ce0a0a45dcdf31be20f846f748b5826a20ca458c665221922be35b959683b700040ed48aba3521402453c289284d2296b1796709147189c30f81e685f3491417c48a180020f04882411f826a047a22fc41f0a8e117c7fc9450913f149453342a1806e0a823ecc6150fb100f61d6803c913b1a145f948998d5a2cc2271c67109c5225e358962890d717c443545ef88aa17ba1dfc50b077d225635c920691270f0c8bc488f8a1e25820f5c1eb258122261e893ce8f63189c3d841bb873e06ea054c3d90151220e0f5947890fb0354b0d47d788ee1f5a43cc1f3224521ce2ef95bc90d7182c87948678d6254e241cd5291dd920ce01c91da8287013c0a148278bea5482404c13301f212ac00793f0807b152401e47fd862a46823efc3390c4e48f23eec681025e13bc29f90da8f630cec11181df0f620a2a3edc7071e5d1f5e028804d09de19e426b47d1894e39123e6ce99083a3a7a3e1c05100963c6c712841d1e251ece2a58f1a888746c48cf85b6887b110c21e85ec807f00040288393216e00fa3d8d5070d02067416947a78f8e20a23cbc00120b2437a3c0c00113991df6343937a8ef7290c52c89e914a2536c4dd47719bee384c3458e0a801f1ce43d780bd001e0e023b6c1f304ba51e21b3c353073e0d9a3b4c4770cf2457a3b2c07b00f216f23b1c66d0c1e0dfc2ce87578af61f0c2124331819e18a419891d2825b04b426d474787824c32390c03500663732389c31924b51b1e2f8866d09be4de234ec4750a62145494246918cda137c9a946498c1e203c3e284550fad17be1e5860f0849173e04b90188b77037c26745878f0e048a2c0c26104be3d1a218ce2f1c52097471c44218842319428c8a588843145c28e8a3a877f116c8d8852521ae1fccaef4365805200b40af435f9e160d0c77c4347878212fc2c3843107310bee1d4836484a7181c11080b1049d048604b815e819b04dc09040a9844e0334050407588b6115457d40738f22440c854884b0a0a01c62e186c480df00040418369041e1a92020c00101e640a41b486a4807f0e4ca1d83970b02112a01ec13b094a13948aa881c802317442f082528003593c008803f11d61adc8b388e50082158c03a803d0c9219ac336800111c2236c190855d23c6187c2648fea807b45dc187835f008219942fb803d0d8e2114400916705aa00fc472801111d60d7c020866511ba471c34888e109be40dc23b88da807b459c1df4001a2ee0c3c01f803d11620004449821506be0104b2182fa808300fc020920b11bd00fe000807100de02a401f804122ce01cc45085750ba21c2c273407386be01c4000803d111e459c453964f05aa01bc43f8897062617dc8be88451002471c451903708e622749bb889e80e30d7c34e916700e601c4147927510f205544a1407180e201ce8bb830f22ce0d7c34e803d0082232c467920b2842231c423880f29ad01c6148832306be0c4c34e80730d82190cafa90250f2e01c2039c84b0e3201c62dd834680df0d7c21085fb00220004457803d11ae0c8c038806f008201cc03a920b12fa1994444851d234605544a7442180220004457807100de01cc03a89010e2625f42108291132d10860088001115e00f446b832306be0c4c390964e807b00f401f831905690efe28483be86bf459c05488e912c610841af88ff000222ac0378075132611c4385845b05223dd2210c28d01520d7c47f8001115600444d08041241625e42ab85f911d245dc187831911a60c8c1a587972b4a21fc48e435f81521c4c4c980a9000222ac21080a912f20004037807300ea459c4cd85bf053e1c2c1af45799c623d8c1338f428ae70a44778456b8d62173a1afc5a51ef9096695c834a802302a4008899304b20d7c210c29111d10d7e8b3835e87bf058475e435f8022266c47486690022264c12c861b29b63fec4bc8855101e00fc020955d0ae617bca6e428387ca3d9a12cc001002222ac054c00100de01cc18f829f2a1100ee194835e80230044000803d008200ec12c883f1fe202a444a88f5253e23c4a0288fd0f460ca445e88b48153096441f8ff100221834000803d008202a444f893d22da24aca0288bd0032)) (q (ReplayFast.packedGroup 6 0x25046d984450896307c0a7848f091a0144071818325ea337c6c38cd1010601bc67b83a703d23584022813301be50f23a4c74928252f1e097865b0ca62edc26a8b97177a2f0c8c14bbd977a36ea5e1c5e70baa1ad4290848d24352ef62a38dc0976f36a45cbc6b50d6e1c1a5cac35326292dfe2e985e308192de620e9475263e06ea5a9cb531ea607cc79b4b5383ea07e47994b4f9eaa3e043178f8a96630a3c22d84571729135e34184d69637058c0b38dcc95fb438c72f400b84be002a404c3a108362022052cafd01492c1e09b930a958f2b1c5838e0f07c23812583c3e307ca3ef237cc6ff0cea1be436785d116212b1e7dc8e0907ce3f5a37cc6f9029a1bfc33a86b5160e2c442e885db0c3e1b4456381af1aea4c3c3514b118dea063437b4b0786c6000c33a86b523012c06719841d1edd2be6254841f083638f237cc6ff0cea0cec6b386f8959307d40fc8f3487bf0f7c6fa4ac7854a15d23f1c52709be1f8cb094aa793b646c44ee4a978a52284a359c6b3042a1844a70955e9527275c28589dc95230dac0184a8b88ae183c1e7850d084a43dcadf4a678c2a400a524c9af136226a44d589ad088626d2523cf2b02e637aa4e6cf2b02ca39a24d0c4752382584a472c59d271d22564728894933b17d440787bb07d257dc318499b8aba4d724cbc623247523a602588e893271a6424140f7875a03da4c6c13b027a39724c5c5e30bb611221c1c41d28ea4c7c1c1446981da0eec234478181ce012c0a8878081770c5c8fa883f017526262998987acce17224c2c6292c3d260e70f8ee104be3ba24c0c5d30d9d25f650a8533144525ee54d8533154925e65888525163525de072808292eb036c06b8de3031637224b9c9731c1a374c0b28dda92e725cc769816f1cad25ce0b081691d0125c6026804f059525be9cf81ad034e038c0414969809e081404149638a5223d442890f492c32154ad4495b82da399a4acc46d2b99255e55984551519255622d84531415254e51a89f308aa28124a8c679221d01d603a9257164101d603a8aed08ae2b9a4a7cebd1da218bc76d494b8c1a23fa4a3c1550f5125065e889408d9305543644943a88a511c0af4941a09a2f7c61a48f5a02242840aa88ab0a02173447a46bd8b86190435e84fe927b116c943493985ca1a9249bc21506520bfa0e6c31b03991c362a888410d890ece14683b2892b197c24a83630005194629884570e1912863369071100219442bd84a10d1924d633187f1154d24ce972872c926319d4883906d0d4924ae03f92108423082c10882b2924f17d422d95f8924b17ec9ba91b08e631cc494f49218e0e1a8a48ec52d0a6630ca1c7c1e5071d24562178542921f024c96d490b8066036c87848ab8a1e4442426c5292511204e307845712151ff607e81588f3308ac86446c988fa14a48f841498c7a191c28a88aa81771b1436185c10c7a43aa006c52908fa1b7c37090a924c1002e0f693050e6e02ec005800d02910e3e3109293071e033c19b828b044e088c018812b2a3911fe1e6851309fd11f636488570a5211f4ad486d70e22434436f86e10ce2186c23f42fd8c9e0bf2364c52910ae49bcad4828e88ff11fc5498a9d0a0b14f455a447f83ca0cdc95d447d8c262132215c6ff25d10e2609e8b2e8697055428a87fc8507055428a821284d708541898611052217cc134878f108e57d40eec6432ce100fe291803f1666148c01f85270a4a21fca83868117922a445a7833b2af2320c09785db09b22fb4191829104ca2fbcb0682cf217611fc17081e7004e07740af8a0925d6055475d4265864614341898908807f14a401f8b7f08fa00fc2928529183a31f464184d9064608541488a4d02aa0c443cc834a822b07fca97403f88fa00fc294852717a22d4c5fb829119062c041918265022a45aa132cb5319062c041888a10822b4044a8c85270a520452109c3132a32440c039884b0c821b0a0eec6b5025e320cb28949b034d04560aa8a10818f14846cb403f88fa14a42928523022a095c55a8ba91846116c2fa8b5f2abe20843dc8ac701460f3428583e906c60a443088213071e0e2434286212a6e1ac401f84710d9207742c6820f0b621c247ba403f9752308c22d85f516be557c41087b9158e028c1e6850b07d20d8c85087030d62031c132930d01de112c2f3865f08e614140a981a9034a0b0c09594cd007d09960638c2316be17d422d955f10420a44308826b1aba38cc409821504ca2c441968f6484d7308c5af82910e061c1c35a860504d617b4128842b0d9a0a0a135c0c70bd60874110844b006203c4095826b03491b26238829f1eea0a0c6a887070d9a204c36495e6822b11f429185290e06095c55a85251846084c1c783890d0a1884a9b905111122d7c148890f01060a7c30390491622245438386b5208a087411081150061245630386212a6e3584822821d044200c41358ebd02aa2882487cc2316be0a4434281dd0b1a083c10585b10e123d140f58f348f7b4074a28411585c60c7c08a82b085eb1ad48a4426b8e0651fa109d5470c424a4c0e88595156a308c17a83d11112113c22280b708a22d7c1358213042a1ae4588421388a21654487821304d50bd612b87bd2a8e1884949820505ea1a14a9b89150bce518c4634915888a0f0c99747bd8c421ef417a86852a6e230a135c2910c22) (q (ReplayFast.packedGroup 6 0x368667d8f2a997f32fc77f4d9f8676068a6b2cd651ee5363e92885209ae737d4709862f1c1135a66b48d8f01020a246b94d9980da01a427d4d8f9b1e35a407a88a71af2544c9894d8f9ad24c026c6ce6d1d0e18bc73e4d8999f6362a6b4cd69091e35a433a80f50d6e36226c5cfd71ef218bc7f34d89815a174c3678d8799f636e2696cd2d1cc13616b1d8f7c9b03189c91d4d7f852209b26bdc55d0ab640ac5604d7381ea4c5a69eccd11fad255e7728f2a8b6301dc79545818b62020a218c9570b0210c469e8f5e9ad335cc6b4833b09f213dc4b486a126b135e681c8ef09ae735a435080f500f20cec4988d71839e45926b4c0f5127133ee03b8084975f2ebc240848d19f5359e30584d8924b14344924d659d3a3dfc7a58e3f1abb04d40054d5987aa0282635cc6b28f905ce0b581731bad35562d4851b0fdd354e0568d518ba6178c2044d4f8ba6178c2084d43891a4bea21bc5df0ba210da6a0c15b0cbd2a461e98a9106c133160c38c9c975f00546624085810a2ebc5114d3d84ce3d02447c69f056114762f2909080ef223c03b851d0a2a2eaa69ac1631d6534b60b28eb096ef01145bb4d19809201147454d0f83264d12680c1b511452f7611f917081eb03d45ee8d0101ea1204acd85209a1320cc68e4bdd97ba1a7ca0580f49a0b1adc32f4bdd81ea2f742478d038d3e0b32680c51f0e152c6e730816d1bc52bf657e8b1b2ade394a5eec0f509022f74acd870a97bb03d45ee8cf5891e496a040c08126212f765ee80f50d9a120435b870b0d2a33d419d961c8aab1fbc2d485f30aaa1b1267ac5db0cbd2f7607a86cd17ba13dc3854bdd99ea03d4366852107a21234303840d08ca1b94376848f0e162f7427c82b3039220b40414cf58dd21b9437680f509021adc67a92f108de22a40738289247a1a7c32f90ad256133f68bd8c9299eb1b9407a848d09021adc67a8cfb8c0e10342f1865e99eb35f407a4cf18c0215ba65fcde702ce3aca07ac87f01e9262e6918d1702d633e22c0c581086108b69e0898a82871adc24140f5997e1a5434f822d0dda359c11686ed028632fc34a869f09ee1adc07a8cf1092233f2678c4f70d6e005424184670c0e11bc03393070936104423d8cb507a606d495847499dda1d2472d40f5828632fc27c869509ee1adc07a8cf1092233ec67a85d30bca178c204824d1a8e513471d957700c20724057944499eb12149b64cf1997e1a7c15880f5828632fc34a869b0d6e33c465f869f01ea0b3612182b281eb32fc27b822d0dda050c27c86950d3e4d14026819d01ea0b3404181ff056508b60a18cbf0d2a13dc35b822d092233f467a918301d233ec05685d30bca33fe155824e99fb119c98386070822178c0564cfba40602b267accbf045a050c34a869b0d6e33c690280ac886f120c208422d867608b465f961d0392070c45192ba845b459465f4143997e1a5434f86b719e21bb4374843719ea02b411d822d028604646798c9c99eb32fc67886950dda1ba421b92410d6e08bc11e80ad028604649a28cf3832606744644437997e1a7c21b4cf199e632fc92d8cf119e71214b264cf1997e08e48b24cef8ab602b2120c231048217b2676c10102bd339e2eb921c99c71744ad14cd993ce58ac52a4cd7866a06aa66ac0590e150d6e8f2835a99a71adcab84cd192a6255422b89ec999f4f9c9d94cc9876e0e62663c233241d3316241840a99830ef41ba4cbf84fe1c2a65dd273297613ea202c405089932e604894388ae308dc202857086b71adca8694f306b6414a207c607081d1d260b78dde848f1d2439f4235848e08d265ac5d72a6932ce19d8c9c86c30d840184cb1aaca18da63fc69b28bd31ae34d8ca484b7096c13d47ef8fde31fc6354ca5878a43ba5f6d1cf078a2fc25bec65f0bca32925bbc04917d92dce5be8b7316ed32ae2ae85b5240932a601a80370066373a59fc45708b62cfa653c3b72321329614390ac994315046ad4c9d8d020b3a5bec5a516f92f6e070808f17b52fc62de85b5041655824d2cee91de60d1477d43d78c4a112c22383d7072d15962b289a48ae30d8c0018243049208dc2b883590bd9159606f8bf086b70d6c1c94065806e15941d58064844b0894199828a91df116c22b88ee9937042c0184c6981ba37aa598cb310b53312400c45a7874e4c522d0c5a90b4e168463440a59c4e37ac04380a492ef012c4bb4c99809e020a64bc7070e1619d4ab94745840e0834156472f8e7e1d14899872f28a21154a3d4c95918e409a648ce1d01aa377a647cc8f01ba03646e34c8f9bc6035470f49398cf624e21d2c1fd074a5032646c4ab2849322e02580e10105269694b89a51c5931262ce8c4896632cc42d28b928c770dc404146398c76170431c4c7d8be61984a5a40a59bd639a40528e908037006c2384c758baa179c2074c1fa2fa19949514c1d826a39425f9cbf31e05304e311953697e70d1477c4a8188aa2d323c1c7830529255e5408957150d2fc606b8e1e968f2d2c8ac8b4697df22bc2ed86fc97db010c70b4bdf81ae036c6e34bdd8d3e1c2a5edd55701a12f5e09d81331d192f567438bc71d552f4607684708f0f03f43c34bcf8a1a146c5174bc98a5a14945174bb7976e2e5c6954bc789f6127c40e927f259d2ede5cb8bb6977b194c1674bb7976e2ef45e386b70ca6179c2ee8dc10a92) (ReplayFast.packedGroup 6 0x47f41828191285a0d941ca429597de399414a8491086205ec8c194a100f2102c5638d7b19f615bc25f8e0c88630a5423b8bef08621cbe02684c31a8231b46c38e0c88630a541558491020213bc7328bef03560c140af809d2416093c72385d508ce4e542da8d88852b13bc73284ed08ee2fbc73d817b02fe0a5403c80f10e5e373c3b285bf0d06576c99a942d297233ec81e8430852b39ec0bd8e6509da2fbc24f846f052a2fbc7328e7b02f605fc276846f0e5e13c46d98d648e5f39046e68e111c961cbc71f4e7b9cca2fbc4ab8e411e5d39965f784bb030239946948e0c9ccb06040c98e3192ae38c214ac7bd1c923f9420f8fd68183035c060914505291ef67078e831c923a9c3de881c9cc30d7c7784e5b83324d125f7cbef032a063c72d8e5f89de1c2272ec0e71f85396e33f82ce9b6f1ad418e8db697df396c0c0817f08ee13bc384867f17dd12de2238e51096d396e2778e57aaa61c22729c67f0cf21c22728c5e30bb6112a6dbcdb702bd393629e84469a831ae46a04e478c0e32d42084e419c82391c50885291405391e293852f145d39164f589d90a5e277a720ca3b140a14d4511400b9de2389c06b800a8ffb022c3fe4e3f9d0a4b3c7544e3d9cd2389c6f592d11d2138e695e8e4c9c6339a49408e90916b3be47788e911e2a3c340fc88b49c5f389c95e8dea9c5b0f44a7a84449c530244712c31902bd357e6af8d611c0a02b270ec9df13ba14344f440a582860292706c2ab015a381e2ea85e9049d381632a86531be5167e7ed859f1ef5380e62b85151859375e00a93af0936196c6f94dcf9aca362a6e6ce7d25023a8a6ded01712d2492c0db8dbc9acb36340b78d729ab7350c4444c6d820212446a7815f015a027c2ea841098d735947ea8e0d07c63eea02bc33700ad2fee5fd92a518da31421c2d07f21120e12596c55f0aba178c2ed8b2c932f2ee45d5853317390fd636586b5289a0fd46358237132e41146ad4dc79f523ec47b04d659aca380c1f08e069acb0f941f38fb69a6b3cb4777862f1e3534164dc94af137915b6303840b263615b41274aad8a36143c5564ced9e523ad40b48de8999327ac4ee853313b52f2614e829b01050e9673d8f811d9e39047ec8fc1027203ec02183a4952f2a5c51d8bc914412a5e4be8bc9152d32ee973897299233c0475a816b1e5132366468c911cca05ac7294c91991a381469a4c8d9cbe381477f4bdf9eb23e843178f98967f3ca475a81651ccd10266a880ad0baa179c20444b18ce21b6c85c84b095032cfc54049638a1e258a598c9a926d226c21e3c3c71662375c0b78e52966305a40b28dcc8f331e6499d4af987b23f120e5c1cb2641264e58985111649229e9a186368f9305946e74431886235922d0cf911e5515be7eb8ea71fca3f247de841b191912d60488cec8953387465d445d878a15bc2da444d9b1635cc0b4894e88270f1487d440795f212d4254437386e639a21adc0d901be38ca118c5f30bea27f20a1cbdf192103d676b8e8302c2383a070c0e101ea4ba2070c0e101ea050c2ed865503321bda0a1c68102861214682414381c2050c07a82310332441c989423181c2104c048814301ea11349f782890302517496183dd080e15046bc823101c2050c02a8181032603d41ad8cc91cd23cc47488f1f1e2a3c342d485a10266117441947ab877a0d6605f8359089111360a180e101ea06643d5844d1b8e050c20983bd09f6054400a82b1077a1adc2b886ef0905104e22681430f5603d42a082890826139a226c0e1033203d40708143114e264c0c08931220e4c4c2a08365089a12348e78f3116623c7a226d1d90d9e174437b86570f92113270ecac91f1d264e07080f503320604933893199f64dc21b9c1711e05050e07a814307820dcc577930686e7264c3508143078219d407080f50d6e15040cc846708de4bc437b893120120dcc6a98e1789024cb24c9c14301ea19d435280e10d6e15040cc84670dee176c4c9865f0902354a005cef11c4e3a440058ee69b6f0164a3f41439c2e03840cc8db701ea024433a86f70bb61adc0a1947f1b8e057c70dc4812675050e33a86f70bb6050a6dbce1701c203d40cc86751b6d385e070867501ea066437b85db0d6e4c3c33a80f501c2066437b85d10d9e36840c080e09c0b05c40b28eae9be7181c11b85ec9be304cc09c8e949bdf0f44a594de3846e4c926efc4910815376e32e88ca9bb34d5465b49cd939a3ae26e9c607081e12342064dcf82de05c46ec4dc982c2058c6ff4dc7a9ea113437b44058caa4c942024d559aaa333a070c68101c132ee7c78f7d1fba3f347df8eab026a037c41940e1867603849808cba8827104c4394cbb81c203d48839313104a1eac65d8d789b6b3aac749862f1d45367e3178fb49ad3181c10e824e9aa71744af240e189ee1504070846f0cea35a435b8d9f0922123c6a94d9f81c236d407a833b1b3d36f60358a909b3f13e427b90dd010624e4350820b056503866da80790cea03d46b489390d4203840cf86f71262405c680935881c303d46b48d9f00f213e433a88e9034203846dbd62d0ded36d607a86751ad22c448c18d438bbe174407880e91a8536ce4b482ca9acb3dcc6b280d71c7d36c606b8d5c9a87350c90d4a8195022d126d7c2bb0d4936b66678f3097e72fcc7784d2d9a5a3c626d5ca471e05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c2778729010a15b424685750eae1a0c0534757811e15b423b87568aeb4b0c03c8249048615d49254757a6760244695949a8adb021439484ef091e15b49778ca5056515b6042872909de11dc341856d2c1a14822b6c085091a123c426920b0ad9023e3ab808e909b123405386831ba6179c5d740a78b6a17fc22e408f8e520214277848f109a11dc047944d0a42029cb06408f89e20f1412180b3202e16fc035808e909b1ca41e2808509de123c09784f10fb33ae47348e9122e62f1a073c0e7284d1e5e7868b791e2917767348deb1d72177474847298f2e52843cb80850eae123424f812f0782123c98487291d211e5e09787968f5705844a747978eae36d4042849f091e36343c0c81d0e961d0421b475789de04fc042400f903a003c3a747298e4201146f58e691e623bc47868133103a07ec06d88d88bbb207489394568b67455c223458f80060d8c9838d4f08cd15c6704816f1cf915be4ab8cd11e3d15b62da924b25e2081485945058c1a22920c4c18911c1136e35887d88983080484c44a98d62553a22ac5f7183d113606f8974813f027c0af44458be657ea21bc133264d08b61168e50885b16cc0e5440983fe3402200c9710f2d09a6308826880830f040204035806a57621f8c6150ead064602692b2825b182c2c740bf97d211545dc40a59b3e3eb2047c2110105021604282a7011d025e67d85a11a79023e042808f012e038c88c4097810a023c0528c6d012d02966368e5d08ee039ca1393350f02493421c842d09de375c4ab8dac811f021400a808f2b220a94703877c811f023c2778e57012f13bc2768477010a35e48e292d7272a476499a8cfb1b75023e0428477012e04b4047409789de13b423b91c525ae4cd42828466811f13bc72b808f1b42021423b84ef002a395c4ab83dd266a02fc04b80a4817f10549268ccf1c72384a052c47726da1df47208dc0812f13bc2768151097612e425e8bd5199e1df42ee858a811f11dc8cd91d90d9e119c24d85d10bae14f405f844e810b021497381910922021427784ed014a025c04783f10d0612ec25f84c3014e0fd4a268243049233c41ee856f08ba355425443f1832212440528409074b0e9467d8dbb1b7202b21d2c6b5130202b2053c4bb09860692047c49109de13b4278847701da2f441f89307080214f41d2808f191610e42198243274638146af823709b603fc0cd80611b7a0d7c053924d16e637121d2c53d034a130c26083a5151e113a0c8c08525ce02947958097014a273427784ed09e202140c883f51de238741af8e6903362f1c74843f5a33651320c8c097014a064427784ed09ba0fd44e68ef11af211dc67d93350b6a16fcb2582051c3a40f468243f5814a35040424191810a11dc096d3af0935029e11b9428814b2cd404292e70d6a029427787090cfe113427787090a7e19fc27684770d6a126c00a80a717b60fd43128570814f13bc38492e72aa5029604292e7012e0f049838bd109de2fba042c097010a064421b8491025a02945638cfb1b7636e405684bb097e130c2b740a5812e02140c88437025a124427784ed0d6a1b3c8ec89810ba2175c05280ad0d0612ec25f8bf1088a029a096c4ef0e1613bc27684770d6a15b48c1870900ce038c33f853f206e02b425b855f11920e54096456d8d6a13bc729844d99de32ac05644378322377c0424191810a025c1e081912932509c233806701ce14f40d284c301fe130446480ad074b17742f3844e8323021424881910e7639720c8c4ef012e02140c884910e1652846a783a5098638321d2cd2b034a12ec05643918baa179c20841918d6a13bc248919b1a9e02b433f8708814f11346678e4119a23f62042c08518da025c05384ed293213bc27881af00f2034c07183a519f6362c0c887650a7a0e44a6c43a589de13b4278847723b21b3c24d924b0ba202fc3d5844d1b1a02946688e41178e0e9425d84bd0b16333c75040a7810a31b42778477012e0f7499a8437230601e4069924b089a362c4a78d731b1a022405380fb0e5a1ca43a18755258e05646f8813909fa061c5a74437a9420212052c53f21cd02162778c6d010a02946d086b5002a1df2052cef11e3e18bc2b68f30810b31b400a80850d6e19fc29f936321ce10dc2334085812e0f1c63684ed08ee029423384710a7a039c0d284c3109a0214795484d802a5832052c3c709de11dc26e83dd266a3bc405284151aa6033c68289dd13ce277c4f5884d13c134161af8291064234144d94d53878e38ba052c3c71cba390405284bd1e5d2a165428a870a262a92542c5190a1e2a12636c47709de0054457870897df2fbc21987090a7a19fcab9819b28592fbe29e81a5098231bc38441919fae03d46684121834612f40d440978322065404b82cd0202540409040978322025c6368191031e05f45f78e309a8309243674431820238a20c8c191012210c4636c1011c491cbe13080c088630b340c8cbef03220a5630286ce83232fbc0c88415052a10c40bf872f19f639247c48f791f5e07e4130834301811cbe29e8d5b230510c623b872f020214f40d5830502be0f646d0849118da354c25f844e852b13bc5f781910a7a105427684f108ee127c14a817b2b9e1ef467d93350b6a35547438e1302de2f5214acbef032204bc4ab8143082a38f20c8c4ed17de0a5433f853f2af6) (ReplayFast.packedGroup 6 0x2c7c2c4844b0bae0ba2706c5152b6d37e67608e7102c237e2703d18305121a541674e0595722dc41918b2692cb33ec7cf493f8cca30aa497c93f12ca24bc4ae886f12da1c6c5944de18cf61a922d4c0190b5251c26efc5f32505375e61a8155164d02960528f648f5736343d58d729b9b1a5405647879f5e3a9c7c48f790f0e3b5a6e5c67b015936f66178513176536ce51d89df146a1e844d84dad830e460c8fd82889b4347344b486a49b3f1504070852309ba1a048838b1125f628d46058c2f17c6314c5d9867306fe144c4d04d9397ae398a5a8c0d51c4d2d265408b5108a62d226c4cd7b270d2dfe001836316fd125e46184969af708ac8484b7b96e62dd45bd828e9acb480c32f4d5f9706364c5ba4d5d8cba12526a9c2a904951ff63fe8f269a8319543544d3d8112022c6e54d05844e3562680c67b0cbd33c62f9922e8ffb3cbc2a48f1e8eb31ff43ac9298981b0e3c6064cef97ca317a4bdc97b157133b623a847e995716b4aa1497192e23192652cde102d23aba651c1c3055d322e3368c1098ef10845dc4c6d826e04f47444bdb97b63bac7108ef51d1a357477149798e4625e260fc475079e475a35eccd10d790dce1b98f2a98073bb4774854b1dd51a4e349865e8e4f1c9cad44bf781da4b0a2d9c07b2c1502fe05f85b297e307941654bef9e0e3c242a58f0497b73bac06b8e2097ab19848844bc78cc61a3a1f3c3fb07cd23d63d988f4975f14b463b4a93952614642878b4287cf4b741f34b999aea4c6259ac67b2c192a4605f8c5e951f14645d3497792ee3caa4bac9751e5523d67908f290a923c623d9c8f50f6529ee0cc8d0e94b7296c53f8315134d264e10e803092ef3c9c2a58f1e8f671ecc7914975951e3cba47ac5450a8e3c5a1f3c99312ee25d41f38cfb11c223d418b8a231476285454b8a3512fe23b423a8b2902a628c442a8851101e428428383c9079e421450286290c4226c44358a3291eb1c1c6078c65123a23d24bac3e70e0e2a3c47acf2f0eaf25fc0cc950087cf264c4ba88f507ce2c64287875687cf25dc38388f512ea490c53d83e70622287a547c5451e4d0f9e3828a7b06220f9c26f8f2694f72d9428789e892eb23d44ba89938e0e3caa4bac50d0a36271c4ba831312ef1c1c78149758a3614344ee497192aa30d247ac70711e9255628a8a3a91eb3c0cacc8adb2b8a2dba46cc31311b1238641c89de91b30c4451c48a58e462c9a44bc10b152118ae315848f19d9213656f815516c520e65b0851516dd1f6676c8e1102c23a123dec0b115211d964fd850b14551d5e4e9850d138d1ca628d850f18811af64aa89f88d072ee42898c348c57399c6f481611d6917762878519175916ce5e0845317ed15d641c8ef680a745f402943e7980628aa1f0c00307ce0f84651456f866e0b2a2aac99315d913d65908b6b064a317a1b0ccb5049e08841b043ab9f660d0c7c6439f80060eac1cf8d9089e71a1cac144c180960144223400d8a1a003225fc3251f6512f69228aa8896f0ce49a240c58d8a1af43614071818a48f2006c48b064a14a4006966710a213fc38a807088730c8cafa4413916217dc44b8846871b428c361883f21ae3fc4417429b864204bc9a2420191ea0c9404741cb83960c941948a7a83972b7c1938a6a811f21440064085810a023c9ce84ef00b203963858d2881331c24694408f811e1ad43be4097871a00c2047c097011e021429e939d013216cc64b80e5019e0a7c11e8201041e42cc14d81cb033614849768cfb0b523f9a0cdc3d11ba50266042939d012e14f4047823d0132033c0ca819b24e652ec11f84ef0e161f6424784912a0a4bb42d08ac713e50a6e072804b08250266042939d012e14f40478e4d097e0264090cd2b0ef9026638386b7096d025e21c84b9097602149ce84ef0e1613c4276853f012e25dc14d93a7047e026204bc439097212ec25e8085273a13bc385808f093e025c11e81210982148467d8dbb015a0832260c4772c5a4cec11f8dd305d3179cab84097887202149ce84ef0e16023c0cc823d012e0f7421c8199097612f4042939d09de1c2c047849f098231d405682e88983323c1ee849f091e177221cc08509e213b421c939d09de1c2c04784c112610266695862b01311306072804b047a374c5e483d501a110e604784ef0e1602149ce823d087213042b78d2b25da12440568ac7097e101c5c844c1810a023c2908439847a374c2f3877c85d3323c2ee40bf85d202fc22b8b98886717cc01d441389e619e427a806e84fb124456340978a42025a106ce491f923f5c20e87bc811f02141e088a9261a0f44097808f0c060834a2a8e5f2335083635a80f3098209c414f820d045e2f74a509429086a1a1c62d81a484e309c413e85ec811f02141e088a9011e04bc98683d10a7a104c21984390ae9104ea5081aa811f02141e0930d11520f44209808f0e0d104ea508085078222a407984c121664c34228830f09ba13bc20991ab1e6235542aa4575a85a194c5ee445d8be6524c2b3408f8d6e46743758bdc810b021404784ef027d023e047845d15825284694445d810a023c24685d30aba13bc22e408f810a11dc277808f029e1ca40d78bc30eca1a0c32f42e988b602fa12ec2e904ba0984715456d8e9a20721c1c3a107050f7e73c8e0102c23b2a053c3df1cd9023e04284ef027e)) (q (ReplayFast.packedGroup 6 0x1b340aec1c51e01039eac79013126d02760ae80e72336027451d8a15146a288c4f9860d079a47742848294813b039c04e80791e5d02760ae80e723361ad427b894107ae372c04e815d19de44ec073919b0d6a01e4183835f09ee12044a083d704450c1e4a083f5019e0eac8ba40e7813a057427c807909ba31fc1838a3b142a2a5c51a8a230c1a19c48b688530faa43b408e81a501ce4e0c187846d019e36ca236ca351cba34d2073ca3501ce34d2183c6950d3e057435a809d00f211b4163851f060d0b1e1638b3e860f01e4284830716ae2dc45b08b6b12962d12236c695013a057435a807908da147c28e8059015914764a08cef22760054756829109634ca44bd446d813a05744a08cef22761a5434f86b509ee01e4183835f015a0f5e2f185db165a1e24997435f9d5a0f1c148944d12f60cdc0d443078d6a120424786cd15fa4ab4a268222858f3494056422383520b1c0d2415d80f21c1c0ae8222858745f4518415d8e0e01e43ed913b02ba3c0c18b913882bb01e404e87db05d21c1c27b84f9058627342d08d290922057434b8d2b01590576677913b0e0e46ac5fd8941046e090c0598d85052225ec99495d30ca60572161c079013a1f6c4a08cef22761c1c18386a11de20a441af897b019e18a40d282c32b950c1e2478cef0e0e13dc6bc930922dd0ba63838930813b027417482eb9476285433889df02a6137451a860d152e288c36d847510a621443ea90a1095a141c1bb83c9079e0f3450289f32c064e0c4d8830f0f410ba604e80790e0e088e54b8f2e813b088c9b7809d043e0c1c18c809c82bb22f46d0409d844601e40ae82e906e604040af809d01220944523860712c90ba60ae822300f21f6c89d8941114a148446c8f5b1ade35b499483d682bb088c27b84f902ba040424282ab02be02740488253049e175c2e885d512824b4c2e7415d844613dc03c82e912ae02440ae815f059a007c35082e7016611b2174c22309ee13e403c82e91e5e14844a0819b08ca250c17581c905650ba6121916484471c1c34a822305d2223c24784850daa174c99d42e986361c1a111c6950e0e1ad403c80590c0a51fc111830f0d9a02b417487492c1256c489d89410c520f5e08383ab852225ea174c0911b6d088e30280590d6a057cad8809119c507164ad8de882bb2fdc1ff93af1972126a083ca351816317c6778e128183250451a8c0b18be317461791f30ce243aa03cd30100f20cec8c180c10d321a7c03c8b111a861be497394a1245a14846cf407981821a8434f939d294201e4190818d02ba0cb4083415d80f2460c071818d273a528406086a10d3e1a645968d5b132211b436786b5090236ba083c9410b3e2dac51a8c0b18be2c845f18c2f0ce225642e44079a306038c033807925ce4e74a5080c10d421a6434f815d0a4606042a1822d038a041c11183d70d6a494418780ad0f5636ca111c19b19f614846c584f505d10716140862901520a1c2f4822311862df20aed18301c6019c9ce94a101821a8434c869f038a041c0a9815b02ba0eac6ad899108da386c367446d8bae33ec2908d8b19dd0eae4a0859f16d6302c62f8be3185e2acc3388475079e1f94b2b415d838a030434c918300ce041c0ae869f273a038c83d90771282350c2eb8db72019071606086a10d3e4e74a5083ab038a167c1ebcb6b146a302c62f8b21185e2acc1889066875756ac4a0859f16d628d46058c5f09ea2c8461791f30ce21b8c23685c881834e7498080c10676460c03c92e7018206140bf818d029e0cdc33d93b7075631fc2588d5b07ae2a5c677913b12f60a4428e86b5015a029a28ec52119f63de2258c14f18fe19ec973894107af370475480ad0fb24a0474243aba30601e40608185276e19ec3528b970e0e02b44c7433f815a496a174ca351816317c62e8b21245230ba060d4a10181041e28e8d888183460c071807b1b5a041c060877f07ad03066d69183020e2cb4144806707560cfc6d6918301c6041c4c894d91b3a2cb4144807b25ce4e740608365287e2c7c31082e9089503064c881c50d960c3c0608db30d9e123c3ec41c5914a33bc4bd913b0522071219fd1831b5a041c596828900ce0cfc1d5c4831b110cfe0839183192e0a2434a939d172e053c63f8dad29b20ddc6ce8b2d01c601e403d92e709ba16244b7811d075612c419f830f015a1b344b98db28963302c62f8ab30c3612c219fcdc7169e2f7c19f8cbb95b62dc41948a768757229454b8cef12f644ec1918291015a37b2083d183051236b408380e12c3a1be45b58a3518162f8c62e8d43062e33c44798c2e820f460c1448483020e460c14480671b5a0eac4a08dbf1b110eae8c1828901c64b9c9ce8cbb1282030435a8de12012385c13f40c1861e3dec7258f8d1f663b6470883ab03f20984060827b1bae05a45b0838d16dd32ee4a086cb9ef6392c7d98ed91f463844130816704f5120e0bd91fa820f041c0bd8e06820f460c14486950e0e2e5c071806700f201ec9738dad029e25bc4a08e1d061e1b3436581071b6604ac65d88c90159041e8c182890d2a4e745cb80e300ce01e4973828124be041c05681df197653942418c6b13e538768c18dad00f2053c03d896f05121a545cb80e300ce4b9c09588c9015a0ac2709cb21185e419c55945d78a4233ec7f24589888e0edc59683652876) (q (ReplayFast.packedGroup 6 0xbae17582fe8a0b01bc00c870104da084c2a185230512366403c84dd0a121484240848f013a054c7818607266e12c4067821b1fa214141e09309085e13ec4698145060e225a282c5430a420f442478dd3130a329c0a882cc89630ba408385052512313a174cdd712e20ba204ec2e90962303c04e8c5c896319a433092791ffa20fc3fd8ff12b7230ba174cc1118ca30d493c847526e5084e03787010512020403c82130962250434189cd197a12440a582e911be38b2341c06f003201e42588cef227222942f9894122760a246cc815306ca09f493a83d1181a25ea258c7011e5d084e03787010032020403c852104263cbc89d8cef2272229499b924b17f61694a928dc31b8a12c21afce2d2899084e380835e82f339a40b68dea80df1374037852302f2038433a854104261bfc315c825146a302c5f18c2f15660f3c23a846d066a441c37b8c530ba219cc1bf86cf0a122682236cb6b164215ac0aa83d7842a0c8c81a421380de05e42a080e1146a302c5f18c2f18ba2dac18b85152c2642a442488b118961fa4405821307ad10b61bf8c52842746ac8ff859506da314a0bcc179147628541098a3506d3183413f85090a3e288c47f89f2842705e403787570a4628ec50a8a39146a2ca442887150be6183433889c91446005c4f993371462199490091ed11c1081e8f689de82f313dc27c846d02f22dc435a87031822081c037852300f2181421696170d9e4b7462f869506d202b42a18c351bae3ab4109847505221e4455c90a926521a0c280442d89ee13e45b88c110a46147c2a18c35177211d423f87ed220625fc109c96d164e375c188951904262ae20bcc20712fe10b42368c11040e01bc03c8179078e1244315873b0a8518ae103842d00f201bc2368c1102f20f1c6328b27062a1c0c2918c77177230d46eb91bb1a0e19940568c510d2e4cca0bcc4f709f23194291817912e218aa0bcc0a318ca2c9c18a8c5f09ee148c63b8bb917a21a640868c351bae05e48ad4699991a34b411e8ead0c5e375c4e6869b1da910b6240846d0e064e1c284846d18ca01bc34c8521164e0c5427b84f9182225b429185431bae30d40cd847508ca140404190a9085a21244588c508d3311b4632850909ee13e4608806f0a461484315cb27062a25b40598dd7186a020c23a842d0a02314485488491161175e65d957d2b01173e338866f181116261e386cd15f9144e2b5860d0a2515ae590831116d5144e2898311160a2c4cada84e28a3b0cb418e90c28a272d845ab8b450a2623fa271cb0515da33b4589446d88da09fc18f8cf488db01bc236820712fe01e4103870700de148c497854309ee13e427193370a3a303c5b78c33130e2c9228ec50504270cdc1094505820e147431e86710a0a2c141948a9a8427033c109451d820e0fd42f990eb127e410a271c52119f634a44e68dbb1b9511b63ab826c87eb183493843d799e21b121d5c31516dd0e4619293ad0dc10bfe5898b25160a299428a822285d70bacace8c0f1866419c55b42eb85da2d845ab88e119761faa136d59316de0c5456d42138c522f2491e420794f601ba0e2cbf90a2a303a04ec6710c1a56dc36d8ddf186502468d58b1c80df01bc0708a35012203846058c2f013a42fc590409d8856317428a8b6b062e19d4aab8ab3064608540aa82ff013a40bc075c53117c5024603780e1146a302c0a98b6b0856317418b86752aae2acc61784750a2a024404e8bb317c614c4b09902f215254644248b2111620cd46259365245902765b586752aae2acc42d82131641024628a831729f61fb48549103109254644588b2111da312a037c079013a01bc50a8a971446024426e87db147619c41468a350c1a45b442a88530ef21f54876811d034e069480f8321016e26c4946826d13921734b0b850923b902460378a9700f20bac3ed406f80de027403c81c5012203ac103919b27061a541b4c6b500b208f405683c6840f13dc1eb86b525ba181411e86cf1b9a0f1a075c09100de01e42478207063e2bf2048c06f04fe0da404e806f012201e4075436986d201bc96e831f00dd0da6037836924a2071427b809d00de147c98684c1132e1234677913b02a613e418785f5063a2f2411c88a512f64824abe9519042a18445fd91030aae21642b58bf918aa30d21b4c48f0d3e1b341584223864e138a0e2c4f700de027403c8941038a18ac103823d1921081e35a851f0902513402c8222838b2504454815301220714b048491081631ac5ce8bab1772307c5c841c5928203ae24781c51e5d024611e80eb27064b0a037c079013a1c1c048893109f213dc3ed913b19de2504103913900de0c5c7818369047a16821b4c28d0a120da422e8451033501be306860b12da316433b806e86d3123c27b823b07fe13041b482b2840f03cc07585a103361482048c079013a1c1c27c84f707560fd404886550e06239c037409180f202741d5870707ea09f4048820712ae124424283911a01081e04e807909ee0eac38383f509f2123c240809d270e250c1039164812313dc1d584f90e0e08f411d809108da0dcc0808485055e057c34c933a88db08f424794a509821d14041427d8e0e175ca1392c304f90fd603c80f301d63cbc13e962d111109f6290899704fa255a1d5c70706bf2504797430783860aca14acb5716e214dc5a641c5ac12) (ReplayFast.packedGroup 6 0x272451c8a1514762a5c51189df11b20c94b3390e522b621444f98715266e0b0a073c32901cd0df66078c33176a2f9a1afc4792425036606c873285d353bc16942a3865a23746c4867b10590206b138080852b17d432440a186fe0fc2040c0a100de020459388a5160a19c4590860d0db62154428880b2142138c9c1830f052a147c5938b050d6a01649948afb0546032426c42a3ab0e23dc9af8b1c852b2c9c56d87a114c909069058493246d028604080a10139077e5fc8c2d2baa2f4a083caa515362a340aa8bb481931a147f692e118260e3c1dc910b0725028604080a1061e0c449c18b712276144a050c0810d6a01bc083896d0e06317c5b895431a021654239847b08f2375c61a82a315720cdc95d934503be07940188c5928c203241138295192a18a44638193050e090405042a38c220a44a8c878f0f22203c854863329f617c45dc933718a10a566088c3508ea2fa44a083cf06da454c2834107820e0cdc0379543257616540e881e50b9e0a545ab8c09064a2c8a14ac29509ea0c943068b690afa41c442988fd16c10a5614a8b23131230b214acb6b16d228dc83f4107810201bc1fa82072a86165414a8c0b16ae2a6c10a81070dba41fc40f85cf1f9e16b42f88c06852b081c1fa867120fa2144850810714ee1724552410785ca041c14a831f23790a56428901110aa203c49b815516c255a461541458caa3572060cbab266e30aa040c06f028a02046328b27062a030462c833718be182c6328ab914e62dc400c82910427167463e40c1866e319462f8b2706422ae410a80c118a20d7c00c8661069630d2060d52516e102060a2832101022c8458288c5164a18342f9867120fa2154428880f0e2a03042b39201061e2c749a6920b039e0874110836f0569030628a8b1281030514190808118ba303c338907f10a242845b785c9186502061098c0b01020c5410980c112ba0e3c0834213862a051419085f300760cdc54d8a790ce2427441f4145828a006410982951822259c4b58b2718ca317c33085f3062a1b0442388451016203c40082e918b2167430595d52a5a53f4a93857b0c621a345f481d103da0a3409e837d01be0a8c597948515710ba614a8c65164e0c540a2801905d210b414a894112da0e3a216c29518ca051400c8661164e0c5462f85f30d8220fc8128ab91bae54645b84295852a10b46058c5d164202063888613010230ba216c295028a00642168b2509b216741a08ada895b17cc330860d2ce2410c423884510162004256442d852a051400c82130962303c62b826d0b3a23dc5f3891d2b722154405880f2a5a206c0e88377085a2adc31480cf297e0a8c2f5828d0892114431c44b1852a051400c82130cc217cc18a86c1108e2114405880f100212c4494892d18121674a93952d29fa206caf4868d03de04f41d185ba89630c5433085f30d82211440088471016183482191ed16d212b62ce881b09461a3214ac29512ba31745908315020e0e3c0604295828a006414a8b2504da17cc30688a528e50a560a28019052a09b46078213226e56e442987d5100210b455b8fed29be54741bb8641023a12ca216cc6718650a560a28019062a17cc30694730d0a00ec109866123da0a543109537071e25ea14ac5f30c1a0a54a39435f8cee16b449041458e0e01bc921408182aa3832037c08101c201bc51a40798d0223743cc406f8962020407080790a822f8c605806f003219b429184dd06be30bc23a8b2102aa0f3c28387e70faa12b41bf8c530cfa0ddc30f85930512162c45d90ed023a11b43158ab30dda2fc203cc08100de0d7c216807901c230bc59081550676038400c81a70efe05149898c5309f60ef45f693e11d6d10b6037801901020384605866d02a60d94617887f181611d426e8be3289e0f3c298850708da1f9c55987d5095a3fb4216435f8102141419a835f1775141604080e100de006417fcb21185e055417f446388c630ca1afc35f096354ac04044638a622f9a1fecb130a622bea1b4cb610a622d321afc15301020384037801905ff302c62e8b21185e198418a851508ea0bfc2318501176642a442488b1266e312a17fc53110fe2f8a175c3ff0a4109f633091cb24f1084e3348c8a840f175c702415b947628d41b48a14810301bc040809d8e124dba040c06f003213740408a3b142a28d451c86690cc202744bf8153152e288c94487f72b2a4abc518883114d102760408a35147217cc03780190cc228ec3068669040e2722040c081061e427c04e4081813a1d5c03c806f05121c04040815b0fb6250410985a1139a32f4248814b11be0d7c223421380f201bc1448701013a1f6c4a080810a420f44109884f07fa2252109ccef22760a7c2b9897a82b701e403787011e5e01e403780191b320a2404e827d02b633bc89c86612ce2211c407821319de44e42f9894122761ae43808289010242c49948621053e25ec98982911f9e46ac6aa8f78842744e403780190cc259c442288011b32056c26e852109024cec333868d26a616548d58bfa813b01bc380801905123664040807909ba09b410985230a86141404e8f030b42273408c82ab046e08f465e849102964824a2f88df09623cc4ae989850b520784463409d80de0064380826d0426148c17485431b3201e40a9809d107233ec175838f2626380c8d593e11e61)))) (q (q (ReplayFast.packedGroup 6 0x1d6a1b6c7ef18e10da60bf8482867f08541918d7e85ff533446142fd8cc21a3205dc6710a2a14cc23a80ba858708448154283acce59041c8426d89160c94039883d20be089a0efc31703bd09ae4088217a0e649e20f6c3112a3d074e2ac86ad0be619842ce866b2ce231f442388451016203c400952d0af618c4a93868d03da0dec22c8417027a1c7c40a8773042a085c0e942298cf60cfc92141df8a2a0e32083d0250646172cad240c983ca4aea060c1cf11810206428871514f101e62ab841280e3188c038406f810221fc0298a15010201bc0648a05144614c41e78335146a01e40608a33045200643b1938512a501e651a8a05144614c41e7847500f228cc0ef80192baa201c850810683bf0dfc3078a230a620cd40ef4079866a441c03c870a820f141c0a9897e80f3157403c93868193014c5028a15010201bc51a80c914660cec08382290032575440390a104fe58d451142298dfe19d437b86a30ba2288c2ca86cf06da1424136410780a628d451c85f3019228cc4e48a05142a277c46c8107003257543e79420820f020433a8053140a2854519837f0c1e041caab8a230a46077e23a86732576588c9a24107947217cc4d88215268a047426d8a228193020419d80810cfa187c0298a05146a28543bf85231446032413f85090a3e584c17e89f28193014c0408a230cfa187c51a89c9140a28540378a390be6277c04889b1019223c445c4091864609aa029c08100a6024419a92670102014c0488107066a521a083c3350d9a08a419a868111ba432c99d882d1185030633e855d00f24cea048c08110fe024402980810d6e01bc19d86810182302c5828bf918120554305838f003216740838a9b0c4e2d5c18880590c0a598c18f95710b6a3b1a083c33b0d020bfc5ab40c18102014c048868106761adc03783690182189ca8392450a461bfc00c866d020e077c59084d915f616741bf83cf07e24e0403a41df88ea0064336852302aa077c5f18c53079e0dfc28387e90fce202c3ea81c483bf0554188801900b21814ab89663063e16d46248ec6820f30bc6168bd303be0dfc40687c70bde4e045d540c18d0203040838b2109b22bec1fa82830032575440390a106f90a0e1e784750dfe1a8c14185952845041e0608681062205541c78019020e11d45598be306460854298950a820f0b0c17f8ab1151a14c4aea9153020d03066178c2d17a62a94148838f00325754838882310d64194060438f8dfe490a1b4c38f248a2d845b58adb169a2da41b486ff08ea05541e780190a0e454caea438f96c22dac56d8b4d16d20da453b8475058605541e7837f042a141c3f487c5101612a4212862d06d90246040809118162c145fc887f178a183c0408b570cfa157419d82ff071e2a6a17fc31106460854a8f82912a1d0246040887f01020cec048428389c613fc28491b48123014c040877f0a4619f430f855d00de0a0c17f8091071f53247f6835d26d90bfe187856b06222bec9c184e315da0bf614a87e88123187c33e877f0a460a0c17e809114ca2acc54681070fd20a549c08a86812311d430f867d0efe148c88386ff00320a0c61f855d0d6e024416a905905fe2c8457d899b059e4d6423c819d03c60df40c980310fd20a547e88aec86fb4e0427142ff82aa0c8c10a951f206a1e3c2e183cf17c60a44134409181221e3c3ce951f16420a441a740918cda0bfc3f387ed1002440ca8f8b2115f60a54576851f01224e0a17fc4750cda11fc17f83cf2c2611b42838509052205541a784e30f364e0c400809181222f1c9a88b1c812316542d2809085ff4e045c842fd962630bc5e98aa506460a4410a965d05220a5413485f101810a0e5b58adb16c22d3423a8155079e141c3f4829527022d120c8c515215e0642136d1532c2501e68658335187e19f403c422785fa54420c8c1550a2a05242e1850280f301e40c888c2838b55144af4053810254ac02941918efe078c0c982d280a702040298b2503220064619815518ba303c19d887f17ce0df43f4880b2baa568462b4191810209b45928c3302aa303c19d887f25762f9c1be83d703a207943f48c4d18ad0526360883f21ae055428a85030a021734327878a80a7014c00c86610102064418a8b0516422c4c2f9869d029106460c880190cc20cec43f82ff0be61b04423883f0f8a202c86b92910e16441c0e24053810209b40298191960a2c8458985f311e6052643f8afa80a709b4040867500de1adc19d887f2a864aec9a282e5105a16540e8811d02560a0c31395070f6207942918193033a064468084731186089c143828d00a6302c6178be318a605540a4837f0c2a1e4a029c5f300a6211c407838f0c65014e3628cfb00a617fc2004191a36e232411e819085070f9c5598c2f05062daa1f3c5f3085a0f9c14883231f9e1844843906e86fb0ff41be43d787fa0f5a0e2c52308c6522c5fc81c502aa2522231c5f308c61a74616837f06da561c2f78595185646ac5d5446397a61e540aa93c4885b2d5c5b088f316990ff62318c0e87eb0ff458243e795362a944798a8c86d30da45ab43d7981e2c946198ab716de2f9c0aa8475079e0f5a1c7c60f0c162f82161c6110c162ac20adc3231211032628480c8810302040ad82c3010228ec50a806f146a1834511897f2a020c640a9817f2b6e14241f342c38102) (ReplayFast.packedGroup 6 0x21e9618bf7051225da018c0870472094c04f80310286021c11c809f00620c6418f916f0a424cdc29f8541195206640cb819306ca441c1cd8b770b6a3cc47488deb1cd23b7c78a813316a210dc0fb920c810f027c018831f010e060427a9409030e062c0c6853f0a82441c29083991fa20a6403e83610386230c44b4087813e00c4043814389124db2043c09f00620c6418f8ef122de14840cc819703260d9429f854107ba4cdc8838143073616d479881fb1d221c846f58e691c4e3c5409980871266530a04fc09f0472094c04f823f00621adc18c89570b42040429f80532b621bbc0fe80f3815a25da04fc031013e06040c3818d0a7e1504029930101e60a9c64e40f3a81201f43c9857101e9027e2d0831f0062255c15381990a7e014c032ce6107ea3caa018c1a10472094c10381a1045e08fc11c831f013e0a9c1628d2b1df200c429083dd052e4cdc247848909260f4432f854309924e5426685b51e6207d476f8f0d0f423c7c68c8c6900c900c6079903f0a420fbc1fc85ed086a4b8c237827304e2341413c806d034606dc48380ff00610b161038319063e027c15381a1047e148408086991a5656c421a85dd0a85027e10381a1045e08fc18f83190f6634ac29082c50686177c04f83d107e655c495384bb0a850d0e3d98197191e064c69585ed1ba610341a194810e650d0e21f8732858b03cc1f783f90bda10d42a18fc3230d081e0d08239040e094e82a911b028e0aca103c1a1047e0c7c18c85a10f160a9c080819903261f242ef81fd081e16c20fec0f3086a21cc23341a1863e094c10381a103fa0a661558d63196a0a5a0fec31f031600240c681871c2a502427a82070a12029c2908fd1266e16fc1628f4f089a1eac1b081b9054a15cc1a181f903fa357c47183a705310d863038cb51ad21034461836b19350b16a0487c72bc201f20d0c31f04a6081c31d82a7055632d40d082978a42181c2c541a19a5618ec29086071ad20fe424784890232197c0d090dd06c2132448a41a1833e06841628518840f0c6418f85a1030e063410382a70556358c3c38cb5081e01da103c5a1031a062ca04820706f648f4af085df0f2e3d3c20780be84a70c6418f87cf0a42094c15581010e75094e0c083190f9e065c0a1831f001200ac0c981990a423c2c6958253052e0a940e487952bc213cc2a142979e3e3bc499b8607196a093c654840d1ba6086c1b885ff0566532c7988d7903f60ebc0e5829705321f6e1918b3884a70c7c290831907de0fe41298cc7086a150c3eccf11230d094e129815f254e51fc25d944902a20aca3e7c181063e1e2c08082ab0632057c12985b08f932ef4ad847c79c2a03c488c879185960c1c3c8420781ea0dec103850f0a362b5458c47bda1861bb493445198a32002a3d9c70922dd1e8609a813d1d191e6e6498d1702da3332174c2e9059d19168ea86448e67475439946cb9e061b2c734470d8be61c323cccedb02c23a1a3cbc43500f915c62a585708f2b1e4416547939fbe382c0b78e7e8f234e940f3478f8f9237440b48e548f171c044ab463b8e0245ba059d4f5016618ea3c4c7bd0a411d2604280e08ccf199c7814395a0960e52224cce319ce11223a2c477285a237c26a473b84a6057a341c6831fa51cce7878e691c4e3a448ef800f1e291cc635a92588e3f51fc3ad41fd9be230720fac1f503fa3cfa1efc5491f090d0e053857306860f7a333d5c91d710c2e185901482e331e4316416b8e3e199c0b581711cb11c7e7648e7702ca3e7a37dd4a502f11b2e0b18eb882f305e4781469d9f3638240b38ed08d33124c080809f08191a5e3948c5d0a2a30ba346c5490d0718bc7f146679d063b5c0b18f9e8c7318e47ba46499bb2344a322ceb90f2e389a12ec25d1eca3d141338e328c733dbc7198f6b16f23af2319cea71ea23e247bc8db11c9118b62c293488c57428489a462188ee126a30ac0ed121d14666368bda82bb057428c40978982025c22344cf8a92133a2bdcdfd0af63b1205fc075017e0c942e44173997e05cc65245ff97ae364c09b8e4e8a6b263429a45eb825e254229acef50272398a0aec15d0a6a15246f2816d1cc516062d785808a332c6c28c45dd833241d22ebcec31ce605846fd40bf817e2a422e7c5271515172e2ce85a5157517265a48a8116d5133e1d684ce8b7717746de45a9830e063464e4247848e10da0d6c1410359162e249840c8af7058473a45739cde3afc0b08df68ad71adc37981991bc645ba29ac5350f66146229ac45111ea1b3478085491df9146678c86cd1df5144e23384831e3d141e2a08c970df5141628d8a8e89eb019c5c7420186220802259c45b0965138e495911c89b7116c86244b3996215420e2c47306fe19cc3ea9071038912c6296893d253d12a628c850f1735122e7cb8fd28907120c5c6845b1795120e22b927c88ff14ac22b95de88db1674adf908b0889118e22b87e288b316541bb94f309b110b6287961286db16541b644298cd2198439a4417a3ea45fa209c51b0cc21cc21fec7090da10fd628d850f16c90fc6017839686db46ac1b643e7ac661ea21ebc61506fe1f1440584291862257a1c8c6232a7d0e3e921934509ba55aa141c61906220a0a1c6cfed29920d744cd4283879e14d40aa828286fb0854194864486f738047d7816f1cf106ae0d581a90256)) (q (ReplayFast.packedGroup 6 0xc1d383a91b29009632a8659009e110415e8dda803703fc012801b273a02ac90140ff81fe02ac012801b020a460c34f806701c604641b488c8820b006c012865505ca1a94804918281ff041407f8014820b0094a50801a81ff02ac00183630bc6174c2068d7d003619542ad855d05ca0b0c35240ab804a4b9c00d40258036000c1b186550bc6197432c85d301fe009408980ab091e10443a38d648157044c012801b091e262c71d87d7004a044c00d80ff091e262c07692c307ba04140038e3b009e000c2ae855f163e34a434f869b021202ac68441138006006c01280ff091e044c15583630bc6174c20885e50e8e093a0b1c71d0f4a0d9a089c0250862009400d84ef091e15742af8b1f0caa197432c8113058e59342ed85e31282113c08c805a8227016400d8d2901fe0f043838541260d009607f80250f36044c0b14025802a15742af801b09de2c7c18785db0bc6009467e8153032e34940c786cd23661c0c029831b0a5a14a44a0872317fa580c33780e71531063e0cb8d25003613bc32a85db031e1a6c029936b0a420f742ae855f163e000c2ad870317f614b42978529284a2ffc5fe85971b21063e01281971a4a33f42ae855f003613bc58f86550bb6178c2b091b31282113cb01818f032a0ba20cbc02514f633f2012c55d0abe006c2778b1f01fe15849f7801d004a01643c440ff803613bc07f412199f6348a07fc65d01fe006c5968d252c9a2502080c9411a4903fe080801b032e123c0cf80ff1cb5040600d819702020484247898a8203000c1b18101091e09e2090c01b032e04840db80e10dfe1a5c2478d22836f0c7c3834197803613bc00183630bc6174c0db879b17d610346be800306c6178c2e981b7081a065c692801b165a014c2ed91b30e0614b428941b780360a1c0904197803613bc00d86550bb609cc67e81f70332065c0db4273803619542ed8273032e066411685430dee0a1e34f82cd056109e66a88b9e84e7006c0b18d030243048449c41f780060d8c2f185d30f362fac2068d7c83eb1b3c6a88d86836f08b437b85428243006c065c69b1a510186105902a803713a400d8d6300060d8c2f186590ba601842068d830289018600d93f909d1006e27485e50ba6006c06580611a660b946a08121112607c4105824e8243195432e93f51ca23204268805280c3032c00d84e90d121794690819f036e0484366852116fe0a9c6a0889303d24bc410281f5230a01820fac0030752195432e855d0abe135400381f528c233ac0fb412189d2195415386a68197006c274865902423504065823f0289032e32a865d27ea014c26884d5190201840658e508243048427482a92481048615384e8803713a4090823705ca350400d83fb00b214845bf82719126094e10582ae80370b946a084e90caa1a9c090823700060d8c2ad85d30aba094c1e1900908de2e6400d851f033255cc383425385ca13a432a86a7024208dc00183630bc619642e9840d1afa05120fbc003007207dc93542378eae12d2090c2e5024206dc6a084e90bca174c11b81f119fd08de1728121033e195435381b70d9a0682090c0590caa0b946a084e9046e0abc11d811900b604848db9130847f0ffc3cf423785ca350432a86a709d2176c2f2811900b608dc376823d050e451c958423785ca1954896418983121bf2117c13d1a29081e6978d4a83fb0a9412741f7826e33820fac047008a33920b1cd1719f2058c66641b79a2e324c0b38cf8833f324c691816919f1027e036806708e1026616782af05961a14ac540318132061c04c818d0062195404f8031013206040cf8655031a0a9c167419f8caa197432c84f50316232a04cc0310caa19740db80e5033e041404c86cd0e6102662ad855d0b6a026400183630caa197432c8d270a72348c67c850f02ca33341559411092a1d2461b419f8062039404c81b70caa176c07f86cd033e1bda0e5c2bd051503fe0268beb01fe33ca0dbc03101ca02642ed81b70d9a139a0dbc1b7054e005401841b780620394581803101ca19544c093c9059d068600183630bc6174c0a1c40d0a41048632a93b7040a0b42084cd15026a3382079c2b3274a045416540b38cc211b2058c587106d00c618f870b0061027eac882ce810f08e488d82b280cb0fd447040318062027c03295910b51019604f86b7006208dc18f8065010e122432f86ef264a1482043c031047a08dc04f86b700ca0c7c18c8521016215ac9929337220e1bbc3138ca10e3e43740d18087057a0bfc32f40878b6a39840844065863e00c411e8249046e027c18c8087054e14fc02980650d6e1bcc378861501e5021e35b89cd0a7e1d6c029947f010e1bbc202409f806202cc04f831f006208dc124823d02860a9c2448119024234ac290854307fe0fdc20183dd0bda197c21e843f0aca22d402682c9299a1e220a1c09f063e00c429084031a561f6418f8d2b013e14840188543047a3bc41ff8f1f01be4cdc1fb823704920c642f6843d2652411421f85b51af20b340a18f0b03962b3c3ed8b848287067c15d84810e6504265bd8f30813f00c404f80b381d256440d781470599027e695877d063e00c404f8d2b00a6150c2d883d11be610d44bb84912681027e0188319139a1d6c0848d2b203634ac18c8031139a0b343ad80530a86021c1e8801f1be610d417082e30165) (q (ReplayFast.packedGroup 6 0x4fe641806e826327947a689d8824305540214119862a0522089c0012725042e36d90f50ce22862084c5f30bf627e2082c63d2b7d0406108900081ff0c944e340ed8cd60b5c2d1868e81cb0ae43bf40dd91ca1362038c15500e1032e18a8b6c815700049c340898c360df2038c31304d900961f2802480b70c743de4059853a01c2021c3132b390036189800c800f184400340418a224204874863d079a191c36984fe80730c4c0ad402581ba117a00dca851661005629889a0800f0c8c83040038a1e1b22000c0150036010c003800100060d8c2f185d3004a1b5497394a1260210441f080850b7627e2012c043002a5284003801b00060d8c6a88cfa8037016c0038db8802b0fec003c043000e019c88c912a800f016400380391ac6068400393f90071001e0218d3f00b2001c2f285d304a2009400082eb00361c2c2ed80010caa156c2ae86f515821c0c14787111b7e370c9ef85990a5230da003c0590086009400086550bb6001c00d80150312506200ac0150156337465681611a9a342a003c025000219542ed855b0aba5644175904f00821bd400a8ac1000e1c0c147871109ba184c6e193df070e166461b405b80023352012c0250086061c88d92388087016401c40258ba6006c0128043028e016c04486d100024f2470a81af28124fe40c080e311d6235a021c02500b6006c04480010ab6157402182a9255a2dec6934089800200c436693ec80b7010401280391ac6016c0128039091e0004560828f27aa0aa49fc813080b7413c01c40438bca174c126402580b200942748039278219742b09203030e0604085878880830004385403980020392012c01b000200c400a8001027d006e00093ca802b00049f640078002156c2ae85b515824f541474001800e00049ce8015000e174c00085e525ce0942003c01b000e350200dc001002a17942e982f2802b000400a94a10049005601280010caa00e402086a525ce2dfc6be800125ce2dfc2ae855f09de2c7c00d85db0bca460c9ce8e1501c6497c1168285149200541f089f713f23344a604041804a0a9400092e7273a04c201cc0250ab615748158e15000100960008655004a03c454a8001004a385444940258002195432c80070d52463c0a286cd2b22068200acd571a8a097c6614007a09e000600a802500020abc11d85d3000e1b5400183630bc6174c2088120802b000401c801b00060d8c2ed85e50aba157c00a80071aa2353c1e080ed004a0ac4157814b008213bc08c8b1f00b644ac04181ff050a192480389b480834ab400183631aa2353c07683c104162184041402580721a7c6944015807234a427c84f7000e0054000869f055e046490181c91a8e020c05788be800f00e4694848f0d3e0ac4000c02500060d8c0008043000e00e41e0858f07ba10542778d290d360104228855d0abe2c7c26e801b0ab6349c71a80890dfe1c0c54b82ab1a3a5044a128a3f0ce2154a044c70701c229442868a288087016467d80418002348a003c00100060d8c6a8803909de006c0038d2300820f8402c870701c227e2020c039000e0004691800306c63544277944d19f608b437f8543020100960008014800f174c000800306c607d2000c039091e34a43668039000213bc2288509061e001c012801b01c228d450d852514510096187850908a213bc366800700362a5a003c4dd0036156c003870301c228d451f8a510a9a21048be40078ab6001c2ae90f5147a28cc50c8a4b0a9a19c433291f6800f214442b87150e2e1534ac24001800e00e432a80010d4a13bc3668509061e137400d855b004a038451a8a3f14a2286c2fb866522fa212438b8041165a28a444f8a0a8083148c2a740258caa0004003900f0d49001e0658038800300e400d86550ab615742af869f02a21a84152802500820f0400084ef1a6e2c7c1cf8007294a02aa020c0390d420a9434f801b00060d8c2f1855b0ba615742b0855f09de022458f8041147a28fc6a48ac129de110411e94b3081a2e4c6d240418006458c69c402580721a842ae855f004a13bc58f839f07820a940a880011a6e1a7c00d86550ab6010c003c041009a21dc43a800729aa09dc13a8cda8087009402180ab854a04c2044c6a1054a1a7c00d8088808719749f940258aba157c01c84ef163e1a8434f82a50036000c1b1855b008608f40128d4928ee28f2044c00306c6156ca3b8a30808700e4350869f0036000c1b1855b1582504451f40398cb20b946a0804304a6224c0a284e90072016404440438cb205141728d41008607c427485e5047e174c67f40898036000c1b185e30ba606540a140398cb20514082803905ca09c46a0403985ca350400d803908c20ee407f8c93000602ac68f8cf91a3a02245ca40ff85ca00e4082823b055d00e61728105255a00e468a81f91a2500e608480ab05ca03fc6a08689000600e468a8d1305be1e0c3c2825721e2451c0238d10820b13a41728d4101fe000c2ad855d0086224c0f8823f00d607a45cc811307ba046441988c904063472021c65505ca1a9c36684e90bc6010c11e8296808713a417282ab020a042405580ff0d12000c01c85e50ba6093c08c805b196e010c878878505ba34520cace3b046e4fd4437418f9486272c18989e08227344c06d8c928213347c06f8d12820b081c69781f31a6103fe1178d208157) (ReplayFast.packedGroup 6 0x4b3c7364303892239b203fc07f26123de428481411d26043426e83030f02129c7b7842f08d21272181c50909ba3dec2a2921500dd04a6094868709e21352179c7cd1c31000e0aa800308fa191c32790a9115617342e3830285d7055428793c485bf0c5418988608583189c37b42bb98ba137c147429b809a462a0fbc47703ed0a0e29f806e84b302dc3ef42278a7a09ac09080190a7e148c15d82df04b2277c8f9829b044d096612c8be3050628d212cc32523e6089c51882c1064a56a4428871505d60964189967084b309645f342eb8c82190c33293e924910b7e291853f024209ac15d8b61185e30ac19295a910a21c541568c3306261994b3842bb80320aec18f84ef14e50aee0e79240844f05543c686e110a24284808822717ce0a0c5b7422782aa0aec5a6831104fe142411342bb8576251a160c6b505920062135c53f0a7a04840978b7117d230d41e78019268a0b9419b912f157207441358c6512aa00e462f426b8a46093c2398c5f000e1ddc85091c304fd048615682c10a7e148c0908c65186a2dc418981911475048629e852304d62f4c5f38b4d02422812135c47705821a2429f8523040e1c1413580311ade0c441d5426b9022214c40086691472288c4ef831304d648c4957850923de28c2160c53d0a7e19841568be7186631945b78259850628e20f2c54d0ff21fd440790a11202557a0e6c6610cd25622077cb9d13de07345d281e517520bcc5418675168203bcaba833d2aae1bfc25482c10a462e9c5d184830e1907960f2962715d107965a089ef173a07345d2831104b20cdc95d81e51742258c5cd41cd85be2ea418d868913de073404e8520839b1a245ce81cd0a0a2ea45ce8b410d122e9c38283171f3e00c47f2852917350b7e16f834305d50b7e16f852085d70c341758f2a861b2e7427182eb061a120c7eb4343973a12a44f7431b973a27bc2548b41173a27bc5748b9b040314a4100430d85e60bac2a092fd15050bfe294841685e7095c18682ff2a560bca186cba5061a2e9412b82df05e50c3617592e924aa00c44f742ff8dfe03ba12cc2ed05e62a0c5a08ba304b22ea437f82d781c2490a12cc61105220c8c10a82d704b10bce5d38ae905e62e943308b4115060c8c10a89ef06962e6a179cb4115060bfc18982e505e50bfe189859510562e8a0eed0110e2a077421c42f3a67a0bcc5d4803b0be62e8a179c0e1174503be5778b41173a19d44128a831746119c24180e105223dd435580ef0a250bae344870b05bf0b7c7fb8ae885bf2d045ce8ba305be2a0c191829110fe0cec23384831e0a4bac7ae42df973a1a245a0887f2a0e119c24189ef062200c405f8efa85af0c444f742c18622540457441f1934e26bc16f89ad0d0e0b04186801b137a0c944d8847d215200344dd82d708e607c216bc01b137a26c4aeb919b13510b0616089ab05ae26e416f89ad05d311dc33c84ef0a7a408216fc01b137a26c4186832508fa42a400689bb23624e044d442d78036327a164c47705910b06186801b137a26c416089ad001a0ab44dd42c98cf20512160c30d003626f419289b108fa42a400689bb0576584a00dc9b1061a4d1c16089af0036148c43f89ab079e14fc4d68475134e0b144dd86ff137226dc1df80e10d8e26a44d993830a3e4d42162c50d062646a427f401baada0b2428482c1058a26ec37f89b9136e26c44d7801b27061d241af860308ae149c1e784150d020cecabc877f0bbe26d41ca8763242e26b2164c2c1058a26ec37f89b9136e26c44d784570d6e1f8c10389ac858b26bc4d8830d268e1aec28689a706261b0c41f90d710fe4a444d596130fba26b2160c9b7215626bc4d680e10582490c4dc42c193620efc4d4919b137617cc9c683568577142413f42ad8d6a081a05fc2bb031a060486184e309ea3854a048187031602fc15682c105720b140a6942b0496338c57c8449039e070c15483591186126424d8ca70d3e0b1e9b78520858b5784a00942b0496070c04c42ad89c60ae427a8e1528120b1427a8e1528120534a1582e50e121a7205fc2bb031a060486184e309ea3854a04818703160b1c15682c5029a50ac12582a9017d0b16162923d19c65004a1542ad89c6430c88d9055028e0ab411d80bf9bf202fc2eb42c7857606340c0818703160ae427a8e1528125784162814d2856092c154878f0af6148492d809c858b328c04c42bb8302062c15d42c389120ac2160c5c9062201d215dc4f51c2a502415d80e928564464a0042bb857213d4673824b1f8a070c46181608573446ca01429d831a0a660c39344852f28ec2858a2e850b0a14a788ac30b4a2b12143c66b09590a1655f85cb157909e61108992826327ac09889dc802b0dfc00a4277862600ea13ac7ed220607b2139c6fb0d9509c6ac6881e84db19cc050422991da2892000c0010451097e0008d0084a70004349424f80022cd2126c00129f108fe0008bdc846b000411a42378002331a117c0012ae108b60008cd284170004ad8420780021df2101c001080107fe00082c083ef000445740ad800202b20fac001293507c6000960c83d30004a4f41b780024ca2002c00100090686000933a81270004049419f800250a20cbc00105750656000937a8313000497b416180024db2081c0010205056e0009058829300042f641458002197a0a1c5f32bd1))))) (q (q (q (ReplayFast.packedGroup 6 0x217c16f832504ee217419b856f037e0a0416a83b2824b21ec09288810cc230fc43b866b0b3a01ac03685bd0c1617cc033804f00960134430813303e20a7c148801326fa15e437382d505a104ce0928881187e21dc305804f0096189c10d95cb05160a34199821305be217a092c86110de19d435d806900ce06bc092813303e20a440a6885f04ca21b20a6c06700d601a40d78133053e0cd40348067035e21bc61f887700a2012c026806d0a0e335c29f886508de21a422b837f1ed904ce027804b0c4e089409141258026209442e401380ce01ac12b82910025048e034806700960134035806d128655da08fc4450f4e17ba08ac60f2bd90446293913481fb19d437f86a281f3336407c8315062e2b8207ccb8706222cea07bc9d713ce276c1df89dc81b316648e382d520b503363318a428193012c02884c118de027a061c45b079a1aca05ec52505d502a62fa8611052212ca053c5290fd2215438784fe80ff024c05440638fd22154417405d8d0e0512022c2ad00dd00f627780e0806f4404360402f86720322012c4f51c4d004e14f800f9de2036474980251ef606040c5818d1d7a38cc7b280fd005e3d14133800f0e6e1d343b7811f2826220c7ab8e6d05523cd2007c0d91d2600947bd818b03023af40c68f65001e00bc7a280131eee38cc133808b279a030c069835b082a3f0c7ba40139c66099c24f8137094e4a747b787510e9e1dcc39c93cd00ba0d6c0ec8f750aee004a017c02f007a00dc7bb402f805e095c00780d91d2600947bd81811d7a03f40c58e33008a3ddc09b84a71ede0ed47ba835b28cd011603d9182805f00947bd818b1c66060475e8361007a3ddc01781e70aee00dc1e083bd076e018a01bc14f001e127c0128f7b031a0364053402f807a3ddc0a7800f093e036474980251ef6060475e80fd031638cc0c68045005e06c40da8f35006e078c58f8f6f00fe029e9a284fa80ff022c1e083bd1eea3daca3a83532371018e7b78f751ed60d4c1c1403d804a3dec0c08ebd01b23a4c07e813704aa003c24f80d91d26129c7b780251ef6060475e818b06c21ce40319409031a00f417c854280c738cc20a842f25320d6c7ba403d805e078c1cb4033877218b42c283f0801f00947bd81811d7a062c719808b01b23a4c07e818d1eca003c7bb80cd0e9e1ce40198f7506b651d4a1b93cd017a3dbc7a28257082a00f40318171004a3dec0c08ebd01b23a4c07e800f1eee03343a78739031638cc0198f7528ea3dbc1ad818d1eca022ca1b8f45279a095c01e84c51ac23df493d8f3513360452031c3b907163df408a927b1e6900f60128f7b03023af406c8e9301fa003c7bb80cd0e9600cc7ba80f7031638cc3a7873901160d6c05e8453082a51d47b787a5068650247b58f7707260d4417d4033804a3dec0c08ebd001e0c347bb400f804a3dec0c0818d1eca062c7198361029e01fc00780f1010632647a282810079003e0128f7b0302062c03f8ebd01b23a4c1b08f75001e014425c9465087637d40198f6b07c6374c077403389720d0c24887370ada39b2007c0251ef6062c7ba835b01b23a4c0c08e331ede18e41b383a1001e0c0a012c0d91d260d840198f77029e009475e80fd00c638cc02580e311d2237c0418f751ede0ef42558f6b28961ed43a9812480c7009475e80331eee053c06c8e9306c2018c24f84ab1ede01441db88df28ca034c078806f1eea151c292852b1ef21d6424780a680c702dc01280331eee018c03fc3c1077a0edc31c406381b23a4c0128ebd00663ddc0a7836100c6020ca3294a101a637d47ba841f253250cc39b8f790e9a20741ac4063804a03647498ebd01fa01440338f6f0846018c3a7837122323d5a031c7390f5e5144a3a81bb06be37d2012c0331eee053c1b0817d1c66018c7ba841f00fe39b42478f7909220c6c2a38f6b00de0e9c24f84ed004a50946fa8f6f00a250aa03fc17d1c66018c7ba841f06b600cc7bb80d91d260d8409980f910123dbc02883b728ca37d494a945080c705fc7b2817d1c6600cc7bb814f01b23a4c1b080f10782237c64c80831ede3d1414084ab007b099c85d889a8067036474984a502463af40be817f1c6600cc0a3814d1cda207401e874f1eea1ce4031807f1be9018e1b0887d04ae1e42019d40909ea048c75e80d91d26129409b804506c2044403181af2856358c0698df51eea00cc267412381b23a4c25281231eea0c3606c8e9301fa03343a5874102a650246b183570619048e252854901ed018e03180d91d26129409b811102461d4c3f08d6325f21392088c17f1eca05f471980d91d26129426e852306c239b407c803d1eea03c4088808319320a6c7a2828104ce226a1b8c0d9023e3a4a1b3cf6f1602106c0c58f7a86c33854778435f9eea4ebc7b54359891e39b21abcebd1cda059405393091ef10446736839d07820eec1da8f771ed63dbc09d83530846128c1c087ad0e82044206cc1831c6605040d780d91cda05ec75e81871ef6034c07480f11bea029c7ba841f149e514c94c8f791ed61cdc24687431eee04ec96340d982f63af40a083571ef2123c2498f77030e3dac0c18f7b075238cc0d78d6301d23dd46fa841f07c6152406c43579ac2081c0c3806f1ac63dec2a38f748697346c05e431b87ba0f9418d4343a7c6479c719835b292d0c6ea2d8df4861b) (ReplayFast.packedGroup 6 0x2ce28680c48103298c0f880b314c2299429284750102137c336850f18320bfc3fa8a712142044414d40b381660ab453740b394ca29ac2f980810cc211dc531850d0d7e211c422883f1016203c4008ff107b629c40598a5f0a76037484a8d668167143433085cf0166116422240dd8cfe14ec84a80dc810329ac531829f14da0a145388a650102298429482a914de17cc8528a5f0a7a11dc27781f1271229e463084d8855302041568a60853f2994531850f03e1020653281f10102143c531408194da0a145388a6514d6020453784b127022972040c1f114da0a145388a6514d6020494f4285850a0a6e43f8a5e850b299453584570c1e298c29383cf050a14fc3b4842b06ee29bc212850d0b9e1f04320862a850b29ac530801b0ca2298a140c4d9064a278a13cc2791ad64dba13cc6b526de09fc18f82b10e12122412f421d843a540a139d25b0e11092e99981cf29c6083c125422184420f640a44267850a0a445bd4263a72220a2129c80f0f7617d41f6863701460a3491f424f84f63d22115cbe51886149461142258bc21bac80a42238a160f3422d899c80e31454038421386260c8c148916b03bb0c4c0ee41db88121bf20ebc06903e106ee2ca81b1a5c207c20d2c2530772161426391968347115c2a84199863e09fc127815f85ca0b0a0a6c025031104ce1ee845b07d21484584412590021a42091c83f21ae0442064c03125d1002e0058278813f002c2c04097801635ea041c00b092d01b6005836e80d7002c45040698016076a033c00b28550196005946a80a3002c467404f801608aa026c00b05cd012e0058818804b002c1e940238016230a010c00b0105007e2a58e1e803b4f1c28183cd01dd005670a94090b79004e2438160801706ec0128015009601440058013088e24ec0eb8025009601440058013088e241427a87c2802b012c028800b0026111c0268923009601440058013088e008c010801d003e2e0400a802503ae013c012804b00a2002c009844700cd013e012804b00a2002c009844700d2013c03684fb0d361a542c884f5116e244a00ac065009601440058013088e009400a805303ae3f6c8cd88ee809b025c4cc8015004a014c035804c812f009400a908f10a2428404b8053085a251204bc537009b009400a806900da014c04f804c80cb0054012805303760192033c4f504250136009800b00a2012c026845702460bca032c06b009601440058013088e0054033891f0266146c03240678026002c028804b00ce101a035c04b00a2002c0098447004a075c49d852b1245019e0998700802713d4033806b024a0a7c06481990eae025c00a802500a6002c0348051009e012c026806d026613ec018936f12ee1b2c78184930026296c3228982824b03240cc8097004a002c028804b067a04942a18def058d049604b8015004a002c028804b0b42351c6f7854281931d5c064409f826613ea04bc1bb044500963eb84f5003e0074025804d004a025c04f815f2aed027e0d880978e120096005801500a2007c00e8021009600940188097053602142038916804b002c025805109ea49446418e4d002a01a4033806b00da0494012809f029a250c365409f802a146c04f402580960054012800b00a226544668917062a3e6c20e8f94824b002c02580511906393400c890d024a101a0a6c00b009601449288e4d029a247c22b8da9040d053600a8c83029a098c24783151f3d053623b800b0096014427a92511906393400a804d09a6053426b8f030a460c5403284d901662342032c01f003a0084011891f1702248c214891a8017002c034806700ca06bc064c06900ce012c026806b00da250c0d1409f8a1e2532032d50100170054034806700a2012c035806d00160694237809f07a20664b0180c92952113c4a18305053e0894383825500ca52946714065802a019c027804b009a36ac42182a90c662fcc032425584e60dca112c06700d6027c036800b00d2250c1829382844704cc38441a582fe002e27a801d002a06949f7822500ce013c025804d00d601b4237809f04aa45bc6958667091e0a9c79381b718da0a7c00541d38c1e074a0d2c015044a0cb4190806700960134036846f013e095443f81a50a7a148c037822304cb146c795425580a2012c38386ed18dd08969c0809e844700544d188d500062532109c051009a3c4c7478f230f8645320f3c60d114d07667f08acb1f9506fe81186da8377013c026868106760b4a009c1bb0626233400988908377265400988ac829b19fc0a641b18d020cbc416418ba82e4afc441414d88ee33a2092c1211189048e3e88fc0802b01a403381af029a048c43d8861002a019c035806d10de0494431847108b60cdc14f82e51349049609288850a3e049496e888482470054091832d10bd048e0a68125110a0bb49288123024a22140a681718e1249420a6c125063e2212099c04f009a19ec17282d0802b005400f801d09ea057c86e401580d2019c0d78861024a2214a7490dd02a621b40998509002a22040a6939b11190536291814d10ca18643d490a910ae1b6c3388c8310d1005600a888d0cd205341f38864829b013c198853d03e2088c4344015987e14fc2a0887710de21a4432867309be0052099c125290e2212092c125111a21ec30685f300d2019c027804b009a01ac03688612c4e)) (q (ReplayFast.packedGroup 6 0x29e10f80890c0a1b3c37f83dd08ce1aec1548e410796183c13c85f5052e3f546cb8d9b0aa2585c0c681810ff227547d382f71d9902261508e410d760aa415080890a12087c1e5860f04f217d405380fd009a21543dd87c5049e0fb207ec1f10d760aa428486b501fa291451782190b2e293433b8623052a1fa48d882538592288210cc5f504c657ea07ec50907961aec154860f133a49b2053c0890a121aec05482a88113277c2848605043e0f2c307827907ba119c04489e101fa27ac4ce80a681fb1bfc37c86d10e9203f43fe85950b5a278c459853f13b502261ee84670a12181410f83cb0c1e09e42fa80890dfe1be4368874901fa1ff42ca852313ba1ac410c87e90f761f1440783ed1e9218d412d90fe843314fc55340898a12181410f83cb0c1e09e44f58e4504a626fc16382150432022414082f112c10b1e357850921fe029a044c9eb079617d44df808903e208641408855211e43d44ed891113c50a061e585f50f76203c1f6935b24460452129c6af0796183c05390ff063a094a053c0a713b9094e1e5860f0f8a203c1298269a05a07c2050c5970141087e1348a0d043e283c1408a1105431be437f827907ba119c78f428193b209e42fa860d009a2154407828101fe2822140c9d904f2013442a85f5101e183431885952ab24ccc503426984f217d41408a110542270c13481f106521e8c42a880f2abe2762134c281142209e42fa82c704d257a2140c2810543087c5078c83140628041df80448503276414081f1138609e42fa955f103e1dd400381d106460f7419d90bb140203842338a0509be3e92140ca052aaa28041df8a02843f17d41508a0d13b20a0410f8a1105be1844173d50700350b7e1508a0d05ce169416f8a0685cf276413c82a1141a17d410f8a110c62208438a8ff5061e0c4ca5e89c285bf165499942d1901e03fa10fc6610c1a19a41a0804d23da169442a89c3140e0c6410f95c2858f16542ce92e1141109a6134881e85431aec1ee852107ba119c50282a10d761c1c39e42a18fba0a0435d827907ba119c50285170a4228047ea829f8a4a280a140c52304f2280c28880dd140909e61ee8cd084d33fc402689d883af0cdc36b8069019e246414f821b2bc252fc14681d104d2570413c832503ae06dc3838d7684f319c402688551016183426c89c713a615f400b8595276246ac4e04269809a2154407860d07a2075c4e095eb1391075e037804d10aa203c30686d72bd627c413c800d13f906ee0348e4081ff18c4aaf81ba809b1834150804d012219c407f404d8c1a01340eb86e104d2148c55a41d7864e075a134c269216a289c2948a32809b01341348281216a2824b128a2685030c9436c89c3102e271a134d5a921ea0a02026c577058e56e492395a903e20c84192826913a216bc02c812f009a2fc2163c6d71c810a8630682c722da320c15042c79906284c594929f12f903fead980ff20f90aa60228a388543042c50a4269a5c20a0212cc99b25c23fb4488891906ba531a081c4c30cf65122061c4df093e030c1878103108a200412c8a450d22294a12cc4df093e030c1878103108a200433091090b2a09648d589fe84b3137c24f80c3061e24945174103979e49e2061c6bb13d6030c84f8b3c81871aec34487051f3a4c0478140919436024411289c51442285450f89db062609a412c850d142502461128a210186287437f8a151436491404881f0818708945108a1513b6286c07086890d6e1a040618d8106720aa4aba889d0f620a84077851f004a0f540818082854328643358a1b0d1217d44938823063e598c49a8a1680f301e40f841dd83ba0a82112ca15044a286a048c9db04ae0242061c6d7143a0b44048c31f01224e0c077409183e254ac4e283230bea024450c85590186284a12cca1f0be60c4c16388b900721efc423801b101e2854a8385230c4e1adc0db818914020f243078457022a109c146825884d3287c16f88490e2e03bc13480390036541c29190d5142909a60778269143d0b1e2f9883f058d0b7e2f982c7917245f450b81cf202e0b1a168ca1f144254ac4e282d10d12132c51042d185a21c5441085f303e20c8ca91809114310b462f99421062654ac4e242c781de09a628b8a148123187c33e81f1052208540488269143e1e7413f831f02c20d3416a82c2855316542ce92e114310a7e50a82258216215411281f103ba287c4ed8e6b138a00345094225844a589c4e24225844a0a7c50f422593b6042c42a880f0c1a0a44af5822482171b5c0858a972b510a7e10989da8217042c0f8832713b5042e30682a902160a7c48c8a1f140217cc8a88a1285531b5c54b42a18c1a1b5c42a82a103e20a7c54b810a854321544ed86d7152e491a14fc6b512320e320eec1dd044b4e0407741dd901e18342fa821b2a92203c22d85f50c1a2864aac8a170446284a076c51709b5023650d85f508ae183c04686752aae276c00d92e90522557c37f8821143e077428b845d138a0c3c11290bc811b2ccc046850b1425023650c8a1b0c1e28742ce84570bea18c441487171426149c2a84037a2fa20fc8129519108a200442388030cca0c8c2fb8037042a185c2cc80ed11321154a68808d06aa0a8214dc36b00150a161bb953e803f007c7104113866a025e04b811281bb15442fe87f4818b114c2db90cd0a99) (q (ReplayFast.packedGroup 6 0x4de295852717fd04ce5578525154504b613f849d29424b9c8c1840b158e038c67d8e491d0603d4707957f02f61cb47538743086d007e00f8e228157283c52a86c714a1013e02780aa8253006c048411f90fe275208ac06901210446338847523ea20fc36285c10b864772087c50d0089042e0269073117104164fe804914a1040e2c994c70b19037619d80dc81ff0c4c950407f83d201fa001c529000503f623b812881db195c0e240e5862e064206eccc525d103563348329042e563a069c6530cb61352063c3c512d103160f781b305b61ffa045c0c51cee022c1238e96818b3c0c06e80c51e06031c76480d501a6038c0748e371bfe03947ce80ed082a10747ca91e71f2603f43a5872b285d03f60638ec901ca3e740458e97026e4a72076c08b160e3a5a072c0c71d923c0c06a80e301d234f46ff8e3708a20314248848f1f262b1c7cf932b02d2105420e85a71f2a0d44a2740d5a7fe3c0a063cf030302031c7cf8fa30a8e031403740c79e0603142478f9d030201bc2a48fa2818b35bc103408b9e0604bc0bd8ec901aa3e740628fa3030638dc04580e51cee03b407e8f9b018e37241ff8d8e818f39dc07d8f9d0276022c087873f0eaa055c17680c681fb152403740ed9d9239dc07d8f9f02d652c427e948281cb03147d180d51f3a01bc2a480dd9ac63e6a06ac12f018a05ec0a0818301aa39dc2478f9f1f4635bc03780ad0a8e040c7cd40d5a5ce3b2407d8e3701160c247d18dff1b92035402280910a5614941a540c782b201142928090818b061c78140a9878611940104045808a029e0fb806e811b1adc0ca4045811a07c40228a3b027e2724037833703761c1c4ef8227097d023651a8a3b027e272415485f304ee277a044c52b079e11d41624063a53655fa02ac50f0401013e197804f202901262fa8279043e183c031803d009201540448a57145e27ac330851118c604b442382d11499022630785f5214e28ac4ee86610cd20d048f685a50452271a02ac60f0bea296452a8a2d0cd2205c42a880f0c62167452580ff13d1012601e8063043e183c13c808900921374277805500de14bc28b81bf0c7a457202ac6ad0796183c2fa8a3b0842288429580c500aa45742a68813149a0ddc31f87f90b2a19dc8f588150f8a203c134404981120f74233803d00c6087c13c804914760234291852b176e094a046c42114760f2c2fa8055011a288433c84770342029c4238ae50d89029e23b85f50f7604ca02ac3cb0c1e109408f87c10b2a1ee438a882703aa0d8c02a8a44811b28ec1bf8a4d011a211c0ea8cab1489023633b860f0bea203c318859512410126044821f04f2023424f806f0bea14dc33881e7211e2154407814303f60f2c30787c5084e035c212837900921eec1f588510e2a145c0df81d5104e13840b1408d8112087c0468a150a5e042c7f880ec811b022423b821f00c600f485383cb0bea0f747208cfb144604cc07687bb1fe2211c08290e88113018c01e83dd08ce087c13c8089011a1c1c7eb408d80c60f7467d408994b21c1c28482a90d5e368c05389e8807b02a4031821f0c1e09e42fa80c713d200f43e087bf0f72207c31880891486165c07f8a4a81130f7402a836319f6525201ec0a90112031c154803d0d6e018c10f860f04f2023452585b70592287a046c6750d520f2c30f953f06ee1094291808d01ca2542063c5f5043e165491280a90112018c3ee8a1f1042428415491b1145902a6031821f04f202a4063808d87ba119c2908cfb1faa023403740c78fba0222046c52b011902a613c821f00c60f7423385230d5a148467d8d970506045493640898152018c044827914aa148c1ee801919f6037451540a987ba119c0448063043e09e405482830d5a148c1ee8517243e211c06381148153022403182830a7e287c1df8a2c81134a44031c063043e1aec13c808901fa0aa405486c70b4a044428481f7011a148c10c401baaaa006a088c063043e09e404480fd0152183c2cd83630d6a044433f91e1015a1882088c0890daa176407e827900c61aec10f82a901521b1c046830b012102a635d82a902220efc35d82a90a16149c0b889e1142e555405481f082e31aec154860f04461fe435d82a90a4e142c2a841118d760aa41e5860f144a5224284899d0ff211fc0fb8a1280c703f403180890d76087c1e5860f04f20aa40b88a41291214244ce87e90ff228ac2938111236215342398a1d09ba19fc29f902082e3279c30785f50ac605c440786312abe165466792e1003505c635d82a907ba1d944f387e902e255540f88a2b0a4e02a20b8ca1d236228aa07ec08900c605c2044c08904fe1b3428480630d76087c13c83dd08ce0aa407e92e91b4e368c29f8a2b0a46087c13c8a1d236204543f440fd94ae1abc6d180a713cd022613f806304f20f7423380890139029e026852f022a2152044c6bb05521b34284830f0e924ba424584df24d214fc04840638d76087c13c83dd0c0a022436786ff08ce0aa472080a713d61abc4ee8a9300c6365c08a40a7843e022430286cf0dfe1aec1548e410c1e09e4053804d10aa21443e2880f21424d9c58a935b06ee07c42ca80fd03ba46c48318391144d03f635a82c8814f029c07e41158796183c2fa87bb0f8a203c40a83ed1e92096c08a40fd8c0a022436786ff07ba119c13c82971e31) (ReplayFast.packedGroup 6 0x3112061c67b000a4592054d4090332146c60282c300ca02a462292f515b902a649c924305ca1654016905a80cb385409280c3249e19ec009893924860b9414e91250bce44fc03280a91ba5030e5b38199062e30d40929337187245f442288010116385462280310186081c343812f01fa2edc0788744818730d46028691188501ee0928f2a805b01ec16186b727fe00b4144407ba7fe01ec0a384fb091e4ffc07480f10922102c33d83a4816b0b7c6dd4035849e030c52b4029826e30bc0758c0a801305ac4e680f5047a03a4a26800f0486092405a8009005204b403b8dbb1dae3a0c7248f3d049a03ec06b81f3006a053c66083bd00ce158ca0a81c11f121d9c09c94a2806b3a0c7ef8035075a0e8c7eb846b1f9103d608e80f4860706ac57f8b0b162e19942fb889e82d30a7c0c8816903d20794221816e834311dc0d04301824a11ec23c860700160522055d2770249024e049831706220a0a008c01101550566008815885f70044ad0410580220412066c01101990aee00882ba81f3004407c4231802208c20c7c011031d0be6008869685ef00441b642f380221552175c0110e510b9e0088aac85bf004467d4077802201da16dc0110ef50b460088ae485930044af942c780221c2a162c0110e010b0e00887068573004453f42ad80222a82154c01114a90a860088c24853f004462e429780222dba14ac01118650a0e0088b0e85030044516427f8022274a13cc01113d109de0088a4a84e700445074271802227f2134c01114a1098e0088b1884b700445c3425380223192127c01114b1092e0088b2484830044568422d80223222110c01115c508760088ab684170044614420180222d720f4c011184107960088bf483bb004456641d580222e2a0e5c011190d06b60088b828357004459b41998022311a0c8c011188106060088b6482df004463d416980222efa0b2c01115e905760088a42824b0044290411d82ca39640b78ddc81ef34340b48cae813b1434adf8847101e1f142f9852708ae4a14816864b10cd026e4f680491415024e0088ad9062a2d7202dc18d268901460b08708805b1a54056401d8fa61f548508853100a171c2754013a486120412f401183320ab430293810022011400e940925ea02740098a2b142627744f884df063e093c2718a2904a6116c0f882911ee1004e04e801d002201149c082ad0c0a0c7ca958091049e004c292825301ee07c200ec09d005a028c008804527020ab430286b504fe0c7ca62952b0a120244028801d13f227c423189ed0c4a096a00ec02d00224e0400e81350c4a098a00ec011008a0ab4a958091270200b4051827f0a12014426f866d003a4dbca26852508ea46c43f387d5095e0474abb4051945627ec147852508ea17d422d87b6805b0274a95809d005a00769c08153002201140288765055a02445158525003a1fa43dd89fb079a181435a828f040203842fa845b0c4a0fa41058363254d014615680110122054c022938104fe0c7c02881d50a12054c049824100b5024e43f813480b700741df87e7024a27d2028c011270209fc284831f0cda01141568a2913f20904292801d147e1f9c2fc89350faa16540c88140802700440229381055a004a016c09d002201149c082ad00260ab4008805100b6024429193810c0a1ad413f831f26de087428486e50dd2026c0f88093044200b2049c0930089026e9b786e90dca1bb4302831f043a09fc35a8d810436051416180230136072cabb4051863e0ab40089381008a004c30283fd0a3a0044156809100a20b9c07bd2dd0a124e04008804510fe024e10081e9026a137c3f1847503ca282a028c2ad0022147404881dd0089004e07b89e480230ab4037827f063e4dbc008848f090205841394011a9ee4e041348013002251340d593810022181418f94c526de1ad404e86e50dd2024c016c0230289004613f936f0d6a0044244802d013a1b940a2402d84fe0604008c02d00f6004ca7b827f0a124dbc18f86050d6a16241b2822d02ba0eec953820b00a2004404e402d802609a4a7b827f0a124dbc18f81ad0b120d94116815d013a4e0418f86050efe4c34125802d00a108b6a7b936f0c0a027437286e9045906b613f848902c202720c0c4892c9a0272009c26927020c7ca048e15017e0604009814720aa338cabc809c83035134a2d81ad00cd004e9c0831f017e50241348605013a1dfc125802d00261264158847922360142009c01304fd00b60168181254d09a618f827f26de09a4244833b04e509a69b786b5028a1b9c04e4263a702181418f94c50d6a096e049802302c10806100828e84a70cf431394ea849f0c7c15c422980623cba111cfed0f7e571a10fc9191222150a10cc7090115085e30682710c61083e02489d6840301244fd40118c4e48d400840738d861b1432086430b8a01cc18041fd841e41a20fdc5e10ba207f4128415182a21a84a2f415f82be097a0f4c6bd008904d64f88049145102c609a80b083cf14b42978a8883bb2a5c0eac87f038b14ac14f407f8c5201fa0dfc17b0131068e5d78b550a522d7a099d2ab0265064695494f28307149c0d1416582d205946ea4181a7060dd20b6cd8d1ae605b40454171a106167c14741639f0e0f7c7c6415993ae2d0c5a58515168d055e18b808a8283333c9e8828e826f04dc5ec85251795)))) (q (q (ReplayFast.packedGroup 6 0x6c00682a9006a005c04884df04d20aa412786691ff621543bc8257058a0a4400382db001e4ccc0e79273297643eca2f857703d63cea01ac01b001a0aa41278269009a2154429880f100200d4048869102ba4ccc2ca935b266e09c201ac00d049e07c4134801b002e0c9415481bb006a115c13990d300d900d68e8815d26664cdc2ca82310e4d006e01a82c30676005c01b8091003600341408269008a5154139852708ae555429f81f11f520a449718f6080370c8c00d4037801a005c134804510fe0414139852b08ae183c14083cf007205742f8803703e200ec13b803d0b2a18c4111881e807b09a443f8273008a14ac22b8281079e041401c815d007609dc01b81b0807719cc0504039a35616b42ca803c806f155c2f886b2806b003401a826925d214fc16b4035808a00341278017064a00d4338852d0dbe21544079243127209a426e859526b609c401b82730072114401d81f10522003c0fe819a807700340eb824e8073154c022403788ae14b439388f70be209dc060815c806b493c048400d808a003400b8035006e00e4189850d179e013401d8850807300dc01a801705860c4c04585f30216159c009884904261c5c01c8183142100e60f881b70c52033c665827b195e08f419b923c806f00d400b85f306260b7c085801313fe084c0248925022a07c201ac035002e0c4c43f80370a12143450182130c1e115c0f89555012203840e280390f8200ee38a917d266e289201cc6b70c4e06241ea83c9067a086c212842706ee0dfc05b8a2705160bec02c81e129e6027c0128117010500de00b83130ace211c41f884921ae1c5c01b803903e100de40787c510fe1adc10d833d0c4e55540c48091079207144028a030c1e115c22283d708fe10942ca8a27050a28aa01ac01706260b7c2b388490e2e21fc04d81830269003600b8313006a0034514887f0fba282c04880890b5619940849337147d00d6147803b006e07c419b8017062600ec01b81f1007e0c9401a8bcf012249e4a8d89110176211416a954a807f00ec1628017062600dc0f88d7704b200340e680c5006a045403f400d94a60034514403b807603240f8403b802e07dc048803b0a1a084c514403b8cda137c00b831304fa1654999833b05f6050201bc0170626016c01d888b148a00dc5268035007e024201dc313007600342fb8a2480b7035c99b82df01a900f61368276802f011401e8017023d00f600b89d5139e00f402d827f1386271c04e866501d502762f9889f013a04a200bc27f139e17cc05489d1002e270c8a889c6815309fc33080cc802f09fc00b84d90cde271c07788350151005e06f89cb0c1a09fc8ff85ad1382493400b809081bf037c4e340ef938e273c06f80eba66e272a06fc27f0a1a14a421489d10cca20ec1748090818b031452640cd8cd2271c032c0650089005e00b89c681930b1c922407f910e093c44589d513d60b240e98a1080db093c13f8279064a07c4a698279009a215440182770b3a2c8c94781f10d120b1c036815d019a17c4945934f23a215a416c8293074221e2036c5630c024ccc90581cf0316040469d807f00d90316334860d0be619848f689e30be61834334866123da1abc2ac859d018a208c422885329fa050c36087a32b7256b4146845105e20c8429181f10e4a1064ad589d8818b16742f9860d0cd219848f687f120e22004a9695150afe0bf4a9381ef074604f416a80c901d6073410b830f018a037ca688389237a21c2075c6611002549c16a90712a5a07442ce82ed0c1a1abc19082cb025e024425082ef050d032633088012a4e0b54838952d03a216742f986690c1a1abc1c28c7d06420bbc16584a1025e0892038c0eb00e20904163815714f901c618c82c714fa020403880c915a501c61208071155503ae075952b01f20b1c064808a81d7589c1488ae101f22e24219825a8167287400c80b3184e03ac2948c00816754ac1508b0d00de0c540778a9f016620fc86b80fb184e21fc5e69611180103ee10a83290c361b72077c06f01de03ac43f8bcd161a0a8428d816108e6300409180b281df2c34150806f0a36148ca838c270a5e2f3448c8c1b0c2619bc47c8b5a81d70a8461380ef161a03ac41f90d72c623002077c2a10a3603bc4288715240223b460a40ef8d72309c87a8c1b01de096454f40efa48e2d6a075ca1d01670a8428d83152402498c60a933701dd01e68508715016500fe074937f13aa28bc1038577049e01141628bcf007e370406b853d043e291403c8a1081d313bc161924281b30b0c04540d78176288401a80448177093c1629337040e452c17a40a995e2016e4e080a900b62bdc0b28aeb0a2a3d3457382e901de059402d8af701762b5a054c16500b62bdc57986690cc22bac57680658a52143439a405b95d62bc40b28aed0a1a2b5c2f989c111f6212438b818310fe2b9a009ca2f0586019402d81990152301403782651e4e34ac26f8013188902a602d807b9a56081a032c05b058602a42848b6703320c5c03d848f1a564cdc2408c3922fa2114009899b1002019462240a98586016c0cc82651869016e02d8c3480cb036461e405b81520194162812f00b617aa032c0a908ee066428d80651b760172054c0a91872066428d8b67180a0c5c16180651b764ccc2ca81cf2416066499b8bb124c6211440080c317aa) (ReplayFast.packedGroup 6 0x36465191bd0b7e00440bf81be801f051c82a94091c2a019c6b18037055e00640dc8187025e05ec0c2812b005a01bc5db8003007a1a740b1808b001e18bc22d91bd19c600941a28158807b0b0c01c81db26b100de0a394091c2a019c82a8d528033006465982c280330abc00181c320aa502470a80670042037406c801902fe46f412880110b6617a40004019a47e0262009c003001e05c46da80a50d061294058400d801a01dc0098053014e081c097803d01a5004e02980a7001a0064090824b164e0bcc02c8b12801300340048031017d002670a80a7058a502402980130012046c03381af040e04bc06980f7178636ea004c013014e0b1400681250011004e029817b02fe489c103801b01a500360538019001a094c125866900de0b1414b8687040e04bc23b8121009a0c4414a84d51aee055401b833701ce00d2006c05b164e01bc1628687025e11dc135801309aa003401b405b80060064384806f0d0e04bc23b933700b60c54113808b00bb021426a405b95b6017c58e405980a614f457d8f4d000501563fe848f25d90146166916e802f35e40014011929e059c6b940078006001cb138010800f01449278c8303ee005c003805513ce2774334866100c9015613c9627000d0146161952b03ee0042020c04103b23a6c2528fc6809f3f440114025809e00940e18cb4809f103414d8148808b0b1c0228051009e082c168821900623cbc292801280a30b1c059822d01f214b41148218809f0b1c3068669009e024c14183251e1641f419b88592ac60ab2027c60d0a5a137c79783870062022c1888262808b08040ea8221253e214485080bd0301010e06d8dea80830ddc5658ea503b100e6340803880770eb41d88fdc806b07c4173821d001a2a92017c3ef0249007614e8030801b143428a8044800700740fb802f000600ec087801d006a003401ec2c5006d00ee00e8035001a0b1401780030a2a00de23b849f025e017467b8dbb0f02123c66f400d803a320c01a82c5003a11dc001800d0d0e04bc26a80cb0062022a006c01d08ee00dc001812f00ba034c29e800d026100de01780030a1a0be4022403581d20072014c3cf0a4e143418a8155006a22aa00ec0292a560072014c02f003a21fc014800300de143400880cb007601e43fa8551007a0c0c01b8074807b03940aa8641006a140201dc003019600bc037850d16b22b7c4268035017900de99b8b2a803b01bc017822b000600745298c2305862e1401b8925011600f42fb866502320c6459c401d80de00bc11580030a1a007441d81110cca00dc5ba89e511da032a00ec06f005e08ac001850d16b2286c01b803b03be1c6c19390f5003a1c4201ecbc1266e31ca017c03d00061a1c5b1803719062c5c017808d188500be617802f107e3fc407d8aa9122201a461d8c8517b100f60018b63006e00f40a98c2f005e20fc8128043058e013c58b9519097a0102027c00316c600dc18c808a8087000c5b18037007a054c617802f10921d741728043162e28a417c8175021a0c64158404380062d8c01b803d02a630bc017883f204a546455480412a7a064c25b40418006310c1158042807b000c5b18037185e00bc41f9025108e1de442280410d02000c5b1803717fe21fc19d8bd90052025c58b816108f203b461d861f2992040c55481d103c6187421c8215064609bc0118643016e00f47e88bac8083000c5b18c2f006e310c115802f107e3fc481280ff12fe2c5a017c00322fa4ad461b93371759007654e89191795000e14f8191000609a40d6801d0396015464181aa803b0074001867f034100760d68269053e064400181ab10fe55540f281dd04ea5842001c269003a06ac00181ad032221fc0378055039500760c881e908ea000c43f832d039609a43388533027e0bac00e82ff05860e3c15d40038006054c0f481e5005e072c29b8c1f032100be0c881e503d200bc14f852b04d2000c0a9850f085a1fb486b875f0fe647e4147804f061e05d40868712805f07940018153035a07a40d581910a620f3c9cb87e72152215c01781cb0676000c0f4816101da05bc3bf8d0f05f500be3388619064a1b8a001c29f0322000c0e5833b10fe00bc028910700b100be00181cb008206ac163826910fe079419d81e90a4a06b421681610fce1fb4076910302de07b401781dc8083000c08981ca800709a40f48671053e14b402086df10ae1c5c0c88003183206ac15182ba80831b5c0d68325008101660f482bb02de079414f852b032205a423a82f714cd014692186750582441c35b814512720b9495d84850422071c815404180820cac0d5404d84960c94129404992ea01ac976401ba942012400d911925ce081c5e18c750169012617293008083072c0d6832703b9006e0a7801b035d00fe163800e807b17ec01b81072ca500ee01b8079011d00e633d82c4806f589c18b8006806b417c03940118022024200dc69f2882014200bc00713d50046003801113d609e424f89dd19922794ad9804110a2275c38a933713c240140224011800e21fc4ec887f008a004400389e50be6083c4ee809d0b56199499b818e802309e4003c007002207dc0484011808a003400b801b006a00440ae4035801a00d400bc87f000f0114006801b049e005c19282c5000e1a1c1408529032a35dc6e0818d1a5500d699b8104800f)) (q (ReplayFast.packedGroup 5 0x3b9c15b82bd034d007676f81eb182e15dc3b094e30ed616d43b68f3106922dca00bc001061e006c006800b00224ba400180450a36159c423880f0be60064797916f12ae007400f82b305c6008411f803f0086005c3fe84511e4e39a476f813b00463b9c02381eb0366182c0de863080470adc15e82bf2ca207d200bc1512892005a010c2d50ace212c38c81fb051a0d3c0d1401f8006002c000801125d2006c00680191e5e255c00e830f008a146c2b38847101e17cc15282390392073c01f82370c12007c3fe85351bd611447938ef90c6207e41d8868b05ba02cc3c28903133e242a00fc609000600fc00592e912ae3cbc9258481002e05144cd8451068e2504318960304cd007601781251282066c3fe401b8032002c000867b05ca490c49c91651ae20144122806118b6160c695822e8033002c008800105560a9c00c801b0cf6490c49c918918b602b4247814b00de081406385d50bd22edc0249120803700640a9810d0006002c00892e900020c3c0068055003625d46958509040e01142b388490eba05d200cc0010006002c00892e9061e0064006805508a2006c4ba8d2b0a12081c092804507ba0ffc2b38deb108e212475c87790e2e15444a08415036e25e40d18133258a0cfa00dc0851979006600580188023002c000801d006219ec172924314f60044028400b8006000416182c700721adc3a4833b05ca4d1400d801d0dd2064c0059165059a0c1c1198245078e080c6be400b80060b0c19d82c7268a00043a4952b0036064c0ce86e9003a4aec172933d040a00e435b81a502b6049c43f8161014e0aac244800508f2482c00580210786009400f82570fbe1ec40a6823d05be379c78c845708b6018a010c0210b72193401180af1ab20b7c2338f19003e379c22b845b258a3aca012c3c329762fbc00f8c0304c200d40408b530aea1cbc15c802914e9006e161833b058e4aec172933d040a21fca9586b7007200f47f595570efe030c451920b004e00ac2dc8d75281203440d4400fab220b32000c003001e000415a82b104120b8c92d909f058e00340e7801b2812012c88c8067299603c40b6401b84aa25dc3658179197202aa007c001056a0ac492d801b00060b1c12a8179039e08ec96b8d788003000400782e52482006416186b702c20cec9a2803d2576057c3748193036a05cc01180950469006633d9243002334ac056400f8006427c00082c7001a022c07c80110126003c26f80e11e4d0046163800100f5003e16880f90126104c02240018006003ca0481471c2a0084071905500ae17546b1803700020b0c16390fd06760a62000d0552812385403380dd0002) (q (ReplayFast.packedGroup 4 0x97c05682cd090203d2001c00d0002006c0438001001a006c0078003000a1a1400a93330032502497a8009002e3854005801125d200fc00e82a50026236c271807d036e01c407982670ee205fc3cc401382c61eac0bf817b0025007632b82b3196a44640ff8197057e07ec07880e31b6a48f412e844b0b3e1a0c25281e71545006e001800d000a1a1400a801928124bd40048e150016004400082ab054e051c6b181af20aa019c0b1859f1ae6038c01f8ac90d1a1a0c7218fdd027a00ec05c868b27f5001600b800d1c2a50240058011028a006c0a38d63000a06bc82a80670912482c20580e30b7e01dc3e5401b802e05140068e152812000c0058001001e006c00e82b3060e08e411981cf048a16fc9f594090f56138c03e819f009d0076a0482a5009632d40fd830080370004006800f0032502497a80030016004407a817f02f605f416782d3054a012c88c8cb503f603c491e8dcf081e00cc03b80410419006600b8206801300340058053249e002200bc01100060004329865b002e2edc029812f00b9005e0068e152812002c46d8d6319ee091c66f400d801634ac103801b001a0064001800b00224ba4000830f008a146c2b3884910961d7438c8017014608f41218249059a00fc17082d50036000c005801100020c3c0bb8153003a) (ReplayFast.packedGroup 0 0x1c0008319001600040068017000619ec172924306d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35326 : (runProg 6 (evenMask 217) (s35326,get4 s35326 0) p35326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h79 h86 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s35326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z4850 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5793 u109 109),Z1966,Z1966⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6855 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4040 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z5247,Z1176,Z1176⟩,⟨(R u106 Z2163 106),Z5867,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7167,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4510,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,Z5541,Z1472,Z1472⟩,⟨Z2318,Z6270,Z2318,Z2318⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7450 u16 16),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4695 u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1787,(R (R Z5647 u96 96) u120 120),Z1787,Z1787⟩,⟨Z2645,Z6618,Z2645,Z2645⟩,⟨Z3582,Z7720,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4875 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1990,(R Z5812 u120 120),Z1990,Z1990⟩,⟨(R u117 Z2844 117),(R Z6941 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z225,Z4230,Z225,Z225⟩,⟨(R u57 Z1253 57),Z5283,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,Z6002,Z2191,Z2191⟩,⟨Z3098,Z7281,Z3098,Z3098⟩⟩,⟨⟨(R Z515 u15 15),Z4550,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,(R (R Z5568 u112 112) u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6330 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3353,(R Z7479 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z4730,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1825 4),Z5675,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z6666,Z2673,Z2673⟩,⟨Z3619,Z7766,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4891 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2021,(R (R Z5833 u109 109) u120 120),Z2021,Z2021⟩,⟨(R u57 Z2917 57),Z7024,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4392 u109 109),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u91 Z1377 91),Z5302,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R Z3180 u64 64),Z7353,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4626 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1608,(R Z5589 u96 96),Z1608,Z1608⟩,⟨(R u79 Z2447 79),Z6422,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3413,Z7574,Z3413,Z3413⟩⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R Z4814 u78 78),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨(R u68 Z1862 68),(R Z5704 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z6708 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3682,Z7820,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4000 u78 78) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,Z5226,Z1137,Z1137⟩,⟨Z2053,(R Z5850 u112 112),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7076 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4450 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5518 u96 96),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2249,(R Z6174 u16 16),Z2249,Z2249⟩,⟨(R Z3235 u64 64),(R Z7417 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z657,(R Z4664 u112 112),Z657,Z657⟩,⟨Z1706,(R (R (R Z5625 u96 96) u109 109) u112 112),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,Z7657,Z3488,Z3488⟩⟩,⟨⟨Z956,(R (R Z4832 u78 78) u96 96),Z956,Z956⟩,⟨Z1935,(R Z5733 u112 112),Z1935,Z1935⟩,⟨(R u117 Z2745 117),(R Z6783 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R Z7847 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z4854 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R Z5797 u112 112),Z1971,Z1971⟩,⟨Z2806,(R Z6873 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,Z5259,Z1180,Z1180⟩,⟨(R u106 Z2169 106),Z5872,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3052,(R Z7191 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z431 65),(R Z4524 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u89 89),Z5554,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7457 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z739 79),Z4708,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1797,(R Z5651 u96 96),Z1797,Z1797⟩,⟨Z2658,Z6630,Z2658,Z2658⟩,⟨Z3587,(R Z7729 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,Z5816,Z2003,Z2003⟩,⟨(R u117 Z2848 117),Z6967,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4243,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u90 Z1328 90),(R (R Z5288 u109 109) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨(R Z3102 u122 122),(R Z7291 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4593 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1568,Z5572,Z1568,Z1568⟩,⟨Z2404,(R (R Z6346 u16 16) u64 64),Z2404,Z2404⟩,⟨Z3372,(R Z7483 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R Z4772 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1833 4),Z5679,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,(R Z6672 u64 64),Z2684,Z2684⟩,⟨Z3639,Z7784,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1122 86),(R Z4895 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2026,(R Z5838 u112 112),Z2026,Z2026⟩,⟨(R u57 Z2922 57),(R Z7033 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4400,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u91 Z1387 91),Z5306,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2232,(R Z6098 u64 64),Z2232,Z2232⟩,⟨Z3198,(R Z7361 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z586 68),(R Z4639 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5594 u96 96) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2459,(R Z6446 u64 64),Z2459,Z2459⟩,⟨Z3422,(R Z7604 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R (R Z4819 u78 78) u112 112),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R Z7829 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z5230,Z1151,Z1151⟩,⟨(R Z2078 u112 112),Z5854,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3000 57),(R (R Z7081 u16 16) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4462 u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1430 91),Z5523,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2266 u42 42),Z6202,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3245,(R Z7428 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z661,(R Z4670 u112 112),Z661,Z661⟩,⟨(R Z1738 u42 42),(R (R Z5633 u96 96) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2582,Z6558,Z2582,Z2582⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩,⟨⟨Z970,(R (R Z4836 u78 78) u96 96),Z970,Z970⟩,⟨Z1945,(R Z5737 u112 112),Z1945,Z1945⟩,⟨(R u117 Z2750 117),(R Z6790 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,(R Z7852 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z4858 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R Z5801 u112 112),Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R Z6882 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4200,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨(R u106 Z2177 106),Z5966,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3075 u64 64),(R (R Z7201 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4534,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1503,Z5558,Z1503,Z1503⟩,⟨Z2356,(R Z6298 u16 16),Z2356,Z2356⟩,⟨Z3322,(R Z7469 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z743 79),(R Z4712 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z5656 u112 112),Z1808,Z1808⟩,⟨Z2663,Z6646,Z2663,Z2663⟩,⟨Z3595,Z7739,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1105 86),(R (R Z4883 u78 78) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2009,(R (R Z5820 u109 109) u112 112),Z2009,Z2009⟩,⟨(R Z2880 u64 64),Z6980,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4370 u96 96),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5293 u112 112),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7301 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,Z4598,Z546,Z546⟩,⟨(R u79 Z1593 79),Z5579,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2412,Z6358,Z2412,Z2412⟩,⟨Z3380,(R (R Z7488 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z811,(R (R Z4777 u78 78) u112 112),Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z5686 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,(R Z6686 u64 64),Z2701,Z2701⟩,⟨Z3647,Z7794,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z4899 u78 78) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2030,(R Z5842 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7052 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z330,Z4412,Z330,Z330⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5310,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2236,Z6140,Z2236,Z2236⟩,⟨(R Z3206 u122 122),(R Z7387 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4648 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,(R (R Z5604 u96 96) u120 120),Z1659,Z1659⟩,⟨(R (R Z2478 u16 16) u64 64),Z6469,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3428,(R Z7629 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z917,(R Z4823 u78 78),Z917,Z917⟩,⟨(R u117 Z1900 117),Z5724,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6738,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,Z7834,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4025 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,Z5234,Z1157,Z1157⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5858 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),Z7128,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4478,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1449,(R Z5528 u120 120),Z1449,Z1449⟩,⟨(R u106 Z2272 106),Z6218,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3256,(R (R Z7433 u16 16) u64 64),Z3256,Z3256⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u106 Z1749 106),(R (R Z5637 u96 96) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2608 u122 122),Z6586,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3503,Z7673,Z3503,Z3503⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4841 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z5746,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z4871 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1979,(R Z5807 u120 120),Z1979,Z1979⟩,⟨(R u53 Z2820 53),Z6914,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4218,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u22 22),(R Z5277 u109 109),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5982,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3088,Z7275,Z3088,Z3088⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4542,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5564 u109 109),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2363,(R Z6314 u16 16),Z2363,Z2363⟩,⟨Z3339,(R Z7475 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z747 79),(R Z4720 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1816,Z5662,Z1816,Z1816⟩,⟨Z2668,Z6658,Z2668,Z2668⟩,⟨Z3615,Z7756,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4887 u78 78) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2013,(R Z5827 u109 109),Z2013,Z2013⟩,⟨(R Z2884 u64 64),Z7005,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z291,Z4380,Z291,Z291⟩,⟨(R u91 Z1373 91),(R Z5297 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2220,Z6050,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7306 u16 16) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4614,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1597 91),(R Z5583 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2423 u15 15),(R Z6398 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3386,(R Z7556 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z864,(R Z4781 u78 78),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z5692 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u120 120),(R Z6698 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3672,(R Z7807 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1131,(R Z4903 u78 78),Z1131,Z1131⟩,⟨Z2040,(R Z5846 u112 112),Z2040,Z2040⟩,⟨(R u121 Z2939 121),(R Z7067 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1413,(R Z5512 u96 96),Z1413,Z1413⟩,⟨Z2240,Z6158,Z2240,Z2240⟩,⟨Z3230,(R Z7396 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R Z621 u15 15),(R Z4656 u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5621 u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6482,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,Z7649,Z3446,Z3446⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4827 u78 78) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1913 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z6769,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,Z7840,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4034 u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R Z5241 u96 96),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5863 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3028 121),(R Z7144 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,Z5533,Z1464,Z1464⟩,⟨(R u106 Z2284 106),(R Z6234 u16 16),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3260,(R (R Z7443 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z677,Z4686,Z677,Z677⟩,⟨Z1770,(R Z5642 u96 96),Z1770,Z1770⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3540,(R Z7684 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4845 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R (R Z5789 u109 109) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6839,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R Z5794 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z6860,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4042 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z5249,Z1177,Z1177⟩,⟨(R u106 Z2164 106),(R Z5869 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),(R Z7169 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4518,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,(R Z5551 u109 109),Z1473,Z1473⟩,⟨Z2319,Z6274,Z2319,Z2319⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7452 u16 16) u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z736 79),Z4698,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1788,(R (R Z5648 u96 96) u120 120),Z1788,Z1788⟩,⟨Z2646,Z6622,Z2646,Z2646⟩,⟨Z3583,Z7721,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,(R Z5813 u120 120),Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z6942 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,Z4234,Z228,Z228⟩,⟨(R u57 Z1254 57),Z5284,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R Z3099 u122 122),(R Z7282 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4552,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1555,(R Z5569 u112 112),Z1555,Z1555⟩,⟨Z2401,(R Z6334 u16 16),Z2401,Z2401⟩,⟨Z3355,(R Z7480 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1827 4),(R Z5676 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,(R Z6669 u64 64),Z2675,Z2675⟩,⟨Z3620,(R Z7767 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1119 86),(R Z4892 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2023,(R (R Z5834 u109 109) u120 120),Z2023,Z2023⟩,⟨(R u57 Z2918 57),(R Z7026 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4394 u112 112),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u91 Z1384 91),(R Z5303 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2225,Z6086,Z2225,Z2225⟩,⟨(R Z3181 u64 64),Z7356,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4634 u109 109) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1611,(R (R Z5590 u96 96) u109 109),Z1611,Z1611⟩,⟨(R (R Z2448 u109 109) u112 112),Z6426,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3415,Z7576,Z3415,Z3415⟩⟩,⟨⟨(R u90 (R u86 Z895 86) 90),(R Z4815 u78 78),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u68 Z1863 68),(R Z5717 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z6710 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R Z7822 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4004 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1141,(R Z5227 u109 109),Z1141,Z1141⟩,⟨Z2056,(R Z5851 u112 112),Z2056,Z2056⟩,⟨(R u57 Z2948 57),(R Z7077 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4453 u96 96) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5519 u96 96),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2263 u42 42),Z6178,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3237,(R Z7418 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z658,(R Z4666 u112 112),Z658,Z658⟩,⟨Z1712,(R (R (R Z5628 u96 96) u109 109) u120 120),Z1712,Z1712⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4833 u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,(R (R Z5734 u112 112) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z6787 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R Z7848 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R (R Z5798 u112 112) u120 120),Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z6877 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4047 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1181,(R Z5260 u109 109),Z1181,Z1181⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3072,(R Z7195 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R Z436 u89 89),(R Z4526 u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1498 u89 89),(R Z5555 u120 120),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2350,(R Z6290 u64 64),Z2350,Z2350⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7460 u16 16) u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4709 u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1799,(R Z5652 u96 96),Z1799,Z1799⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,⟨Z3589,Z7730,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R (R Z5817 u109 109) u112 112),Z2004,Z2004⟩,⟨(R Z2857 u120 120),(R Z6970 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z253 u22 22),Z4246,(R Z253 u22 22),(R Z253 u22 22)⟩,⟨(R u90 Z1331 90),(R Z5289 u109 109),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R Z3104 u122 122),(R Z7292 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4594 u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1590 91),(R Z5573 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,(R (R Z6348 u16 16) u64 64),Z2406,Z2406⟩,⟨Z3373,(R (R Z7485 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z756 79),(R Z4773 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1834 4),(R (R Z5680 u109 109) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,Z6674,Z2691,Z2691⟩,⟨Z3641,Z7785,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1123 86),(R Z4896 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2027,(R (R Z5839 u112 112) u120 120),Z2027,Z2027⟩,⟨(R u57 Z2926 57),(R Z7035 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4406 u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5307 u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨Z3199,(R Z7369 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z587 68),(R Z4642 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5596 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2465,Z6450,Z2465,Z2465⟩,⟨Z3424,Z7619,Z3424,Z3424⟩⟩,⟨⟨(R u86 Z903 86),(R Z4820 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1874 53),(R Z5721 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6730 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R Z7831 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4018 u78 78) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1152,(R Z5231 u120 120),Z1152,Z1152⟩,⟨(R Z2079 u120 120),Z5855,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3001 57),Z7109,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4466 u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1435 90),(R Z5524 u109 109),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2268 u42 42),Z6206,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3246,(R Z7429 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z662,(R Z4671 u112 112),Z662,Z662⟩,⟨(R u106 Z1743 106),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2585,Z6562,Z2585,Z2585⟩,⟨Z3498,(R Z7666 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4837 u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1947,(R Z5739 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2751 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z4868 u78 78) u109 109),Z1023,Z1023⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z6883 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4202 u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1202,(R Z5264 u120 120),Z1202,Z1202⟩,⟨(R u106 Z2180 106),(R Z5970 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3083,(R Z7237 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4536,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1504,(R (R Z5559 u109 109) u112 112),Z1504,Z1504⟩,⟨Z2357,(R Z6302 u16 16),Z2357,Z2357⟩,⟨Z3327,(R Z7471 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R Z4714 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5657,Z1813,Z1813⟩,⟨Z2665,(R Z6650 u64 64),Z2665,Z2665⟩,⟨Z3596,(R Z7747 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1107 86),(R (R Z4884 u78 78) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2010,(R (R Z5821 u109 109) u112 112),Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R Z6981 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4372 u96 96),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5294 u112 112) u120 120),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7303 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4602,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1594,Z5580,Z1594,Z1594⟩,⟨Z2413,Z6370,Z2413,Z2413⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4778 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R (R Z5689 u112 112) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,(R Z6688 u64 64),Z2707,Z2707⟩,⟨Z3649,(R Z7795 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3883,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1127 86),(R (R Z4900 u78 78) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2032,(R (R Z5843 u112 112) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2935 121),(R Z7053 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5311,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨(R Z3207 u122 122),Z7392,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z599,(R Z4650 u112 112),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5607 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6470,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨(R Z938 u27 27),(R Z4824 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z5725 u109 109) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6745,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R Z7836 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4026 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5235 u96 96),Z1158,Z1158⟩,⟨Z2083,(R Z5859 u120 120),Z2083,Z2083⟩,⟨(R u57 Z3013 57),Z7131,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4482 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1450,Z5529,Z1450,Z1450⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨Z3257,(R Z7438 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z672,(R Z4678 u120 120),Z672,Z672⟩,⟨(R u106 Z1755 106),(R Z5638 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2610 u122 122),Z6590,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4842 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,(R Z5747 u120 120),Z1955,Z1955⟩,⟨(R u53 Z2755 53),Z6825,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4872 u78 78) u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1982,Z5808,Z1982,Z1982⟩,⟨(R u53 Z2821 53),(R Z6916 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4220,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1209 86),(R Z5278 u112 112),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5986,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3095,(R Z7277 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4544,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u90 Z1533 90),(R Z5565 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2364,(R Z6318 u16 16),Z2364,Z2364⟩,⟨Z3341,(R Z7476 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z748 79),Z4722,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5672 u109 109),Z1817,Z1817⟩,⟨Z2670,Z6659,Z2670,Z2670⟩,⟨Z3616,(R Z7758 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z4888 u78 78) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2014,(R (R Z5828 u109 109) u120 120),Z2014,Z2014⟩,⟨(R Z2885 u64 64),(R Z7008 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4386,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1374 91),Z5298,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2221,Z6054,Z2221,Z2221⟩,⟨Z3158,Z7334,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5584,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2444,(R Z6400 u64 64),Z2444,Z2444⟩,⟨Z3388,(R Z7560 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4782 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u68 Z1857 68),(R Z5698 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,(R Z6700 u64 64),Z2716,Z2716⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3982 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1132,(R Z5222 u96 96),Z1132,Z1132⟩,⟨Z2044,(R (R Z5847 u112 112) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2940 121),(R Z7070 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4434 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z5514 u96 96) u112 112),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R Z3232 u64 64),(R Z7397 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4658 u112 112) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1698 65),(R Z5622 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6486,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3451,(R Z7651 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4829 u78 78) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1919 u109 109),(R Z5729 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2742 117),Z6776,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R Z7841 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4036 u78 78) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R (R Z5243 u96 96) u120 120),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5864 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7160,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4498 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,(R Z5535 u112 112),Z1469,Z1469⟩,⟨(R Z2293 u112 112),Z6246,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3261,(R Z7447 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z732 79),Z4690,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1771,(R (R Z5643 u96 96) u120 120),Z1771,Z1771⟩,⟨Z2634,Z6606,Z2634,Z2634⟩,⟨Z3546,(R Z7686 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z989 4),(R Z4846 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z5790 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6842,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),(R (R Z4852 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R Z5795 u109 109),Z1969,Z1969⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6862 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z175,(R Z4044 u78 78),Z175,Z175⟩,⟨Z1178,(R Z5250 u109 109),Z1178,Z1178⟩,⟨(R u106 Z2166 106),(R Z5870 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7171 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4520,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5552 u112 112),Z1476,Z1476⟩,⟨Z2320,Z6278,Z2320,Z2320⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7455 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z737 79),Z4702,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1789,(R (R Z5649 u96 96) u120 120),Z1789,Z1789⟩,⟨Z2649,(R Z6626 u64 64),Z2649,Z2649⟩,⟨Z3585,(R Z7722 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z5814,Z1998,Z1998⟩,⟨(R u117 Z2846 117),(R Z6943 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4238 u120 120),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u90 Z1325 90),(R (R Z5285 u109 109) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R Z3100 u122 122),(R Z7286 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4590 u109 109),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1557,(R Z5570 u112 112),Z1557,Z1557⟩,⟨Z2402,(R Z6338 u16 16),Z2402,Z2402⟩,⟨Z3357,(R Z7481 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4770 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1828 4),Z5677,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R Z6670 u64 64),Z2677,Z2677⟩,⟨Z3633,Z7782,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1120 86),(R Z4893 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2024,(R Z5836 u109 109),Z2024,Z2024⟩,⟨(R u57 Z2920 57),Z7028,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4396 u112 112),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u91 Z1385 91),Z5304,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2226,Z6090,Z2226,Z2226⟩,⟨(R Z3182 u64 64),Z7358,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4636 u109 109) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1617,(R (R Z5591 u96 96) u112 112),Z1617,Z1617⟩,⟨Z2455,Z6434,Z2455,Z2455⟩,⟨Z3417,(R Z7577 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u86 Z897 86),(R Z4817 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1864 68),(R Z5718 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z6712 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,Z7824,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1143,(R Z5228 u112 112),Z1143,Z1143⟩,⟨Z2060,(R Z5852 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z7078 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4458 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5520 u96 96),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R Z2264 u42 42),Z6182,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3243,(R Z7420 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z659,(R Z4668 u112 112),Z659,Z659⟩,⟨(R Z1734 u42 42),(R (R Z5630 u96 96) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2576,Z6522,Z2576,Z2576⟩,⟨Z3491,(R Z7659 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4834 u78 78) u96 96) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1939,(R Z5735 u112 112),Z1939,Z1939⟩,⟨(R u117 Z2748 117),(R Z6788 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,(R Z7850 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3791,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4856 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5799 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6878,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4048 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1182,(R Z5261 u112 112),Z1182,Z1182⟩,⟨(R u106 Z2173 106),Z5958,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3073 u64 64),(R Z7197 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,(R Z4528 u112 112),Z440,Z440⟩,⟨(R Z1499 u89 89),Z5556,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2351,(R Z6292 u64 64),Z2351,Z2351⟩,⟨Z3317,(R (R Z7467 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z741 79),(R Z4710 u120 120),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1802,Z5654,Z1802,Z1802⟩,⟨Z2661,Z6638,Z2661,Z2661⟩,⟨Z3591,(R Z7731 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R (R Z4881 u78 78) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2007,(R (R Z5818 u109 109) u112 112),Z2007,Z2007⟩,⟨Z2871,Z6976,Z2871,Z2871⟩⟩,⟨⟨(R Z254 u22 22),Z4248,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z5290 u109 109),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2210,(R Z6026 u64 64),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7295 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4595 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5577 u120 120),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2407,Z6350,Z2407,Z2407⟩,⟨Z3375,(R Z7486 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R Z4775 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1836 4),(R (R Z5683 u109 109) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,Z6678,Z2694,Z2694⟩,⟨Z3644,(R Z7786 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1124 86),(R Z4897 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2028,(R Z5840 u112 112),Z2028,Z2028⟩,⟨(R u57 Z2927 57),(R Z7036 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,(R Z4408 u120 120),Z323,Z323⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5308 u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2234,(R Z6110 u16 16),Z2234,Z2234⟩,⟨Z3200,Z7384,Z3200,Z3200⟩⟩,⟨⟨(R u68 Z589 68),(R Z4644 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5601 u96 96) u112 112),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2475 u64 64),Z6462,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,Z7620,Z3425,Z3425⟩⟩,⟨⟨(R u90 Z905 90),(R Z4821 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1879 53),Z5722,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z6733 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R Z7832 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4020 u78 78) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z5232,Z1153,Z1153⟩,⟨(R (R Z2080 u112 112) u120 120),Z5856,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3002 57),(R Z7117 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4470,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,(R Z5525 u112 112),Z1447,Z1447⟩,⟨(R u106 Z2270 106),Z6210,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3247,(R Z7430 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z669,(R Z4672 u112 112),Z669,Z669⟩,⟨Z1744,(R (R Z5635 u96 96) u112 112),Z1744,Z1744⟩,⟨Z2602,(R Z6566 u64 64),Z2602,Z2602⟩,⟨Z3500,Z7667,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z976 4),(R Z4838 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1948,(R Z5743 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6820,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R Z4869 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z6900 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4206,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u22 22),Z5266,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5974,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3084,(R Z7247 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u90 Z469 90),(R Z4538 u120 120),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1510,(R Z5561 u109 109),Z1510,Z1510⟩,⟨Z2358,(R Z6306 u16 16),Z2358,Z2358⟩,⟨Z3331,(R (R Z7473 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z745 79),(R Z4716 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨Z2666,Z6654,Z2666,Z2666⟩,⟨Z3613,(R Z7753 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2011,(R (R Z5822 u109 109) u112 112),Z2011,Z2011⟩,⟨Z2882,(R Z6991 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z276 u78 78),Z4374,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z5295 u112 112),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2216,Z6038,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7304 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4606 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u79 Z1595 79),(R Z5581 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2415,Z6374,Z2415,Z2415⟩,⟨Z3384,(R Z7511 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R Z4779 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5690 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u120 120),Z6690,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3651,(R Z7796 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1128 86),(R Z4901 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2033,(R Z5844 u112 112),Z2033,Z2033⟩,⟨(R u121 Z2936 121),Z7058,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4416,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R Z3209 u122 122),Z7393,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z609,(R Z4652 u112 112),Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5617 u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6474,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3441,Z7640,Z3441,Z3441⟩⟩,⟨⟨Z940,(R Z4825 u78 78),Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z5726 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z6747 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,Z7837,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4028 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R (R Z5239 u96 96) u109 109),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3026 121),Z7133,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z384,(R Z4486 u112 112),Z384,Z384⟩,⟨Z1458,Z5530,Z1458,Z1458⟩,⟨Z2278,Z6226,Z2278,Z2278⟩,⟨Z3258,(R Z7439 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R Z675 u16 16),(R Z4679 u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1761,(R (R Z5639 u96 96) u120 120),Z1761,Z1761⟩,⟨(R Z2611 u122 122),(R Z6598 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3536,(R Z7677 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z984 4),(R Z4843 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5748 u120 120),Z1957,Z1957⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4873 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1984,Z5810,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z6934 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4222 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1211 86),(R Z5281 u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5994,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3096,Z7279,Z3096,Z3096⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R u86 Z1535 86),(R Z5566 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2368,(R Z6322 u16 16),Z2368,Z2368⟩,⟨Z3351,(R Z7477 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),Z4726,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5673 u112 112),Z1818,Z1818⟩,⟨Z2671,Z6661,Z2671,Z2671⟩,⟨Z3617,(R Z7762 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R Z4889 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2018,(R Z5831 u109 109),Z2018,Z2018⟩,⟨(R u57 Z2914 57),(R Z7021 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4388,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1375 91),(R Z5299 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨Z3175,(R Z7342 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4622 u109 109) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u79 Z1599 79),Z5586,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2445 79),Z6402,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3390,(R Z7563 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z887 u22 22),(R Z4783 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1859 68),(R Z5702 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u120 120),Z6702,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3677,(R Z7814 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3984 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z5223,Z1134,Z1134⟩,⟨Z2050,(R (R Z5848 u112 112) u120 120),Z2050,Z2050⟩,⟨(R u121 Z2942 121),(R Z7071 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4442 u96 96) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5516 u96 96),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2242,(R Z6166 u64 64),Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7399 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4660 u112 112) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1700 65),(R Z5623 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,(R Z5730 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2743 117),(R Z6778 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R Z7842 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4038 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,(R Z5244 u96 96),Z1164,Z1164⟩,⟨(R u121 Z2123 121),(R Z5865 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),(R Z7162 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,Z5537,Z1470,Z1470⟩,⟨Z2299,Z6262,Z2299,Z2299⟩,⟨Z3263,(R Z7448 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z733 79),Z4692,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1773,(R Z5644 u96 96),Z1773,Z1773⟩,⟨Z2635,Z6610,Z2635,Z2635⟩,⟨Z3547,(R Z7687 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z990 4),(R Z4847 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R Z5791 u109 109),Z1964,Z1964⟩,⟨(R u117 Z2784 117),Z6844,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3786,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R Z4853 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R Z5796 u112 112),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6871,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4045 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R Z5251 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2167 106),(R Z5871 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7172 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4522 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u89 89),Z5553,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2321,Z6280,Z2321,Z2321⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7456 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z738 79),Z4706,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1796,(R Z5650 u96 96),Z1796,Z1796⟩,⟨Z2656,(R Z6628 u64 64),Z2656,Z2656⟩,⟨Z3586,(R Z7726 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,Z5815,Z2001,Z2001⟩,⟨(R u117 Z2847 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z250,Z4242,Z250,Z250⟩,⟨(R u90 Z1326 90),(R Z5286 u109 109),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R Z3101 u122 122),(R Z7289 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4592 u109 109),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1562,(R Z5571 u112 112),Z1562,Z1562⟩,⟨Z2403,(R Z6342 u16 16),Z2403,Z2403⟩,⟨Z3359,(R (R Z7482 u16 16) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4771 u78 78) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1831 4),Z5678,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,(R Z6671 u64 64),Z2679,Z2679⟩,⟨Z3635,Z7783,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z4894 u78 78) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2025,(R Z5837 u109 109),Z2025,Z2025⟩,⟨(R u57 Z2921 57),(R Z7030 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4398,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u91 Z1386 91),Z5305,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨Z3183,Z7360,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z583 68),(R Z4638 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1628 u64 64),(R Z5592 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2456,Z6442,Z2456,Z2456⟩,⟨Z3418,Z7601,Z3418,Z3418⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4818 u78 78) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1865,Z5719,Z1865,Z1865⟩,⟨(R u53 Z2728 53),(R Z6716 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,(R Z7826 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4014 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5853 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z2999,(R Z7079 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R Z4459 u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1429 91),Z5521,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2265 u42 42),Z6186,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3244,(R (R Z7422 u16 16) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z660,(R Z4669 u112 112),Z660,Z660⟩,⟨(R Z1736 u42 42),(R (R Z5631 u96 96) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,⟨Z3493,Z7661,Z3493,Z3493⟩⟩,⟨⟨Z966,(R (R Z4835 u78 78) u96 96),Z966,Z966⟩,⟨Z1942,(R Z5736 u112 112),Z1942,Z1942⟩,⟨(R u117 Z2749 117),(R Z6789 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,(R Z7851 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z4857 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5800 u112 112),Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R Z6880 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨(R u106 Z2175 106),Z5962,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3074 u64 64),(R Z7199 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4530,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨Z2352,(R Z6294 u16 16),Z2352,Z2352⟩,⟨Z3319,(R Z7468 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4711 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1803,(R Z5655 u109 109),Z1803,Z1803⟩,⟨Z2662,Z6642,Z2662,Z2662⟩,⟨Z3594,(R Z7732 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1104 86),(R (R Z4882 u78 78) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2008,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2008,Z2008⟩,⟨Z2878,Z6978,Z2878,Z2878⟩⟩,⟨⟨(R u86 Z257 86),Z4250,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5291 u109 109),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2212,(R Z6028 u64 64),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7297 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4596 u112 112),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1592 91),Z5578,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,Z6354,Z2409,Z2409⟩,⟨Z3376,(R (R Z7487 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4776 u78 78) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z5685 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z6682,Z2700,Z2700⟩,⟨Z3645,(R Z7793 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z4898 u78 78) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2029,(R Z5841 u112 112),Z2029,Z2029⟩,⟨(R u57 Z2928 57),(R Z7038 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z327 79),Z4410,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5309 u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R Z3205 u122 122),Z7385,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4646 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5603 u96 96),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6466,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R (R Z4822 u78 78) u120 120),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u53 Z1885 53),Z5723,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3692,Z7833,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4024 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5857 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7127 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4472,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1448,Z5527,Z1448,Z1448⟩,⟨(R u106 Z2271 106),Z6214,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3254,(R Z7431 u16 16),Z3254,Z3254⟩⟩,⟨⟨Z670,Z4674,Z670,Z670⟩,⟨(R u106 Z1746 106),(R (R Z5636 u96 96) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2607 u122 122),(R Z6568 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3501,(R Z7672 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z978 4),(R Z4840 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,Z5745,Z1952,Z1952⟩,⟨Z2753,Z6821,Z2753,Z2753⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R Z4870 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1978,Z5806,Z1978,Z1978⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4210,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1205 u22 22),Z5267,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5978,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3086,(R Z7256 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z470 106),(R Z4540 u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1516,(R (R Z5562 u109 109) u120 120),Z1516,Z1516⟩,⟨Z2362,(R Z6310 u16 16),Z2362,Z2362⟩,⟨Z3337,(R Z7474 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z746 79),(R Z4718 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨Z2667,Z6657,Z2667,Z2667⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z4886 u78 78) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2012,(R (R Z5824 u109 109) u120 120),Z2012,Z2012⟩,⟨(R Z2883 u64 64),(R Z7000 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,Z4376,Z281,Z281⟩,⟨(R u91 Z1372 91),(R Z5296 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2217,(R Z6042 u16 16),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7305 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4610,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5582 u120 120),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩,⟨Z3385,Z7518,Z3385,Z3385⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z4780 u78 78) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u68 Z1853 68),(R Z5691 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u120 120),Z6694,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3671,Z7805,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1129,(R Z4902 u78 78),Z1129,Z1129⟩,⟨Z2038,(R Z5845 u112 112),Z2038,Z2038⟩,⟨(R u121 Z2937 121),Z7065,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1412,(R Z5509 u96 96),Z1412,Z1412⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,⟨Z3211,(R Z7394 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z620 u15 15),(R Z4654 u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5618 u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6478,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7642 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4826 u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1909 117),(R Z5727 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),(R Z6764 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R Z7839 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4032 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R (R Z5240 u96 96) u112 112),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5861,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3027 121),(R Z7136 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨Z1461,Z5531,Z1461,Z1461⟩,⟨(R u106 Z2282 106),(R Z6232 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3259,(R Z7440 u16 16),Z3259,Z3259⟩⟩,⟨⟨(R Z676 u16 16),Z4682,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1765,(R Z5640 u96 96),Z1765,Z1765⟩,⟨Z2613,(R Z6600 u64 64),Z2613,Z2613⟩,⟨Z3538,(R Z7681 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z986 4),(R Z4844 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z5749 u120 120),Z1959,Z1959⟩,⟨(R u53 Z2758 53),(R Z6838 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4874 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1986,(R Z5811 u120 120),Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R Z6940 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4226 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5282,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨Z3097,Z7280,Z3097,Z3097⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4548,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5567 u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u106 Z2391 106),(R Z6326 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,(R (R Z7478 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4727,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1822 4),Z5674,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6662,Z2672,Z2672⟩,⟨Z3618,(R Z7765 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),(R (R Z4890 u78 78) u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2020,(R (R Z5832 u109 109) u120 120),Z2020,Z2020⟩,⟨(R u57 Z2916 57),Z7023,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z304,(R Z4390 u109 109),Z304,Z304⟩,⟨(R u91 Z1376 91),Z5300,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R Z3179 u64 64),(R Z7352 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4624 u109 109) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1607,(R Z5587 u96 96),Z1607,Z1607⟩,⟨(R u79 Z2446 79),Z6418,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3412,(R Z7566 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4813 u78 78) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1860 68),(R Z5703 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u120 120),(R Z6706 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3680,(R Z7817 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3996 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,Z5224,Z1135,Z1135⟩,⟨Z2052,(R (R Z5849 u112 112) u120 120),Z2052,Z2052⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z7072 u16 16),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4446 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1420 u26 26),(R (R Z5517 u96 96) u120 120),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2248,(R Z6168 u64 64),Z2248,Z2248⟩,⟨(R Z3234 u64 64),(R (R Z7410 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4662 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5624 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z7656,Z3458,Z3458⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,(R Z5731 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R Z6781 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R Z7845 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4039 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R Z5245 u96 96),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R Z7166 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,(R Z5538 u120 120),Z1471,Z1471⟩,⟨Z2316,Z6266,Z2316,Z2316⟩,⟨Z3291,(R Z7449 u16 16),Z3291,Z3291⟩⟩,⟨⟨(R u79 Z734 79),(R Z4693 u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1782,(R Z5646 u96 96),Z1782,Z1782⟩,⟨Z2639,Z6614,Z2639,Z2639⟩,⟨Z3550,Z7719,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z999 68),(R Z4848 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R (R Z5792 u109 109) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R Z6847 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35326 ok35326)
