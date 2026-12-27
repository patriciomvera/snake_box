import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s14334 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 118759067680816) (lf 90117) (lf 90117)) (lf 34638441930775) (lf 7986667575) (lf 95665833902126)) (node (lf 5436088337) (lf 98530627489893313900199942) (lf 3326223) (lf 16643981388)) (node (lf 981886983952621706) (lf 1777861) (lf 3375481) (lf 96766418878476)) (node (lf 3825541159) (lf 127558852591782) (lf 14362001436) (lf 8117423161029972967450))) (node (node (node (lf 873787397950750854) (lf 104466221613116) (lf 873787397950750854) (lf 873787397950750854)) (lf 94905178124558541550665770) (lf 136905775456473) (lf 963869284625989684)) (node (lf 1728659) (lf 7047094345) (lf 3424567) (lf 139652339056726)) (node (lf 34636831121435) (lf 1108004270018969750) (lf 3441023) (lf 1153042460281896972)) (node (lf 3959791659) (lf 8523735143) (lf 1116979577059983390) (lf 7674692299359418548256))) (node (node (node (lf 1253521) (lf 17181425726) (lf 1253521) (lf 1253521)) (lf 68723570860085) (lf 1040507) (lf 1015862)) (node (lf 963857191810515078) (lf 51132458639373) (lf 3457359) (lf 139654620758136)) (node (lf 7010483411371519295630) (lf 14765744282) (lf 13825531982) (lf 104463134605326)) (node (lf 105015105872015) (lf 958563) (lf 102261024309292) (lf 17181179936))) (node (node (lf 81604190059559036492267526) (lf 34638307647519) (lf 17181958334) (lf 117660227125306)) (node (lf 14564139161) (lf 114912791167120) (lf 3514795) (lf 6936669403027247153164)) (node (lf 12013854883) (lf 53332555735073) (lf 360476) (lf 8117414151631694954518)) (node (lf 12550840499) (lf 8121131109) (lf 11677384750) (lf 7010609516003201613862)))) (node (node (node (node (lf 286731) (lf 7010609525898806263864) (lf 286731) (lf 286731)) (lf 93696104703966975552176150) (lf 17114783975) (lf 102266661453876)) (node (lf 11879456911) (lf 7896134315035445444742) (lf 3490077) (lf 119860592590926)) (node (lf 51129505521691) (lf 2007237) (lf 3187075) (lf 7010609501709550452748)) (node (lf 7046766629) (lf 66527500755017) (lf 15435874332) (lf 1153042461221421082))) (node (node (node (lf 122887) (lf 8117504244514963456060) (lf 122887) (lf 122887)) (lf 94905178124557991190806554) (lf 141303956283577) (lf 102259682132022)) (node (lf 12013756563) (lf 14564270279) (lf 3391803) (lf 14630748250)) (node (lf 17044242358287) (lf 103972048137830297584074776) (lf 229381) (lf 84671925010446)) (node (lf 33538393350157) (lf 8523735087) (lf 117658348077086) (lf 104464342564896))) (node (node (node (lf 1646745) (lf 120959567364166) (lf 1646745) (lf 1646745)) (lf 33538661785629) (lf 1711436586065756220) (lf 1117005965339246646)) (node (lf 3825475609) (lf 12322920481182758551622) (lf 3490135) (lf 136347764326476)) (node (lf 855771900802154638) (lf 68725987057755) (lf 1106016) (lf 17181032462)) (node (lf 1450033) (lf 811091) (lf 14630469676) (lf 1153018272636338212))) (node (node (lf 113811198713999) (lf 140200551866543) (lf 3416479) (lf 126456320278586)) (node (lf 50031738724379) (lf 1728707) (lf 3424615) (lf 6493974566855176880140)) (node (lf 98967322140834) (lf 1585320401323032608) (lf 98964368424988) (lf 1153030366324899862)) (node (lf 837768498751226002) (lf 2040053) (lf 837765194645454894) (lf 118758396592166)))) (node (node (node (node (lf 1138823) (lf 118759604551736) (lf 1138823) (lf 1138823)) (lf 11511308765289750265880) (lf 2039929) (lf 117659824472116)) (node (lf 11879587985) (lf 8486466157489704943750) (lf 3375405) (lf 13825441870)) (node (lf 33537319477261) (lf 48934106488855) (lf 3416479) (lf 1153024868095590412)) (node (lf 11342766245) (lf 16712016041) (lf 6443073564) (lf 6789149504627947126816))) (node (node (node (lf 1171591) (lf 1153042463503122492) (lf 1171591) (lf 1171591)) (lf 105015911276699) (lf 141303956054201) (lf 622646)) (node (lf 1237015) (lf 15638143177) (lf 3522875) (lf 16643981408)) (node (lf 88521357615255) (lf 12765696388745191374922) (lf 927828393717252126) (lf 91268994875406)) (node (lf 34637904994343) (lf 2105553) (lf 126454441230366) (lf 7969930276531855818784))) (node (node (node (lf 10403029131) (lf 17181573200) (lf 10403029131) (lf 10403029131)) (lf 12685099188) (lf 2089087) (lf 119853210615862)) (node (lf 10805780631) (lf 114363102445710) (lf 3440987) (lf 1117012562677792858)) (node (lf 53328528793629) (lf 68725718605853) (lf 1015813) (lf 87970996813846)) (node (lf 1369121227708629008) (lf 2023669) (lf 16643981356) (lf 1153024869706203172))) (node (node (lf 1187857) (lf 139650796044446) (lf 3227913) (lf 981886981670387770)) (node (lf 102815008776331) (lf 14430134419) (lf 3391851) (lf 90169349013516)) (node (lf 56628540203047) (lf 57731139018789) (lf 119852807667740) (lf 1153042460952985622)) (node (lf 12416622771) (lf 8121147495) (lf 119858445107246) (lf 8117396151526836600880)))) (node (node (node (node (lf 1597579) (lf 7231979464182001549372) (lf 1597579) (lf 1597579)) (lf 136351858458792) (lf 13872496543863466033208) (lf 126455917625396)) (node (lf 1812127763) (lf 5436416069) (lf 3244337) (lf 14362116182)) (node (lf 85837127663781805736280076) (lf 1108004270019068102) (lf 3539325) (lf 8117504218126684389388)) (node (lf 12416524453) (lf 811083) (lf 10603560990) (lf 1153018272367902752))) (node (node (node (lf 79791760605869320014184452) (lf 114361960628286) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 104466155454618) (lf 9187586568371679461560) (lf 786486)) (node (lf 711652314142883974) (lf 6107553867) (lf 3260743) (lf 136354877866086)) (node (lf 105014166282383) (lf 12765696388194831515674) (lf 12482723847) (lf 1153022669206519822)) (node (lf 34637770711055) (lf 17248886961) (lf 11677319212) (lf 118757993938976))) (node (node (node (lf 9664831626) (lf 17181671516) (lf 9664831626) (lf 9664831626)) (lf 34638576148527) (lf 1720444884832075838) (lf 126452159529014)) (node (lf 1515673) (lf 12396576851988690042896) (lf 3318163) (lf 78074720927756)) (node (lf 10805821592) (lf 68725718491165) (lf 113258758144078) (lf 6936804516513626652694)) (node (lf 1466419) (lf 1728691) (lf 117656066375724) (lf 96768163708966))) (node (node (lf 2214731789) (lf 115462010077379) (lf 3244301) (lf 14362001484)) (node (lf 120409073868939) (lf 1810643) (lf 3482023) (lf 1153012773467504652)) (node (lf 1035920284480454790) (lf 108203214782563297027211302) (lf 12482723868) (lf 101165404979226)) (node (lf 12416622757) (lf 8523800663) (lf 11677958190) (lf 103365904662576))))) (node (node (node (node (node (lf 548869) (lf 120958090969136) (lf 548869) (lf 548869)) (lf 31339772698647) (lf 17114800375) (lf 1144009971320225838)) (node (lf 5436219409) (lf 118211393151171) (lf 3162391) (lf 1015884)) (node (lf 981886983751221386) (lf 2007257) (lf 3408249) (lf 1153018271025725452)) (node (lf 7046766631) (lf 135255433986214) (lf 14630469660) (lf 104463939911706))) (node (node (node (lf 106501) (lf 8560145037491505184828) (lf 106501) (lf 106501)) (lf 94905178124558541550665754) (lf 136905775456441) (lf 9150566944242804670516)) (node (lf 10403111059) (lf 7047159881) (lf 3227961) (lf 14630518874)) (node (lf 18144022421519) (lf 1108003719927611542) (lf 3473791) (lf 17181016076)) (node (lf 3959808043) (lf 7449927759) (lf 102265185058846) (lf 8117414157129253093408))) (node (node (node (lf 1384593) (lf 114362363281476) (lf 1384593) (lf 1384593)) (lf 33539064438813) (lf 1007707) (lf 17046683702)) (node (lf 2214797335) (lf 12249052440094493458444) (lf 3211601) (lf 17046683772)) (node (lf 720663361889681550) (lf 14698561690) (lf 14362402902) (lf 118756785979406)) (node (lf 104465417232550) (lf 958547) (lf 622636) (lf 1153049058693939232))) (node (node (lf 81605370651179753903570950) (lf 69823216672815) (lf 17114775742) (lf 119859250413626)) (node (lf 1269787) (lf 6107619411) (lf 3457381) (lf 7010456379322219577356)) (node (lf 97867676287139) (lf 53332287299617) (lf 11677319196) (lf 103364159832086)) (node (lf 12148170915) (lf 8121131061) (lf 963865983540707374) (lf 8117414160427787976742)))) (node (node (node (node (lf 548875) (lf 8117414170323392626744) (lf 548875) (lf 548875)) (lf 93696104730988573316399126) (lf 17114783959) (lf 837768493180338228)) (node (lf 14026940559) (lf 8486430125394151096454) (lf 3178785) (lf 13825212494)) (node (lf 33537051025421) (lf 1098999269854691524) (lf 3219847) (lf 7674692288364302270476)) (node (lf 3825606697) (lf 13282196222757233557544) (lf 16643981340) (lf 17181130778))) (node (node (node (lf 188423) (lf 114361826410556) (lf 188423) (lf 188423)) (lf 105016045559987) (lf 136905641238713) (lf 963872580610506806)) (node (lf 14161240211) (lf 15638012103) (lf 3440955) (lf 139652607492186)) (node (lf 34636696870935) (lf 16711885015) (lf 229383) (lf 87970459942926)) (node (lf 33538124849165) (lf 7449731119) (lf 119857371365406) (lf 107762877497376))) (node (node (node (lf 1646761) (lf 17181491270) (lf 1646761) (lf 1646761)) (lf 68723570810925) (lf 14020088513050675216444) (lf 113258019799094)) (node (lf 5972959257) (lf 114912858267791) (lf 3277145) (lf 1117005965608026190)) (node (lf 855771350710796430) (lf 53332555816989) (lf 819205) (lf 84672461881366)) (node (lf 26941189365801) (lf 811059) (lf 786476) (lf 8117396144929766834212))) (node (node (lf 113811198828687) (lf 140200551866527) (lf 3514795) (lf 136351925076026)) (node (lf 50031738740763) (lf 1728659) (lf 3457383) (lf 7674566187574735667212)) (node (lf 11275640994) (lf 12986944727638820388896) (lf 102258474139676) (lf 114359276273686)) (node (lf 1482805) (lf 2007221) (lf 11677564974) (lf 120957419880486)))) (node (node (node (node (lf 1204359) (lf 120958627840056) (lf 1204359) (lf 1204359)) (lf 11511308765289616048152) (lf 66527500640313) (lf 119858847760436)) (node (lf 14027071633) (lf 5436416071) (lf 3457325) (lf 139651802185806)) (node (lf 51129505521677) (lf 12618104419557713788998) (lf 3441021) (lf 8117423153333391573004)) (node (lf 12416524455) (lf 1117020816129196200) (lf 136347495530524) (lf 1153012774809681952))) (node (node (node (lf 1237127) (lf 127555966140476) (lf 1237127) (lf 1237127)) (lf 104466222637234) (lf 136904835801273) (lf 13825065014)) (node (lf 47832447049751) (lf 5302231115) (lf 3350935) (lf 1015904)) (node (lf 88521357615247) (lf 12765696388745191374874) (lf 11678048302) (lf 1153012773601722382)) (node (lf 26941189316623) (lf 2105521) (lf 136350046027806) (lf 8117504229121800667168))) (node (node (node (lf 10403045515) (lf 120960775323736) (lf 10403045515) (lf 10403045515)) (lf 1548474) (lf 1720444884832141422) (lf 1117012562409111606)) (node (lf 12416393367) (lf 13893157006) (lf 3473755) (lf 126452159529056)) (node (lf 10625473221738958618640) (lf 68725987057741) (lf 1106044) (lf 1153009475603660822)) (node (lf 11879702697) (lf 2007219) (lf 1015852) (lf 120957285662756))) (node (node (lf 2214731791) (lf 139650795946142) (lf 3260681) (lf 102262903668794)) (node (lf 120407194820747) (lf 14698569923) (lf 3457387) (lf 1153011673955860492)) (node (lf 88858040197222780681601030) (lf 13134604253569890156580) (lf 126450682740764) (lf 17181098006)) (node (lf 12685058227) (lf 8121147479) (lf 11677728814) (lf 8560118009296671146032)))) (node (node (node (node (lf 1335443) (lf 7674701321951836094524) (lf 1335443) (lf 1335443)) (lf 136351858458776) (lf 141303956300009) (lf 136351522422836)) (node (lf 1237139) (lf 5973286981) (lf 3309873) (lf 126458199326806)) (node (lf 1302559) (lf 972895731106496662) (lf 3359103) (lf 114358605185036)) (node (lf 12416589993) (lf 811051) (lf 98966650126366) (lf 7969822190140798730272))) (node (node (node (lf 1187975) (lf 118760007204926) (lf 1187975) (lf 1187975)) (lf 1548349) (lf 9445854497302006923448) (lf 819254)) (node (lf 7895918115861830975622) (lf 51132727140421) (lf 3342663) (lf 15436054630)) (node (lf 87421577519247) (lf 121510733439131) (lf 12483354682) (lf 7010609502809062080526)) (node (lf 91277957943849737030778894) (lf 17248690353) (lf 12080021548) (lf 8560262115688654241824))) (node (node (lf 9664831626) (lf 34638576148511) (lf 141304358953151) (lf 136347764326454)) (node (lf 1777817) (lf 12396644407632502259728) (lf 3375457) (lf 1152999579327774732)) (node (lf 10805821584) (lf 1810650) (lf 1117005966346223694) (lf 7969822184643240591382)) (node (lf 3691421747) (lf 135256306499762) (lf 8322285612) (lf 8560081975002093977638))) (node (node (lf 3288473613) (lf 13423386818) (lf 3162383) (lf 14630469708)) (node (lf 837756402512576650) (lf 1728709) (lf 3359091) (lf 6936768482219049484300)) (node (lf 1035923583082487942) (lf 128108608413863) (lf 981886979388424220) (lf 7010609509406131847194)) (node (lf 12685058213) (lf 8523800631) (lf 139649654702126) (lf 1153024870511509552))))) (node (node (node (node (node (lf 90119) (lf 1153042462697816112) (lf 90119) (lf 90119)) (lf 34638307581975) (lf 16712130791) (lf 12080037940)) (node (lf 9731956877) (lf 127007486173379) (lf 3227927) (lf 17046683724)) (node (lf 18143888236557) (lf 1810629) (lf 3424633) (lf 8117396131735627300876)) (node (lf 3288670245) (lf 1908841) (lf 786460) (lf 118757591285786))) (node (node (node (lf 303109) (lf 107764756545596) (lf 303109) (lf 303109)) (lf 94905178124558541550600218) (lf 136905775325369) (lf 981883683135504436)) (node (lf 12013723795) (lf 13490512069) (lf 3277113) (lf 126458467762266)) (node (lf 34636831121431) (lf 1777753) (lf 3506559) (lf 82472901722126)) (node (lf 33538393350181) (lf 7449927727) (lf 10603823134) (lf 103364830920736))) (node (node (node (lf 1646737) (lf 118760409858116) (lf 1646737) (lf 1646737)) (lf 68723570860077) (lf 1007675) (lf 136347495530550)) (node (lf 3825410071) (lf 1695823) (lf 3244369) (lf 119855089664076)) (node (lf 855771900802187414) (lf 1810525) (lf 14630838362) (lf 120955809267726)) (node (lf 96768768655502) (lf 974947) (lf 13825065004) (lf 8117360116132747804708))) (node (node (lf 96217938927759) (lf 69823216672799) (lf 17249067257) (lf 12483035194)) (node (lf 32437673631771) (lf 1761491) (lf 3359079) (lf 8117261023746805940236)) (node (lf 55528894341157) (lf 1585320401323098192) (lf 98959670804508) (lf 104463671476246)) (node (lf 12550824099) (lf 8389566565) (lf 95663954509870) (lf 103365233573926)))) (node (node (node (node (lf 286739) (lf 103366441533496) (lf 286739) (lf 286739)) (lf 66524279136309) (lf 16577781975) (lf 12080218164)) (node (lf 10805715085) (lf 8486466154191170060422) (lf 3227943) (lf 126457662455886)) (node (lf 51129237069837) (lf 1761367) (lf 3375485) (lf 8117414146134136815628)) (node (lf 7046832169) (lf 16712016103) (lf 1015836) (lf 90170691190816))) (node (node (node (lf 319495) (lf 118759872987196) (lf 319495) (lf 319495)) (lf 105016045559963) (lf 141303956185305) (lf 981886979388424246)) (node (lf 1482905) (lf 14027399365) (lf 3473723) (lf 819296)) (node (lf 34636696870927) (lf 16711884953) (lf 1105948) (lf 1153009475066789902)) (node (lf 11068316686594672508940) (lf 2105577) (lf 10603986974) (lf 1153029267484344352))) (node (node (node (lf 900812294652559494) (lf 118761215164496) (lf 900812294652559494) (lf 900812294652559494)) (lf 68723570810909) (lf 1711436586065559612) (lf 1035945568885194806)) (node (lf 5973155865) (lf 13960339654) (lf 3359067) (lf 117656066457686)) (node (lf 18144022470681) (lf 68725718605901) (lf 15436144742) (lf 6789122477532624715798)) (node (lf 26941189365777) (lf 679987) (lf 819244) (lf 7010609514903689986084))) (node (node (lf 6420178585566483398790) (lf 140200551768223) (lf 3383707) (lf 12483264570)) (node (lf 102815008776339) (lf 14698602707) (lf 3309929) (lf 87970325725196)) (node (lf 12080971941) (lf 827491) (lf 442396) (lf 118757322850326)) (node (lf 93091568025198314593337380) (lf 2023543) (lf 113261375242286) (lf 1153042462026727462)))) (node (node (node (node (lf 1204363) (lf 1153042463234687032) (lf 1204363) (lf 1204363)) (lf 136901614280873) (lf 13872496543863466164312) (lf 12080382004)) (node (lf 14027202705) (lf 5973286983) (lf 3457327) (lf 119861129461846)) (node (lf 51131384602653) (lf 12618104419557713788950) (lf 3473789) (lf 104463000387596)) (node (lf 15637749927) (lf 909387) (lf 1035945568885194780) (lf 7674638256163890004000))) (node (node (node (lf 1368199) (lf 17181409340) (lf 1368199) (lf 1368199)) (lf 104466222637210) (lf 9445854497302812360920) (lf 14362001462)) (node (lf 84022336846697872777953286) (lf 6107537483) (lf 3547567) (lf 17046683744)) (node (lf 105014166282395) (lf 12765696388745191309338) (lf 1105974) (lf 6936768483318561112078)) (node (lf 61026184060967) (lf 1712305) (lf 10604216350) (lf 114359947362336))) (node (node (node (lf 42334217805837) (lf 17181638744) (lf 42334217805837) (lf 42334217805837)) (lf 1548468) (lf 14093884496544902529086) (lf 8322285622)) (node (lf 14563877015) (lf 1712209) (lf 3490139) (lf 139646433460320)) (node (lf 88521290481808) (lf 53332555702301) (lf 17046757502) (lf 6936723451720333836310)) (node (lf 11879702673) (lf 2023635) (lf 17046683692) (lf 6789194543922755797030))) (node (node (lf 3288473615) (lf 13356277955) (lf 3293449) (lf 1144016568389992506)) (node (lf 120409073901723) (lf 14698569875) (lf 3539307) (lf 6936723446222775697420)) (node (lf 127005338427555) (lf 108203214782563847118798918) (lf 136347495350300) (lf 87971265249306)) (node (lf 12148170917) (lf 8121147447) (lf 126455514972206) (lf 7010609521500759752752)))) (node (node (node (node (lf 1597587) (lf 7969849227131725791292) (lf 1597587) (lf 1597587)) (lf 136351858360472) (lf 141303956299993) (lf 12080611380)) (node (lf 1269907) (lf 7047028805) (lf 3424565) (lf 136353804124246)) (node (lf 18144022454295) (lf 1108004270019068054) (lf 3383707) (lf 118756651761676)) (node (lf 15637881001) (lf 614443) (lf 10603642910) (lf 101165807632416))) (node (node (node (lf 1253511) (lf 120959030493246) (lf 1253511) (lf 1253511)) (lf 33539064504365) (lf 9445854496202495295672) (lf 15435874358)) (node (lf 963853893275631750) (lf 44535388872717) (lf 3457357) (lf 139653412798566)) (node (lf 105014032031895) (lf 14765744338) (lf 927843786880041018) (lf 8117414147233648443406)) (node (lf 97318524477583) (lf 140753059315888) (lf 442412) (lf 120957017227296))) (node (node (lf 1155210) (lf 69823216705591) (lf 17181958390) (lf 12482871354)) (node (lf 12416458905) (lf 14027448521) (lf 3408225) (lf 82472767504396)) (node (lf 10805772432) (lf 53332555800657) (lf 9060712544) (lf 101165136543766)) (node (lf 3959857203) (lf 2007157) (lf 98967723868206) (lf 6936804525309719674918))) (node (node (lf 5435957261) (lf 1630279) (lf 3244303) (lf 786508)) (node (lf 981871590588432522) (lf 14832836805) (lf 3424627) (lf 7674638245168773726220)) (node (lf 1035923583015338118) (lf 135255501365446) (lf 622620) (lf 8117414153830718210074)) (node (lf 9002857885867424759972) (lf 7986798679) (lf 8486430111093989425198) (lf 104465416306736))))) (node (node (node (node (node (lf 155659) (lf 17181311024) (lf 155659) (lf 155659)) (lf 93696104730989123407855654) (lf 16712130775) (lf 98962489393204)) (node (lf 10805715087) (lf 127008023109831) (lf 3277079) (lf 117661569302606)) (node (lf 33537319477275) (lf 2007261) (lf 3449251) (lf 1153022669072302092)) (node (lf 3825541157) (lf 66527500755045) (lf 819228) (lf 120956614574106))) (node (node (node (lf 565253) (lf 108864268189756) (lf 565253) (lf 565253)) (lf 94905178115550791936065562) (lf 141303956283625) (lf 12482723894)) (node (lf 14161207443) (lf 14027399367) (lf 3359035) (lf 136354072559706)) (node (lf 34636831121423) (lf 66526963769431) (lf 3539327) (lf 1153003977508569102)) (node (lf 26941055082509) (lf 8523735119) (lf 113260301500446) (lf 1153024869437767712))) (node (node (node (lf 1384601) (lf 120959433146436) (lf 1384601) (lf 1384601)) (lf 68723570860061) (lf 1711436586065756252) (lf 113256140750902)) (node (lf 5972893719) (lf 44535523106831) (lf 3424599) (lf 8322285644)) (node (lf 855771900802187406) (lf 53332555817037) (lf 786437) (lf 1153042460416114702)) (node (lf 104465417232526) (lf 974931) (lf 14362001452) (lf 96768029491236))) (node (node (lf 113810124972175) (lf 105015911243935) (lf 17249059064) (lf 12483067962)) (node (lf 50029859676187) (lf 1794259) (lf 3408231) (lf 84671790792716)) (node (lf 99517145063587) (lf 1585320401323098144) (lf 12080021532) (lf 108861718052886)) (node (lf 12550824083) (lf 8389566517) (lf 102266258800686) (lf 104464745218086)))) (node (node (node (node (lf 548883) (lf 104465953177656) (lf 548883) (lf 548883)) (lf 66524279136281) (lf 1144050661371723990) (lf 113261777895476)) (node (lf 14026940557) (lf 8486466157489772093574) (lf 3260711) (lf 136353267253326)) (node (lf 51131384569883) (lf 48934106587207) (lf 3391869) (lf 103363488743436)) (node (lf 7046897705) (lf 16712016073) (lf 17046683676) (lf 1153011675298037792))) (node (node (node (lf 581639) (lf 120958896275516) (lf 581639) (lf 581639)) (lf 103916399648923) (lf 141303956185273) (lf 102261024309302)) (node (lf 12080840850) (lf 14564335817) (lf 3506491) (lf 15435874400)) (node (lf 34636696838159) (lf 1117012018962432152) (lf 10604306462) (lf 6936723447322287325198)) (node (lf 1433647) (lf 1908945) (lf 10604019742) (lf 108862389141536))) (node (node (node (lf 1006739467) (lf 120960238452816) (lf 1006739467) (lf 1006739467)) (lf 68723570745373) (lf 14020088513050675216444) (lf 117656066375734)) (node (lf 1253527) (lf 13960339598) (lf 3391835) (lf 119855089713242)) (node (lf 18144022470673) (lf 51133398229021) (lf 16644104312) (lf 7969714098252183502870)) (node (lf 1369121227842846736) (lf 111830139851395718072385586) (lf 15435874348) (lf 103365099356196))) (node (node (lf 7600770206283894702214) (lf 139650796044462) (lf 3178761) (lf 139650460008506)) (node (lf 120407194820755) (lf 14430134467) (lf 3359083) (lf 1153009474932572172)) (node (lf 1368103) (lf 843875) (lf 113254932594716) (lf 120956346138646)) (node (lf 11363716799950966136882) (lf 8523817079) (lf 117659421818926) (lf 17181229094)))) (node (node (node (node (lf 1335435) (lf 17181376568) (lf 1335435) (lf 1335435)) (lf 101716906541208) (lf 13872496543863466164280) (lf 12080414772)) (node (lf 7674638256168252850316) (lf 7047028807) (lf 3178801) (lf 14362083414)) (node (lf 51131384569869) (lf 135804250415255) (lf 3506557) (lf 107761535320076)) (node (lf 11879653541) (lf 909355) (lf 136347764326428) (lf 96767761055776))) (node (node (node (lf 1630343) (lf 108864402407486) (lf 1630343) (lf 1630343)) (lf 103366643826842) (lf 9445854497302812229816) (lf 14630469686)) (node (lf 84023517438318590189256710) (lf 5167996939) (lf 3162439) (lf 1015908)) (node (lf 105014166282391) (lf 104576584816600607743361050) (lf 12482723845) (lf 96766553096206)) (node (lf 34637904994319) (lf 17248886993) (lf 139648580960286) (lf 8560226086891635212320))) (node (node (node (lf 81000834017446539126980612) (lf 127558113624156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564735) (lf 1720444884832141374) (lf 139646433230902)) (node (lf 1319065) (lf 53331750412365) (lf 3539291) (lf 1117019159747559526)) (node (lf 88521290481808) (lf 68725987057693) (lf 113258757996620) (lf 1153012774138593302)) (node (lf 97318457376912) (lf 2023603) (lf 119852807847980) (lf 6936768496512700645414))) (node (node (lf 5435957263) (lf 14161600707) (lf 3195149) (lf 13825065036)) (node (lf 120409073868947) (lf 1777875) (lf 3285391) (lf 8117315066942334484492)) (node (lf 783718705347707014) (lf 108203214782563847118798886) (lf 8321941532) (lf 8117396139432208695322)) (node (lf 12685090997) (lf 8523800679) (lf 136351119769646) (lf 8117414165925346115632)))) (node (node (node (node (lf 1597603) (lf 8117423179721670639676) (lf 1597603) (lf 1597603)) (lf 1531963) (lf 141303956299961) (lf 139650057355316)) (node (lf 1466515) (lf 5973352521) (lf 3408183) (lf 14362312790)) (node (lf 18144022454287) (lf 9076770979996205891734) (lf 3408255) (lf 120955675049996)) (node (lf 3154485291) (lf 13355992208999971373098) (lf 963857187447685150) (lf 1153022670414479392))) (node (node (node (lf 1646727) (lf 1153042463637340222) (lf 1646727) (lf 1646727)) (lf 33539064504349) (lf 1024123) (lf 16643981366)) (node (lf 963857191877664902) (lf 51132727140365) (lf 3408207) (lf 16644014200)) (node (lf 105014032031887) (lf 120960977617050) (lf 1105996) (lf 103363622961166)) (node (lf 105015240155279) (lf 974965) (lf 12482723884) (lf 1153042461624074272))) (node (node (lf 1179789) (lf 69823216705583) (lf 140754603131070) (lf 113262180548666)) (node (lf 14563942553) (lf 14027448465) (lf 3490145) (lf 1153003977374351372)) (node (lf 11208532131) (lf 53332555800609) (lf 10603446300) (lf 7010609507207108591638)) (node (lf 3959873587) (lf 8389599349) (lf 810743596881182766) (lf 8560118003799113007142))) (node (node (lf 3288604689) (lf 56630687948871) (lf 3260687) (lf 15435874380)) (node (lf 981886983952621714) (lf 1810649) (lf 3252619) (lf 8117360102938608271372)) (node (lf 3288670247) (lf 135255501365414) (lf 13825064988) (lf 103364428267546)) (node (lf 34638441930791) (lf 7986798647) (lf 981880382721572910) (lf 114361021104176))))))
set_option maxRecDepth 524288 in
private def p14334 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27c0f880ae91f72284198450182a21f0226cc41509b2140247cc05300d923de2348502889f0acc22748f587c20e1c20b48c5862622c626384d0915f014c0374441868e0ad422048a985ce0cf227fc34709fd04660a8811891130d4c2234881910e112a276c2d709d921ce0d1885a90cb0f7c42ec34d0a0a221c223485b848e112c46381728a3b13042694511864e21520abc09302ad141e23583648a0b0b8c1a684ff856a0cc2227c43f0346091c22744fb85720cc223ac0a30171074601c847503a113e61a988a889cf0c9c20a421b8436139a27bc0c911010b6e01782da89eb10fc27d44f3856a21ca276c3a310b5139622288648883110c462437584b22222112c441115d05ce2228224816f0dbc1ba40578046015a05ac02b016d018601580b4805300a403040638052018a016c02d02e51386222885c850300bc14044578882115a1bbc36f06ed136628e84e4891f13dc247447f89ee11fa25cc4f70971123627f848c890b13fc24244c989c21322244c4e1091112ee27c84f2896b141c282449d8a0e1272259c4b30975126e26c84ec88eb136424d439f89ea0e7a01cc475007112c625884b50a4e2252267c511099e0ce242fc441116108862228220845311141144223888a088a113c445044d111e21f8446889b10fc2264373887e217a19ac44306690ce622183388663110c198433388860cca19bc443066d0db61b68372894700cc25147bb806e1eea456c033115923ce1d3889891e3064443e446f81b211ba0bbc03502ed05e601a817882fb00d40be428d806e0a32148c03705210a2e01b828a851300dc144428f806e0a3a0bdc03502f502ee01980ba817b00cc05e40c18066030205fc033017d01b6018806c80df00c403740b9806602e2338c43f0ce11bce0d481a50de50b6e041829305b50bc617782f1004119c622184450ce123be203838d119123b601b831a887b101c1f4832b086d10ee21d83d1087923ae06f815c91d30fa417383da91cf1aec13f869e91cb1d0441c82c7106d22e62da86b302a21632287c43f1171129e1b783a507fe129a26ec4dd0a1d129e0b8837688db11b425348e387ca112621f844888bf100c22f449389f2124a225c43f089521960d1886491c30e34202837e91bf237c41144c189f2130246fc371103122e645c84a691bb07a41ed450b888a068c12c822089c70cac18c44c589f2138a238c4ff08e200e216dc2db098a00e2284c0d30099120e284848289fb13f42df82410b7513f6122824b0c11130e2dc82450bcd126601c847109fe12640e744a381aa02e2108c1cf0422128c24c44a18a0e12821e7c50709fa0f3a23dc50908f511de261850b08ed127e254849e91b7024c0ae44c588e213fc26248d981160132080c32b063903fe080801501fd235e23183d50679235613b82750615234e25884b509ad2346222825d115d131e28384c6919f02540264873888a03a41a78872919b12d425844eb89f213aa445c44504ba222a465c44503be096c11048c9850e0df2463c86f0a192316171833091871114075833489bb144426e488f86de223a460c3f70742114a44dc4df113522fe1aa8055058511ce2398038894713fc251431585c60c5245ec26908c111b6236849089e713cc1cf48bb88161172234c4690a1d146e1a884430a3611b4286844c912f110c15a8896917311b42868448916f09a423188b587ae08e2459c06b059d133628e84cc9137110c19a8333072a226a22cc44108b122c61d38458915f0fec22b44df887e146c28f846d08d2143426788ae88d711ac26f48af86660f0c22348ad81460302175c7bd06c6213a174c2e905d60082455c26b08c50c8607a84f086370c841ea831a88ab0ea422083fb04c61152454c441088e2214453c44107ee0e8422a437986de0de2452c287081a0e0a277c46d09de0e7a227c44f11470e7c286851d09dd135623584d490d7143423684cd0a3621aa436c2b9074e11041df83c308a621b419848a18a22133a436c86d099d227e00e80fc913b13a4290489b878e114a44cc3f908a512f627c84bc912f147c23484cf0a3611b4286834d088e0f0c198489588821152449c06b1123099c0e34885910a146a274c50709d1086e10d839e911f09fc1bc488d873e134c27c84f29117077c11048898346077c11444538882114a443c4cd110b1474286449589f21252441c09f015d22061088039094a11ce27b84728f7709d414547b781220572050c2ed067d027e050809f07b51ec60f0823285431edc3dd82a10f611ede151829f0f6d21fe06c804c90fb057c0b5487b813a02ba43cc09d01b202ba43bc045008600ec0bc801f051912de20483da88df02740fc80ae800b064401a815f02f100060058005000200e4140846f0a1212da43ac43f094e12bc236846b0a1a135419983c3089d21ce11383cd066d13ee227850d08da129c27d822107360f3a438c0ef01e60082437c51d094d136e26d836490db11a428f42c385ae0acc161415b82b60d0a1b4c2d706d121ae22083a70572114c1e3833089b70bd426d486985da0cf2433c51f09531444254486583ba0882431c441099a11b4286844690c3083420c44f185da0d0a10dc51109e1086610d80470431217e1ef844890bb077c11342f58a3a146a08cc0550231056e17982f5004105660ac804102b5216e159827f0591) (q (ReplayFast.packedGroup 6 0x23444508a051416091c2b048a18a3e12a42c689fb0ba509d613a827a867312a44508338941b0b9c1a142c985ae0b222ebc34906a6175a49bc945059d0ce649b833894170914502441787c6105a504c0e30685281e2c680e90d51149e4668527095e13541718895072b0e5419c4a0587ea0f7c25941ef841a07ba4e0c9c1119a149c46849d3869e274a1ccc0e90731280e143832291170e9c44a44b384ba112444584b29403091c2c2488b8a1a0e5c437888a8997132c110437f88120dfa0f6c49d03d922361b783a5111927fe0cd887e93fb0a0c13c49fb84862702258c1a1096127e60b884ab0942081a4fbc01b01f5019603281c69253144c28683cf099a24a2458c0b301ce0c5445883328b23097c1d481a30b2127d628b892693db09044f649f388160f6a4f8c2ed063a04f42784995850e10344ca49ef82e20de24f6c4cb09c927ae20489ae93d3102c455427784ee0a224b0c95312c1279e13482329267102c4d7423986de24ca11ac239046a078412a49e5880a0df24f1c3d307ae10e2247c2b30975113e1d5844e806b00d401b8382805b00b4247848693bf0dbc4ef48dd803a007c46e49e185da0f6a0b9c337073a05ca1ccc33707320f3a4efc3fd079d0dfe0b7837e835b01540d649dd808e01040eb49db8ec6048c39f49d9931608da4ebc26904712756203831c93a70ad419b489f8032227a4e8c2670f61273e0198031029127364c5823889a7099c11c439f856a0e7c25d88cd09a613ca47dc89905c623ec28f49cb80a201724e4c06705a1271e07a8236819f033c05f49c585e60cf24aac95503f9232e22488c7119525e61c384a6926b005c00d80fc920725e402e44b392062252240c4b3118e24d220bc20d07ea105a14dc295053500be1c78480800700bc001411986aa0462258c3fb0961003e03b800e925b026c4964971874e25c243ac35110e927060ef89c080af01dc02b49ad81ae055a4a8c349093523d61258950892f0fc447a430981aa0c22145c2ab05150dd62228374839f01d40e789ad092d270e20484628f770a943dd44b184ba12c444549c18342097411049b188122652265c8cd0a32112a18bc40309950c2618b80bc811f023c02f42fb85f60c241ed429b804e00bc063837b025e0a6c23e84870052001c4d8437b8056031c238428b86f60a2a4dfc08911f1258e047805892af101c191415f812623aa0adc15f12ad03de0ad80f70041127e0ef820b093e0882265c46508b9055606b8154898b0c2c1f5887a88e701144b1436d8a2a13141b6432985ea23ca057c985015d02ae23984cb065102a605580a8933f011c4cf49bd854e0b2c14449bb88fa018a241c48302a526e60c98216817704c405d445f88ca117a4dbc2a90511028e05180bc936b0b9c19f49b3855e0cba4cbc1f710f111de0c8899685b304fc47c4057809e0af402b4299853201dc15e804f08ee0b624d8c3110169000e25c847300060a0214dc027053611ca4afc04912bd024604889a0935f09b4231499b819e266a4d6c47b0051120e245848300c126ae106856c9353083431c41d180fe07424d3c067059d2696171833293470ab413d42db858e0b6a4d0c0d702b9267e021815c933b05840f4499b813602ba4ccc09b019e02f24cbc15f02d11f5e0dc87d687170b8c1c541e583ca08ca4cac38311fe0df24c9c70f0f9e069c3fc4991883e10a41ed498f806600c40a5498d81ea262c07a823893170f641a14989812223aa4c3c0b30edd05b60cc816c930b103449cc2e5127126061fc82e313011416282834d1101260e481845293030d244854887910e0cda4bfc44711ee1052251c28711920c6419183830946065400d817692fb02cc3a8497b81a602fa18cc287081a0c62164c2b3059125e6028823492ef0bd4460497581ea0d0a4b9c19703ad25c613f88f30a461304164496f89aa145c226496d81be055a259c3e704821122240c3910099029e05e80a5814e02941ed400f801e001c1638063050212cc240496b82ea070a4b4c087026605524b3c36310a92596023832e92c70104197400d80c20034016496181ba05724adc0df12b6257e022815c92bb09b4230495b81be0cba4acc08d11d502a605483da92af06440bb405980a20162433c6b10d020d4c35f4591912a219c110449b869a0d442c8423d8c3a174c11e866c87170fcc1938312807300e424d838a92a7010c4a9495581b208724a9c041043925461268560929f078411b494d849e11324a5c885124d2526046805e928f034405f4945810a017a4a1c3df089525061f78456927f0fe422b447788ee015a05dc0a301750cc61e38395066124f629285171277115c1df844692730fac1ed48c9881a232249bc39d045124d612084e492670fc41e7493184d2118a18fc27d063d24be223888508ad21d612380e910e924a61cc833091370f9c494486390c6226a496c0cf017124ae206837e9253092c2254927849a0f9c225492587be222243ac8750445248e06a80be9243064c0bd491f82a21ee248ec3111091246e07282229233102c23149178eda048c3a1491581a202e2489c1e107b524461f783df1215243e1f28446921b102422e490b90c60cc41ca8447110a114a484c32706cd241e2348446920b0bd4198839508a5240e44284488a0f0d4c44482d70a0e145a480c2e5061523fe0ca817691fb) (ReplayFast.packedGroup 6 0x1f403c80810df901f6374807d0f291f161368148810b00c4042804c8f7f168c12e85b68caf19f41a686a28b9b16fc2dc85d10346195a23dc5c30b920cc42e3432d834e17320a9c1230db9018e031847b02a502f621c832d065602f2381c00d0bf51c0609e892c83eb1bb43ba810b0f49061e1f581f507b506160c387f1030a1f2a0c3c18703161f120c1c701030606340bf87de83071c043ea81830fe51c060c0818f03161f6a003c1b3000d047e379811f023a1c92075c5790abe03ac2c146f38eea047c39546f18b3618540a885668ddf1c0c37987d08ceb16042208582828302f40a04657948e089a326c1e10af1180e3df81170ddd0f4e17188c5142d0c2e01888d8854b0f4c1ec830a823f047c15245e982c205e21fbc3fb07ee0fe432644e983ba13a20a5c98f02960514043804c89d3076c31741ab80d6071a0d2c99309d206940d5870089d31f1c37844e192ce2142236c2630ac5105623684e0873f06ac1b8c3710b9904062038100853b090c14e425f84be19d432b82590c05097e12f85e904c618ba12fc25f04ba1792187c74b02461ca214ec1a1073d00e61b8829d007108e61f382410965085e0208216816f0fcc27484b5047202dc18784148cb30e944f7447d813a03f222cc20d07ea1062198c96f088100b613e89e4805307f40f18176801b289451e85e08013089422b845909aa0cc2003c17f001a11f40148007001200b2327c26b08c1192e4b18936832f065c0fe4225844a149428b83491275089629284590cb2193c29283a708ae08941fc864a8cb3149445382250cb122761e682228c9f14944a082250c7d0c4e19283128c97193c477864a912b0c5c358488781d20d4442d4551856a22541a688868a970b7c4d344bb888612ea2a3c2e904f114a60718a0c804f151c013855106ae14a2013c54b004e1542445c2b511f50db6131888a804f0094013836c911f1b1c36286ce911705c444547d18e22069c3e8488b911e22744454447872e288422348b185e60bb41484229855e233a04cc099045105961f381648803100445846c586961b124abc25913f101be045806e85df0bbc4fe491387d6244a0fec3eb03f922c617188b09253110c49444a3881a128a247c43f091d23d61f389ec826304c449642818502093c12685ba8ed700dc01982ed12ad1d9e3b382c70ed51ebe01880330a3b049c0928724897300dc01887b50e560b1c3d7447f86ba1ed2165c4410a3a13b2140c8f50acd002e23f84b900c6002c140406f859601ba271c2e5080e138a4c2c1e113090dfe13f838a840f12d425083f5041a105c103838506fd28de20383e9146d007600c801d020502d606380b48a1300cc2844a498a16291e4638372948b09ac22f47fb833e090c0d6846d0a151f2612c84808e071fec38181ab0f91290e0b8888e873f110c1cf498387f2260a520c3e5111125d61738974947f0fbc44289248f8f06a43e34a1d864e0fcc20c448382a22872152c1290ea109d61528274845304740618482837f0bdc18183da80c30fec0ef8228805b00b40304089811206fa0e7c08702b9013e02781ce81a300f40ae40bb81a202ea4d9c0db13651b1e4a88a3f06960d3c3634a3f92a21632362c35506ae1b1246dc0d711b50b6609a8158837f06fc16c4a3d84ba179a51dc08702a928e611682508917068426541538916054a360c0490096085a1b6c3e506da243a0f6c1ed0d8125de33782590c8513664bb851287c30d4c226437787e20f841c384d906ed236615788d8946f0cac21a491185c62442425c5bf00aa15e23a4c85110960b1c3a44a35807a00fc18b832f08160b945194971856625c21f7c3a707dd27961c689e4946700cc01b832293bf0c443b94211831608424bbc2e313bd22561a684468a4f25dc2864339823e1d02114c2e30a4e0ce4114851f072e2252447c3fd111d27e61ff89f89463103414388d107b60e0c052899c945f1434226450f8a1e089a27ac3c907820f141e584f4945b038c270489987d6056c0bb819303f90e5617a84cd05c60e5444c488f8746223a485c2e307f2242a515c359124d28a60a28053029108864638220944f05442c144e787e6139a0f6c1ed0c8524260a88908944b097c1318626920b13344824a238752114a510c88508b1237e46f87cc9197068412288ca889f0d6422744b387f612ca141c2830645287e1d38452891b0ae4246443787d210da49ec05301f513fe1a383c7912e24f422b84d5078e13fa50ec0e70ee9286e3a481230ee528661a788fa891b0e9c47d448586a2285a1f7c3ef08a5040617281008037005c00d8102801b1214246800c942b035c43d41ed83da1b0a125c2730f6107b650a858e82cb226c125816503da144a50bc2e309f5285648d866f0d0a1ad41ab841108ce249428a8517097a12242ea824f117e1a4c50a82e7142e25d42db4a179412046250ac5d500aa0d6c3908a13928a023c167491b91421ad4450858f0d86091c1ef821f08220d5c233844b0a2a143425e886f1236142c2db85fb0d0a17541298055117e1c44349808f116512ee15a84ba942309ac4c6400f8526003a445c3f9111527e60ef89f90a15283e15782e0879f10241be439b89a2135c1e788cd0736089a505c06b05a52816463850a9237077c12d891a94072334113450b83be142a110c1a3044123462068a029143))) (q (ReplayFast.packedGroup 6 0x91c46c810285b710140e8c1f111d1057e505828501bd040e259863881bf21c41a140cd819a037c081815f04d607420afc34104ae057c16d43418206037c0e8c9990289057e1a08103819a057c071810314221ac435186970d66074433e4103819a1d3c081826d05b619942f982590c71040e051874f01be28a40814397870e1ab2066c585072e03341a0c2ff06810e5e0af88c4819b057c35880cd01ea126a0e8c3df05c61542066c15f08e6037c17f8467025601641298711019a0742184c3970a1d0b6e2c286a30d6619942108638845f1a8c34b867d069e222a0afc58501be057c506835b020a05de4a2871882bf16140bb818d106a057c0bbc0df083a05dc0c689cb05fe17020bbc3e90f95057e1f4825305ee08b4076822f084a0c2439440df81be256a09cc0591419037e06f84310866057c4c483bc81bf046c06f8139026a04dc4c4864704ce23ac0af895900860b3c506835b0f2a213c3a288130ede1c7c401818b04be031401182db0fd621240bb801f136d191e06f8135141a094c390442183be21d206fc15f01bd0ba63a0880f0ffa1d943f3825f80ea1b920dcc1b703721f6206fc0df11d626240228043007611cc1f4825f131a191c1de84210e9603c43e581e505d2244c1afc35b0f2a0d7c4174647931223ac043847304be0fa40388043008a037c08d841d0e9602ec3e581c703ca06340bb87f9101a1cfc3b186e50fc9097e4c488eb010e11cc167825f077a0e34154870284bf2624475808708e60b3c18b8043008a037c0e3874d01761d3c00e89b713ca05ec12f88e5101e1d943f382030c8d1d3e17382ff06791d3620e874b87d2029c0a547298ee6205c42082010c711c863ca88cf0c070d6c417432d865a1fd204cc0990c061ea236cc6830d52110434f4169833205a2367c69f0cc2090430844e189c21f02196c8df0f9a0cb438441218f72048441d40998c060262094c7410f0604a43b2401980de00644de43398d9e048419c46cf8f06049c39446038c061e3c3a546738856108c1ed4603824204743b24125908204943b941538dda054c36c45fd8e821d9409187a880a3014408145c1905e1e94089870e884f0f9c428412b8256093c12385c08257176c121867280c31b3c36686730caa03a403040cd82261e9a064c0c7019a1d32061c0c901861d6a04cc77502561d42040c08101310b7616e82df10fd106e13a82d2822b180c08881150e4101ce213841b07b5018e039806287ef03143a742ad87ee115a13cc2ad054e09e2175c45311820e9c1d485fc85470a8c175452b8cc6110432e435991ce2162047c08f031a1acc2c28359105d0d7e3598585049a18521acc3590cf9023e1af882f06be023a23fc2810b1a174c124861c86c30d843c985bf049e19b21b0c5790ac209142c6418993c607f201cc18900710bae175885286bf0d7c1aac35706aa1a0a1afc57d06a61632151c2a308fe1ee2151c35f06c221320e8c4671061063635985cb049e1612047c8530f7a21640658363109e0eec1db880310ae063415181d1011e1c7a0e8c0230352044429581d0924321b44c048e78f820d7c42a48d987ca1ab2467c66514021aca462c6b109371a5c35186b50d66126c48848a18d661994120861483ab0754339412f8e5604bc3a8488f86c220f2439c3df10e5220e17f810483ab075436a4347868e21ae1a483530cf5218647b845890a3068428743f18cd2189c30483f110c1210e319820d0c1d20a6106895683ab228432a41d383a6075402647a18346221a3ccc357124d1cb612e86328e3721b4435844a809f06dc0274717802e27da385c0e30a1d1c0e3a4868a8de7216442883610f810c3e3de876f02461d12006c00d12ee1c0a08fc11f061e1bca325ca1b0f8113c64ed87a485832484385411f81c6047a15fc64b09e10aee3d0826e845f08bc1ed40078f321cb403a800682130424427871f057a211a084c1090e2e0aec38d4109857e0b044214105820a20a408481130dcd20a63ba810d0dd91c664cc8142820f1c640838775022a1e1a083c107021e1ef238cc7a50efe042441741058e3e1e1c08287bc8e17056c0be81e303f91bae38c870b0dd51f7e3ef87bc89fb13f43e0478b811623e227ec78b023a1dca11ec4fd0479040e04e8102869b17c41a685f8901328341ad47f3809608723c9c243048e174a3a9c5b90ba616fc47a85ba868f0d1c34140078f321cb43cf8753000e1e4a3cfc79f0ea6080c3c947a1933a07123c4c78902161c82375c6eb022e1e823cac6570f291fc611a82528fbf1e1c08e876e8fbb244c3ac47db86920cc23bec9c5113d1b9606287da8dc307d437286e10e1a04143be46e5820e0454372470b822a044c3854383870626c40b084b68f67160c1a485848e331ecc41481110e311f6e10180068fab157c3e8c5a3048e16d2025c04b12c91b8608981090dc11f2e0df81f30eb11f1e2c589ab0acd1b9608886e48d8f1b1c2d5423f847e093433647958d8e160a32bc88f06ae195a0a4c26b02910aa6154828e8eb3036c4414347868e1aa2102c759101208143ee45478a8e00823c8c8e70d21028e06a80a280ff1824302861d0c3629242ee407b86c220ba03cc07b00fe01e203dc079010601ec375417f831605fc3c8478f823a04943c146fd88b608ac1ed46e980a601ba1cfc363100101f61cf878e80f3) (q (ReplayFast.packedGroup 6 0x249c28a84c109da1a1202fc2a9073500b60ba823f016e017c1aa802c80bf1a8434f866107ce05ca016c05902ea02dc02f815f0d220e9c47985230d061304016415f87f2249c28682f511e6115c396865e80bf01640b2805f02ea02dc36183e702bd00b601682c882bf0b9c1f480590d26101401a86850a0e0c940af4175816e0d5402f826700b226340b2c16503aa1a5434f822f02e907560ea8691091a1aa20eac3e7124e242c28683290d1105960ea86aa80bf02dc1aa805f02ca0896350869f0d36149c49341d5873a05d4361416580b202dc1aa833703aa059449385150a1a13ac17a82eb0d26190c2fd8a430d7907560ea82ad0a3e11a44938691066a17e20eac6930d861af4493827f0449017e02f8251047e09bc006882080bf017c0ea42258a2a143426082f5127e1a4c2fd83ab05921a120eac6a10d3e252c1d04165872a1b0a066c22b11d1017e02c80b7019a05940ea839d049a017a0eac05902ea075436141658d56089435440cd880a03d44c588e880b302dc0b280cd00b21842066c3451152097202cc05904c6059412a847f0c36187430285bb078e250c1f983df061218241ea81df034203342878a090c250c2630288ab135e18242ee8207848e142c463894283bb0b8c494416584c602dc0ee869d0b8e1a7c31a835703b608340b2869883bb11fc12a80b706be016405b826308fe09541e382e706860cf40718345106a081c4e1830903ba22cc1dd81aa83bb077435f86410bf220a435d41dd83ba0f9c42885cc878f016405b8a1106bf1b14301433187c61162184c66b0cda0c9c1f183f111ee249a0a0c3e30d5218dc430814084c70c5c02c425d86ae0d2c312422788ce20d2112c3f9124e0f9c286898105ea288c2f84059844e02dc112805906121e541ad869f0d2a184433c85c704aa0f9c1e3805504ae0b6c38689030cc109261318636844b02dc1138059044901764e5894900b908963ca847f0492089423f879504ba1b6433685d309ae281c0ee835e84bb0fe41f389810cc60974497422588fe09543ca835b044a0f2c30983310c1908963ca835b0d521a0c36c85d300aa1354386822504ae240a1e5c3f907ce11ec4c0867b125e015412b89030e190dd611f8609048e1872124c6130c1a0cc430e405980b2283407180f504910c26117837484931a7c30886610d9e0f9c0ee850f0342171a02cc54b141a038c07a805904a20d8438782490b861834341865d03ba109a124c361109601542e985bb07ce07741848982844f089c35086ab0baa187c12486c307ce14143424227816e175430f824904aa1b0c1b683570cde226c0ee81a10a1a21bc294822687931fdc12f87e2878b00c401b82d2873b0e7436143c18b76174410685bc87530dbc1d284ba8747184c31b820d0d4d0e8631a84550bdd0e76126861e87372354148439987ce186a1cac5f904c6190215cc4bf08d228aa117c24d0c21075634f869105720e9c50c868280bf1a7c34882e311e60ae41d3805e82eb0d440ba86930c3e08bc350417582ea183c0ea868686db03d44c589c68283250c493862280bf0db447d405d80ba017c4a28015008205021bac6210492176214ec1a1035a1244266886f09e5040e15a829d0486040a1b6c51f021e133a1afc1a11405040e1e08102821b04343bd40d3834210540d640a781a6029a19bc3f907fa1af212ec25d0c6d040e1e483c50796040c19b43358c820db435d433387de22144a1417586a21c6a0b9c4b30c69033628684cd0a2610fc1718351073102de2c280618d66063434b817300c2100c35883df016e28440ba850d099a14540668a110c721a8c35782e3066617cc45b80e313a619f2199c4eb12f21ab205bc06102e6100c35883df019a02dc21f86390cca1a8c357869702ea077c26c40b780c205cc20186b107be0f5405b833d068a112c286886f07aa0d0c07186650c720dd42f9828992ba0ec445940b780c205cc20186b1019a10fc33286af0d2e1a2c31c83a303be02dc356417380c222ac0b98061112a0f7c23189af04ae199435187a10be505ce03080cd142226bc44a846302e61174111ca0d040f04fc1d882ce82e70f7c33286af0d1617cc1b7844f0cf903363598061081222ac066412b83b6081a066c061062e1ac41ef812b0892018418b86b1081204ac066822308c6095c4d7850d0cca21bc266828901d20d4444e81728447270c12b83eb07be0b9c25b8a0d1152076407183450896143443782230cc9033603083170d6204ac06641758f2a112a066c3df00c210244d789c304ae1124289850d10de033419981750c150cce2748206819b18bc06685e4845f0b8c11784fa85b7112428684cd01d20d4419a8333073a0f3428742898bfe142c328406180c21612117c4d513e9018635a8061051225d40f08795031a08bc26980e30d661a5c3518395145d08be2f983a9045d0a26030897504aa0d7a0eac35107ce242a0bac0cd0bbd040e222839a819b142c272860680c3199408186d50d9a03340ea86550d620974030828905b605d436988a70a3e12a44fd85da85b70b9c0ea86b107d2195436a855d019a22840af86d3074212c42ed42898caa077c36a83f90c0204ac2c8410382061ad20bac3e9071a101416d843882bf23844f2838d080a05d421c88dd02be1b0414440b787be238c1c380b70a250d0628d88c08207) (ReplayFast.packedGroup 6 0xde40dd80c504fa0a5c03a8003059a00040f184a505aa018c0f5821308260daa0f1c50b119a14642268204836b1aec4a186b881d30d1c016835b04a60b043f18171036a19a42e786a501d219fa0eec50b0a5503ce204838281df0d7440140818c82020414485e0819724cc2b180df0059020602380811232095c0ee80cb01de00b431b88a9068a23d42b240ef8c6e037e205893903c60b945198919115227c406f82fd05dd032e20582e5146624643168a0d01e603bc09e856b019600b40f1893883bb189c48c8257062e068c31f83df03b9020602384150c720fc41a48317008e0fdc31f863507be250c1f983270a2e0b6c04043f78c561f6c31443f1862e18e402383f10c6e22a41a2841507ee18fa20ac627048e15b21fbc3df1286144c25a863d0c6a139c1c3863a87e318dc111c9c3044624321f7ca0508950f4e122822085e312041e9822083bb221c2b6417d808e19b41a2835702f9075e1a481dc82fb0d24454857a817b011c3364067805a15e2023c04714221e52023c06704d6117c0238219005a28441ad85690aee165c106881280cf09ac22f8047005a27a450883f08097184431a820d0d39011e13588ab07aa117c4e189e9142205f450980b706b61e540eb80470096019c1dd80bd05e20fbc318867f02e21faa1f7c0550b9221942e842f18e261bfc0d886f6817b0bc433c844d0a2a02f434d819f07521a521ddc5f70bde17ac43285f08097075c4ee87b70095075e449806b07dd019e50889e904d6117c1f8817c80972844135846106b627a405b845f07760fbc15180670096075a1f8c57d0b02160c432858a82fb05f42c643ef84d611841dd82ce82fb2844509835b0f2a0fbc38f4047858205f40bd87f1003e011c4cf804b098a268c15143ef8d0601542e943e785a600c42a343d386ea159a1e7c05309e10f3651888a51192078c47f43cb8ec604743d243c988160756172892d03a90f1e48a8947014b102c052434f925a0262110c221089103a61a780e887430cec07e439d83f211da1cdc30d016d0e560f983da87171d9c392437f84c6205a1b8c02d0acd0da60e2827284b71efc132825b0cdd080e39982030e4d0d9e01988ec862b101c1f482e507b5020626a846b099226941b3836501020c52163c1f105f2264203bc1f107b5002e03b82c700150d7e1ef897e866f0cdc27e435584fe0f4a1a5c3eb12a90ce645e856282bf057c413433791f2192a19ac08b115d08ae51b843d033a08aa124c46d0ad9040e46083f90b2903a6074810281cb09242f840c981ca03242d143338b1615e448d856c86530ae422b4309845a1cfa181c599049e16d2178c5c7049e1a7a175c0b3115a1d4206cc0d911fa19ca161c9170f710aee4878586804b00943e6412d85760ce43ba812d0e550aee19c87a88573157c132856c855b0aec0e342ab8b6a09342cd422b845610f214ec349124102f62eb847a80730fa405e4025804a00e2148c2450915090e121829c81cb039c0728662816b121c05a42838b6616b419385a881c303843f942798b420c9c2cf42638b3616cc106859c819303a42d540c38192030c1fb879a8457040451b84e3055614220a0c22b028105d60ba860c840b1afc30e820d0c8100b612a802d08fe20d20ffc1ff040a1d7c10187e081a7090c069425d8ee21fb440a880504be1d1a0ffc205040207fc3aa404f90161fdc39e870d0316013a11fc80b0eee042c38242178d6226a430a402d805a085c4cd810108cd069641987cf104a06941b8422b836208aa117c7e10fea06cc39d41ef83de20b2065c02105e20a0a064c0cb019108ae0db872e844b1cf41e48760842f00b4172840b13360c74181875883ab0bfc18e41758d020834318415f905a0c443b141418fae1cd2068c043042d016601d80d0809309bc420402d828218440a0861d016e057c1ab814102ea186413f81d5028200b402c80b7142209443048247104e0aa44588291051e20b4022804904f205740f7c82b06c61e920bac0b702be0d5c0a0802d02ea0756309848509aa145c487861682eb102450889af1386182430285dd04ae091c0d1850b075613d4256848f0c19057e02c860f028301640a08687016e1a7c1ab83e7049a057c34e89430a26143424e84cd02ea1a5427d83cd03de18d20bac1410d3e057c34e824d005a284412881d50c69057e18b802c8283050405b8175005a057c128823f062e1afc32081d584320834406415f94221aa40b284d1098e12d452286bf07c60dfc1c584e70d7609f41c283ce828300b40ba80b70f3214340a08251062e21bc12683e7043220340af8327041a141c318415f849a19ac31f86810a16057c2fb89eb0d7105060ba80b70f3214342668485049a0d5c016826b1422117c3538327028105d602c869100b202dc01687990a2612d41f383170d1e210c50e402d805a1844016861d00b202dc01683570c3e183c30688f30a46147c29284bd08d211ac161844d02220da20b9c2d712e105961a58a16805b00b402c80b703da0594343869f0d3a0d5c117833282cb00b40f68059016e059434886bf11e60f8c1938521096a1164320416586ae0f9c49385130a1a12d417a88f30d1e0c9c22c863282bf0ae4276402d80b202dc0168355044a057c0b285230a3e130423489270d221aec276868282cb2304479868c82bf089434986c30d7a)))) (q (q (ReplayFast.packedGroup 6 0x97c0d986df0222158a0a3c9d102b504b60a3812d0b59054e0f28716806f00dc3d44049801a01220a7c1f105f505360f9831482930fe41718905145d04e6099815881d71f9c3fe81b30e81032606480ea825700b415540e985ee1f7205fc0e9016d02e61018738814b02e405280be82530a8c1d88358820b251408280d7039d048e17289f280170a4c0054113816e16b2055c7e90e861db4400825f102102662d6892d02b202642fe89450e2902660ac892d013210442d685850eca044c17f87a90046053c0a68111104217f441d8997101e048c055818b03021ff43f381bd137d048e14f829510721ba441b40ab805602ac27b41138b0a048c089883c824705643d44099813216b2055c0b301550266496809902aa021c09440f78d6a099431c40e98b0a24cc2f9863913d22254359866507be091c17283ef068a0cf432b40df87d2101c21e80d9146d01d61a98075077e141a06ac57f04fe162201ac0350631034e4be89230f71032e1ef83270a0d013607c804c818b20e444787a8817b0af442240b1849e112201ac287006901fe1a288a90d8d00f601e85a4802300444ff406980220b72030c01103a501660088228805f0044017404d802203da010c011004100fe008804c807b10442d689250a2612d4198828305ca16b44928513096a105c1c2820d06a616bc24b85b1081a24ac0b783e3007a0c9419889070a0500f60ed85ad0b4a0fd4492851309420824058831c80770e7c3ff403790760d8c41c40338f3a08043a840318aee0d242b8401391d20d6a008c0590aa6004c008807f017a00c407e8549139e095c2a284ff0a7d00c61e28031068a22a2018c03f007600cc17080bd00fe00f42a980370062018403484670e9101a6071852d0a62156c07a89cf07be14f412b844710b50186019852d0ed6018405e803713ca150429f854302e61532019c07f007600c4019830f078a04e429680130022046c07d803b006e00c4019803f02a60c1417080c5071612e4034812302220c22062c03b007e0b8429680310ab2155c0a880550e561eac14c87b4817b00f42aa407f806200cc03f80bc807b00f401d815d018a14bc2968553146a0d9c062806106ae0c5c01880330f8a05242a7853b0a6a081c299406180c216b2062c031062e28d41b380330586153c2a483270a8502f608f852e80ff00cc018814280eb136c2294069806200cc2fe87af0971019e49684fc80c71e743ae811d0ef100d646482b1114a0654206803505ca234406a804d00c60b444e480690945018e17288d101aa23242068035056222940ca82df0099000e16081fe8003000c00080bc808f110422182b5033e2232000c003000202040238063135e0f541a180e30d06174c069858c80c7000c00086830102174c2fc87fb0b19011e00180010ba61a0c35482430b19000e040804700c6077c033807f07be0a24095846304ae01d40628795052216e42e185c90ea6068c00140c58102077c02380cb01be0bc203ac0630102077c03f83df0256118c12b8289062e011c06282e701d201d2062c12b08c6095c144808100c601fc1ef806703be0c5c023879507760a440d182f1018a170a095c2890102018c03f83df03be0c5c02383d5081601d412c80e986c20882062c0030b9101fe0008063062e1a042e88867048a06842268515092606b42c54067862e1ac403183df00ce24cc05b40678102077c2f985cb04b20f4a031c0470002197412983611426212c38883b30df5000618b80470002246423189c307da019c031866b0cca19840be8669064e0d7c1c3866680c7019c000846307aa246418b808100c61a042e8869d10ce1ac412281a10fb61134353850d068621bc516406380ce00040e483df035602040ef80670002118c1ea8919008e0c5c03a806304b2088203ac4c30b720eec0d0870b0685019e00089c312320c5c0e480810d661afc34f86bb064e019c0d585f880cf0e940b883770d6d000602383610001018e023836080070f7c04083f507d6249428a81d70752171c2e7840b12720b941e6400184da095c0238317010200042fc85f70bce17ac2dc83df03be0684265834511520d32000c26d04ae011c18b800100c6000c50688a901c616141a286b110e61992031c0470102174c341822304a6284c2c686bb005a01540b882c10de9000e00083170102000c28588cd0a32018c2e189250ba1018e040850b119a146425684eb03be095c18b8223141a22a409f834505a60a440da827d077e1962001c001008e16fc0e6819f0396000c33080df00cd000e023865d062e19ac4928513096a145424a850d07be02041fa85390a6e10fc12b811b058a0c9c2738419041e000c111866880070dbc1d28171071213bc0dd8471056e26ea000c04701020004001834700c6113428684cd10de0772031c66d0d061aa428588d30881000e1cd8001808e020400086b3112a0dcc286886f0a161992000c26d04ae011c18b8081068e00042048003089a174c33686bf0d3e067c17283f5114a0a1c191816f0162127a001c40904da095c02383170102144c286886f0a1619843358995114a04ac0b0893900fd00061a38671023603a4000866d0cba19ac33485bf0cc60ad4492836f074a067c4514001858a077c28581a3095a12ac25788cd092a13ac250846b0a3206d41ff83a5094e05c44ab820b031e) (q (ReplayFast.packedGroup 6 0x19e445f81190d0e0a2403f40a7813e102c201869d07be102434d8635014e08ec224851509d625e434c40a78816027c05383d708b608ca053c5c7106a093c2c0409f88161a7a049c3571299023621c800d0869021e3b7891d10a5020e4d082ff0602023404981091342024c17f8473010e19e418b86830cfa1a1416788a90cee0a7433d405b936a1e52006c00d083e0742012c25306c207ba00fc3cb0efd003620f801f001a033400f800d132e273200fc2510019005e37686dd023a1b9a009c0a900230f3c07d400b8622002a006c87913b2107c0068429013d003600f8017001a00444b581c302da064c2f48012803f0ecc2328271002e00340b6801307b20ab409f83428027107c218816313720374009808e802f107c0f488e8801b08f436083b108ca107c2148431085e1044137800d1036208c40e80110fea020c00b81e91322278417980a70ebe00ac063827b02d2009440c40178d82034400f801700b609ec0b6832c80231b040688010801f046c1a7400b8016003c05a411f880a0df413b891280cb047c03f4061857a19e2022c041008a095c006806100c903be3ff80ef100104960a887a4822f0ff41aa411586a2039c44089a481f30d8407c410f824a1f02075c141045d02e605c80ea821b00b43e340f1853e0dea06dc8f10389033e1f58394807700ec3cb40bd81520e8448940af883a06fa03ec83f036e1d1a037c06f0f021c4c085881e80df01bc384810f0dc501be08b810c80d3137448440598bf6229c2fa894108ae217c2fb83f90bda23bc2f7404380860bfc00388350de60632021c835000e13840c6400783c2001c0378237003303d41ad400780fe01640218069076226b400381e107d608dc067864b0116006447c87b1075e0d6c17381c10702055202cc059135a023a037c8db00b2023a021c1e113ce001c021806f1422033c03e87b108b6253c3c5864b017901f60378a11135901be021806f08b61ec2037c64f00de07844f3800700b2033c4a7878b06b60d642d68795061d01be32789ac80870ec422e400783c20fac0918007012a010c3d880ad00d201bc10e80ae800f001c037c3b503c208dc3d880ad00d20164139847500de0714095887d0695001e1d881e1046e1ec40568059027a04d44b1831b054e0ed441a8007007e06340cc819d06b21c8c37783050ac204443d6807d0f8502f605e8834817306e439881b10e6d02be23380b880df014c037831a80d302b4034839100b20854057406983c20c541da80db01e2055c0fc8059011e078411b896312f601a41ad833506760c143398991034a192c05e40f180b20db41ad88db011d036e18b805903c207f406d80930116023c078836d06b503c6478816b06d2079206dc059005e02be1d8843a80b3078406d805901e20abc1f580af02460cba057c0af0496078406d805901e202bc4f38115046d04ae0c9819103f904564b682ff12c6119c41a8115025501660b0805881e303b40f0842503fa23c420187b101b602bc11b809d04e60714029833500de0c2c0b3830107cd03b60f081be815f1ec40f081bf129e036c07680f1028e09ac4e881e1015e101c160816308ce07e40ad80b881e3253c18081e1037e0bfc07680f1027a04fc07a826b13a2046c44c802102de101c1778a0f0f2a119c4a9809504b905be0f081bf028f26cc20e814682c3066c0cb414783c206fc4d98425000d02e64038161106a078419081fd028e099c1358007046e038c380816f0ac602e42b6416f900e0b3c0b7824f0b9217542e2835110da218a0b7c5f90c8202e605c81b30fdd05860f0816082ab103c1ed400783c2001c0aa8161827e08da003c1e103fa099c0ad8807028e046c41a823712c61c0409a813f022a0bfc061800702221c1c36f86f904be1b6a0aac1e103fa099c0ad814702c208dc403811b106a258c09a85610ada06a43cf80b90e0e055437c4161827a08da0adc09512e504ae41a836108fe078411b87b1106a0d8449689ad0abe258c09580890c9504ae1168835100e15840d4872281f3094c41a40c98492163a03fc0c90b5201d42d5803d00fe16d405e8148819301d42d5803d0192157c03f82e5080e16d407c871b0a3604ac2d340c9807a16cc03f80750b5603242d489110b69032601e85b300fe114403a85ab0b6a0f7c43180c902c2119c0ad41618b6a157c01e80750b5626142d883030681056e10c837e825723bc46085b0807b16dc2da80750d8e04ac2d482e50816246445d825708ca16cc1ef803d122624e42d181d90522166201ec12b0b5222ec232803d0b6504ae18b85b300ea16ac43285a4817b0c0c2af407580ea0c5c05e403d8b3a00f42cd40f98abe04ac48987d480eb16d42d280750b6e03e4233815b0b520afc2af872300aa166207cc0750b6616dc2d38a3f0b5901d62db82e70b6a03e42d383a70b5a169403a81610b52101c0b7851509820b24496831e82c305cc4794075874e0c942d682d700e903e62d280f90b52101c0ea886881f316dc2d683f902fa16c420289e511c223a4142816102de143417a845704ae167412d81e7004203e411a417d8b6e16b446081738a3e11a40b7ca410b5d02f62da88a9068a02f41e485a8817b16942d983df0b5a0c3414189250a0e145c2d3846b11520d9416a82cf128a0bfc38e83050179056e2d685b308a2119c3a7851082ab) (ReplayFast.packedGroup 6 0x5417f805c800b046c4ad80bb12be04e44cf896111b60e4c1a582cf015a0c140488005051e00fc0c1807106c220843b180ab104a02e439f829b104d01ce009801504a500f600980150021004e0098463062e004450880651472086401e847f1019004e173834300da0b9c1f58913019e118c45482ff0e0201cc03f8361002501ce48980bf00ba1172036c159026a118a032c92d141a01fc0ac835b0f2a1f7a031c92d00fe012e02585fc8063086401e802d00fe1e7445c806502a209344068031101e28e44cd8062806318e413082650be600c40f6406b843200f440b404b8a3a04ba01cc22d000d009e19583e9004e106c4804027880e0cac18a84e307d200e415288d5051623843dd401180960564008401f80fe009c04e893c802301b41ba82510096007c03f899b013a004200fc25100d6012c03f823d1336007a036c0550af2159c2c6824104a2086401e880c80d70564025c02d06e215e4000806b1266158c025856c80d700b42c6857906e2163c11c856c80971f242c6403d80da1f1c10b811b02b2081403a807300960b9c1a18281024a00f4128404b8236056410b80750746120c025806b01fd01ce10b815102360564102835700e60d6c3de407385ca0814039834301c605d4444851709120a0408c83c080eb043413187c7042e119c0ac850080e70f7c1cc406d821a098a035c263042e00543e3815908c60494116848280970814025806b0c3618140868263042e0d2419384010f8d01ae102824d0f8d01662f9806b148a17e42b1802d06ae0784039850d05ea016412b85b9049e01b418a85ee80e717cc2fc8563012616e2036c06b148a17ec2fc8149131a17c2004c349001101ae03580690bf501ae0368257131a01ac2fc85f707be039443180e3046901b62b185f908a217dc2dc83df0162221402c406b8ac617c41a885f8808310ac020406586e21bc2020c42301b100ee1768407065610dc48980d1045500ae0a18064804f1e9439f81271041003e007814512322662007c00f00fd005e4a2823b004e28ec03a892d00561f4400b811103e900ae4ec835a804f08ec029809d01f6009c003847e804f014c04e80fb0476009c3d8847e804f01d4029809d01f6009c036804110f60c1c05e801504e5009e51d8945011201e4029809d01f608c403a847d06760bfc035802b125a06bc01881c1060611fc0c6815109c200ec23382c700e6030c0bf82a1004e126203aca3b047625143708053013a22a407e406b947624b44a286dd02221d42034c0151155019e449806b076a0b3a030c7631056209438780b300c1017e129891304a900f600a822d08c500062c0803d01f200042af858d0af211942c583df0ac2232c2b6405d87620092000c05d000215e4222857f0ada15f4159895d121a158c2c481a30756290c1b7821a80bb16342c284650b1600042bf80cb0af9015607c8465007b163c019c3610af215b44e08560806324c400ac40b0062044c08d803108160f5c1e88159006600f405280c1115a010400a89d700da04b201ec0310066027c31c80b3023605642c287650ea2049c39289450dba172c02a867c8067027c018863901661024357811b02b200cc205845b04d217cc0b8899913be0cdc3ab88770ed100ce20180310d62027c01986b310ca19f2019c03108121abc20180310d620fb41ea86a30d660cf41a2839706bd00c604f8409006600f402f806700ba157c2b98a11000200c42b881170add017601e805f00ba2844362835b10a50176019803d00be0172033c11b00b9017e01985bd013e100c20583270aea196c1278357089a143428b84cd0912017c3298a1104f2100c32d824f07aa0d0c07181190c89017e193865b06ae05944d2864901ce020413c405d8ada056448f859c807b00cc2de8403013e00f402e859d0c7e15b41ab806912990176019803d064a027c2048a11000221ac31e8637022e18ca01ec6410067027c02f83270066100c205845100ce0d5c01e8a1104d6000402e835b10a60d6c070847311d6283c06288831026028c100876e80cf027c02f832700661024205806714220004435835b10a60aa406a884880cf102c2af80b5124615f41a982ff130d00f61938159007a0544069405f80ce01d41a28033013e100c2e8894d0a1a133402f8a1100021a9c242868e80bf019c01984030ba2093c02f809f081605642d980a702a204543e086a708b6273203ac05f0066027c201806700ea1a9c42e868080eb027c20583d514220cfc03a8159014d019e201858a80bf00cc20183df0b16027c205845101ba017c0ac80c680bf00cc20180cd06ae116c033809f0812102c1e88001107a017c4cc876f010e0804070881281bb033422d88b4819b019c201840b08c209ac0ac835913661bca033c3d507a20d6c5088159019a27644e686fd08a2019c01e40cd80660f7c201835b1422056404f840b08a2162c063c0a7007900ce04f84090806102c063845b0066284400080cd064e0d6c3ca885305521e4442440cd8002284404f840908061b5c36886cb05961b22019c15911721ea435f83270f7203844918032818f1184135815911721f0205ac40b07a2157c05988550eda116c1e388ad02421e12053c15105d5027e04f840b0d2d027e04f840b08061a742e383df07ae029c2f789e70476112428b84890a2a12f44eb80e30b02))) (q (ReplayFast.packedGroup 5 0xa8c16381fd0766036a013c00b045a251400b85c10026119c005809d00a603f4006892d011201fc11680170ff209cc4a281af08220be417f89d501860ec41828079101a018410840138016009c1168012804f01fc496810e801720240054023801a01041de400b801625240118999020a00aa011c023004e119c42c80a10f29009e2038065005a0fac00582e5065602b4480814d030e053c0c48391071e02140134023801601940bb810700ca00b41f581f30245002e032805b001600b437081f7020a008c013c1431332026c0134023805a07cc1f58143133221640918466801700cc06b81050f6e002c1728023080e017c01682e5080e244c1f5836100ee046c027806f026e0402011c0d7133e0b943db802d02362584011823f006a27a420589331232061c014813706c2089201ac4670f12089a011c02d07d607cc4f9846710b1002e08280b7006600b408d800b105e1c7c08587868017020c4cc80d70f6e07ec0fb818511b6057407780710e3e1dbc42788530e8a1f4c01181a701e2002c23c884900ae09d44234033936a195a00fc0bf00ca001407f40098f2e1e7437687510f1a08040d385bc800316340198159003e0024000806501c6161403f87b306b61ef4513858109be0fe4194400180660024000801f006a16041fc83290a3e11a40ac823b08a20a040f0804308ce02bc0478345057500d60198009003e00d401e850d05ea00ea01ec58507c215f201ac0090066007c2c280350652148428f84c708d211241f083dd07860f7c33c859313ca0e34202827d0626023201dc103065100ce0048581003e1614019858313020f942c34033801225d400040098012160c019858b00aa101c1f4832b00760eb404640338012160c2c2801f08a210441ef846700d60ccc4c285890afa13e419082b88013007c2b6803307f60022019c8970af900262c28033007a007c2288009143e0324033857e807b007c4a880350652137c0718064806b007c1fd856c806700cc00fc57d003e01542c5858f000a160c3ca801107d600042bc8585056a249428a850d09821334461807f1266158c0d183a905ca162401a80f30afe09f41d582c8803f007c2c7803d0b1200142c185850afa00fc2c0867509aa145c49285610b16011c2328338807f163c00a821f0c9a24e201ec01f130a163c002857d0b0a19d426a8517124a0c5c2c5401f8b1e00143ca825506b611fc4174013906a010c23f4005800a004c22d801501f1003e0568010800b0014009840b007a0194007895f133e2664056814a800b004c00a8073000a05641b0801e800b004c1eb8403002a102c204803d11ae01cc0028461017e) (q (ReplayFast.packedGroup 4 0x195c03e401180060564007c0190015003600580d7000628540f0831502b204cc4af899f0f6e236c44882cf00b202e40bd838d023d000e00589cb0016003c00b82e7000600441f5801d003604c416c813911b6267c3db815d004600341c684050119003600680130236071c022817b05d100763a780168037005c005800f05ce0034009800300220fac00d80b7080e037c080808d076204ec01783b9012d006e01280030016003c00b82e7067a0c141d8825306c2006c017843b08de0ed40d2401b801a0ec4024836104a6005c1738003067a0c140458095075e071421d839d0349005e32b835b06c2094c417401382b20022006c3170007003406b800b0026001400d800d133e01b4204817912be0074205828d12b6056409a8961027204c400887b7038e0d84129815f01d6000c2f1400d801a004e23380f8801b00141ad8005003e003400580510cae0d8412986eb00f61e8a006c3b101f1002600482710012002c04e893d00c50026013801308ce002c03f809d125a00a40258053128a005c07e800d00560bfc1d983b102a207bc01b825503f60022015c00b013a01fc49680270096014c07e801308ce00a43be804d02a609541f58129083a03a2014c07f01ee0262013c92d001609cc118822d0026119c03f802709e211fc0c68039015e) (ReplayFast.packedGroup 3 0x8007001a00140188002800f0034002802d062e0022002c005000601a400384670016000a003c0050006001c005c00b01ea0d6c001800b01ea1e5442c40078006078418a8005000602dc0078913001a001c1db842d05f20a8a003c003000a00340078007016e002c07a801106b60a8a008c003001e03b2003c00307d603a4001800707d6002c4cb8438801f00340028407083a02dc0948003001e00161f5800d0006002c03f8009000a005449a889f01520d6c32b802100a6118c380830e801b002c16c800d0016035c001896902b203d403480110f6e119c0e3880700b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14334 : (runProg 6 (evenMask 217) (s14334,get4 s14334 0) p14334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s14334 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7679 u47 47) u111 111),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1347,(R u57 Z3015 57),(R (R Z5296 u112 112) u126 126)⟩,⟨(R u4 Z352 4),Z1787,Z3390,(R (R (R Z5595 u32 32) u96 96) u102 102)⟩,⟨(R Z649 u78 78),(R u106 (R u74 Z2177 74) 106),Z3858,(R (R Z6826 u47 47) u111 111)⟩,⟨(R u4 Z978 4),(R (R Z2662 u113 113) u119 119),(R (R (R Z4829 u32 32) u78 78) u96 96),Z7366⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z7738 u47 47) u111 111),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1469,Z3086,(R Z5388 u126 126)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u4 Z1837 4),Z3575,(R (R Z5624 u32 32) u96 96)⟩,⟨Z708,(R Z2240 u111 111),Z3883,(R Z6880 u64 64)⟩,⟨(R u53 Z1032 53),(R u53 Z2817 53),(R Z4963 u91 91),Z7447⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z7795 u47 47) u64 64) u111 111),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1507,(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩,⟨(R Z545 u91 91),Z1942,Z3684,(R (R Z5651 u32 32) u96 96)⟩,⟨Z752,(R (R (R Z2345 u101 101) u111 111) u125 125),(R (R Z4428 u32 32) u96 96),(R (R Z7006 u47 47) u111 111)⟩,⟨Z1172,(R u57 Z2916 57),(R (R Z5108 u86 86) u112 112),(R (R (R Z7487 u47 47) u64 64) u111 111)⟩⟩,⟨⟨Z302,Z1570,(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R Z5512 u32 32) u96 96)⟩,⟨(R u68 Z592 68),(R (R Z2078 u102 102) u112 112),Z3763,Z6769⟩,⟨(R u65 Z851 65),Z2469,(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),Z7253⟩,⟨(R u121 Z1268 121),(R u57 Z2948 57),(R (R (R Z5209 u32 32) u91 91) u96 96),Z7588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7688,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1365,(R u121 Z3036 121),(R (R Z5327 u32 32) u96 96)⟩,⟨(R u68 Z366 68),Z1813,Z3456,(R (R Z5600 u32 32) u96 96)⟩,⟨Z656,(R u106 (R u74 Z2182 74) 106),Z3866,Z6839⟩,⟨(R u4 Z986 4),Z2674,(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z7394 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7755,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1473,Z3091,(R (R Z5419 u91 91) u102 102)⟩,⟨(R u65 Z430 65),(R u68 Z1853 68),Z3591,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩,⟨Z716,Z2267,(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z6929 u47 47) u111 111)⟩,⟨Z1090,(R u53 Z2821 53),(R (R Z4982 u32 32) u96 96),(R (R Z7458 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7827 u47 47) u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1517,(R (R Z3180 u54 54) u64 64),(R Z5461 u91 91)⟩,⟨(R u4 Z563 4),(R Z1998 u47 47),Z3722,(R (R Z5705 u102 102) u126 126)⟩,⟨(R Z756 u111 111),Z2351,(R (R (R Z4444 u32 32) u96 96) u112 112),(R (R (R Z7035 u47 47) u64 64) u111 111)⟩,⟨Z1182,(R u57 Z2926 57),(R (R (R Z5119 u32 32) u86 86) u96 96),(R Z7511 u64 64)⟩⟩,⟨⟨Z317,Z1594,Z3331,(R (R Z5516 u32 32) u96 96)⟩,⟨Z609,(R u121 (R u106 Z2117 106) 121),Z3787,Z6781⟩,⟨(R (R Z911 u66 66) u86 86),(R (R Z2478 u47 47) u64 64),(R (R Z4797 u78 78) u126 126),(R Z7277 u64 64)⟩,⟨(R Z1282 u91 91),(R u121 (R u106 Z2975 106) 121),(R Z5228 u112 112),(R (R Z7624 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7724 u47 47) u111 111),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1419 u32 32),Z3052,(R (R Z5343 u32 32) u96 96)⟩,⟨(R u68 Z377 68),Z1817,Z3527,(R (R (R Z5606 u32 32) u96 96) u126 126)⟩,⟨Z666,Z2198,Z3875,(R Z6847 u64 64)⟩,⟨(R u68 Z999 68),(R u120 Z2710 120),(R (R (R Z4842 u78 78) u102 102) u112 112),Z7412⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7765 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1485,Z3097,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102)⟩,⟨Z493,(R u68 Z1864 68),Z3596,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩,⟨Z732,(R Z2316 u47 47),Z4080,(R (R Z6968 u47 47) u111 111)⟩,⟨Z1134,(R u120 (R u118 Z2899 118) 120),(R (R Z4986 u32 32) u96 96),Z7474⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z7841 u47 47) u64 64) u111 111),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),Z3211,(R (R Z5481 u91 91) u112 112)⟩,⟨(R u68 Z577 68),(R (R Z2028 u111 111) u119 119),Z3737,(R Z5835 u126 126)⟩,⟨Z762,Z2358,(R (R (R Z4461 u32 32) u96 96) u126 126),(R (R Z7199 u47 47) u111 111)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u121 Z2930 121),(R (R (R Z5124 u32 32) u86 86) u96 96),(R Z7530 u64 64)⟩⟩,⟨⟨Z334,(R (R Z1602 u91 91) u96 96),Z3353,(R Z5564 u126 126)⟩,⟨Z639,(R u121 Z2125 121),Z3803,(R (R Z6803 u47 47) u111 111)⟩,⟨Z935,Z2576,(R (R Z4805 u78 78) u91 91),(R Z7289 u64 64)⟩,⟨(R u74 Z1317 74),(R u57 Z3001 57),(R (R Z5239 u32 32) u96 96),Z7639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7733,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1442 u91 91) u96 96),(R Z3075 u64 64),(R (R Z5347 u32 32) u96 96)⟩,⟨(R u1 Z398 1),(R u4 Z1831 4),Z3547,(R (R (R Z5619 u32 32) u96 96) u114 114)⟩,⟨Z676,(R Z2236 u111 111),Z3879,Z6870⟩,⟨(R u68 Z1010 68),(R u53 Z2731 53),(R (R (R Z4908 u32 32) u86 86) u96 96),(R Z7433 u64 64)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7784 u47 47) u111 111),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R Z1499 u85 85) u125 125),Z3102,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨(R Z540 u91 91),(R u53 Z1885 53),Z3647,(R (R Z5644 u32 32) u96 96)⟩,⟨Z739,(R Z2321 u47 47),(R (R Z4371 u32 32) u96 96),(R Z6991 u64 64)⟩,⟨Z1146,(R u120 Z2903 120),(R (R (R Z5060 u32 32) u86 86) u96 96),(R (R Z7480 u47 47) u111 111)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z7850 u47 47) u64 64) u111 111),(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,Z1564,(R (R Z3235 u47 47) u64 64),(R (R Z5501 u91 91) u126 126)⟩,⟨(R u74 (R u68 Z586 68) 74),(R Z2053 u56 56),Z3756,(R (R Z6728 u47 47) u111 111)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2368,(R Z4528 u112 112),Z7238⟩,⟨Z1235,(R u121 Z2944 121),(R (R Z5163 u86 86) u126 126),(R (R Z7575 u47 47) u111 111)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z1706 u101 101) u113 113),Z3375,(R (R (R Z5589 u32 32) u96 96) u102 102)⟩,⟨Z645,(R u106 (R u74 Z2169 74) 106),Z3830,(R Z6817 u64 64)⟩,⟨(R Z967 u91 91),Z2639,(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z7350 u47 47) u111 111)⟩,⟨(R u74 Z1328 74),(R u57 Z3011 57),(R (R (R Z5245 u32 32) u96 96) u126 126),(R (R Z7649 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7682 u47 47) u111 111),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1349,(R u121 Z3026 121),(R Z5297 u112 112)⟩,⟨(R u4 Z353 4),Z1802,Z3422,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126)⟩,⟨(R Z650 u78 78),(R u106 (R u74 Z2178 74) 106),Z3859,(R Z6828 u64 64)⟩,⟨(R u4 Z980 4),(R (R Z2665 u113 113) u119 119),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R Z7367 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1470,Z3087,Z5394⟩,⟨(R u65 Z424 65),(R u4 Z1838 4),Z3583,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩,⟨Z710,(R Z2241 u111 111),Z3884,(R (R (R Z6882 u47 47) u64 64) u111 111)⟩,⟨(R u53 Z1038 53),(R u53 Z2818 53),(R (R Z4966 u32 32) u96 96),Z7449⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7805 u47 47) u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1508,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z551 4),(R Z1948 u54 54),Z3690,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨(R Z753 u111 111),(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R Z4436 u32 32) u96 96),(R (R Z7028 u47 47) u111 111)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u57 Z2917 57),(R (R (R (R Z5115 u32 32) u86 86) u96 96) u102 102),(R Z7488 u64 64)⟩⟩,⟨⟨Z303,Z1571,(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R Z5513 u32 32) u96 96)⟩,⟨Z599,(R u57 Z2095 57),Z3780,Z6770⟩,⟨(R (R Z859 u85 85) u113 113),Z2472,(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z7254 u47 47) u111 111)⟩,⟨(R u121 Z1270 121),(R u57 Z2950 57),(R Z5213 u91 91),Z7593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7693,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1367,(R u121 Z3037 121),(R Z5333 u112 112)⟩,⟨(R u68 Z367 68),Z1814,Z3469,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩,⟨Z660,(R u106 Z2183 106),Z3868,Z6842⟩,⟨(R u4 Z987 4),(R Z2692 u56 56),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R (R Z7396 u47 47) u64 64) u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7756 u47 47) u111 111),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1474,Z3093,(R Z5422 u91 91)⟩,⟨(R u65 Z431 65),(R u68 Z1854 68),Z3593,(R (R Z5631 u32 32) u96 96)⟩,⟨Z717,(R u106 Z2271 106),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z6943 u47 47) u111 111)⟩,⟨Z1093,(R u53 Z2822 53),(R (R Z4983 u32 32) u96 96),(R (R Z7465 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1518,(R Z3181 u64 64),(R (R Z5462 u91 91) u126 126)⟩,⟨(R u4 Z564 4),Z2010,Z3729,(R Z5750 u126 126)⟩,⟨(R Z757 u111 111),Z2352,(R (R (R Z4445 u32 32) u96 96) u114 114),(R (R Z7185 u47 47) u111 111)⟩,⟨Z1183,(R u57 Z2927 57),(R (R (R (R Z5120 u32 32) u86 86) u96 96) u112 112),Z7518⟩⟩,⟨⟨Z327,Z1595,Z3337,(R (R Z5518 u32 32) u96 96)⟩,⟨Z615,(R u121 (R u106 Z2119 106) 121),Z3789,Z6787⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R Z2480 u64 64),(R (R Z4799 u78 78) u91 91),(R (R Z7280 u47 47) u111 111)⟩,⟨Z1288,(R u121 (R u106 Z2982 106) 121),(R (R (R Z5235 u32 32) u96 96) u102 102),(R (R Z7627 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7727 u47 47) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1420 u32 32),Z3072,(R (R Z5344 u32 32) u96 96)⟩,⟨(R u68 Z378 68),(R u4 Z1825 4),Z3531,(R (R Z5607 u32 32) u96 96)⟩,⟨Z667,(R Z2210 u47 47),Z3876,Z6852⟩,⟨(R u68 Z1004 68),(R Z2716 u114 114),(R (R Z4846 u78 78) u102 102),(R Z7422 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7766 u47 47) u111 111),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R Z1495 u85 85) u125 125),Z3098,(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨Z512,(R u53 Z1874 53),Z3613,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126)⟩,⟨Z733,(R Z2318 u47 47),(R (R Z4204 u32 32) u96 96),(R Z6970 u64 64)⟩,⟨Z1135,(R u120 (R u118 Z2900 118) 120),(R (R Z4988 u32 32) u96 96),Z7475⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7843 u47 47) u111 111),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R Z3232 u47 47) u64 64),(R Z5485 u91 91)⟩,⟨(R u68 Z580 68),(R (R (R Z2029 u101 101) u111 111) u119 119),Z3738,(R (R Z5845 u112 112) u126 126)⟩,⟨(R Z779 u32 32),Z2362,(R (R (R Z4464 u32 32) u96 96) u126 126),(R Z7201 u64 64)⟩,⟨(R u120 Z1215 120),(R u121 Z2934 121),(R (R (R (R Z5125 u32 32) u86 86) u96 96) u126 126),(R (R Z7561 u47 47) u111 111)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z1604 u91 91) u96 96),Z3355,(R (R Z5570 u112 112) u126 126)⟩,⟨Z640,(R u121 Z2126 121),Z3806,(R Z6805 u64 64)⟩,⟨Z938,(R Z2585 u54 54),(R (R Z4808 u78 78) u91 91),(R (R (R Z7291 u47 47) u64 64) u111 111)⟩,⟨(R u74 Z1320 74),(R u57 Z3002 57),(R (R (R Z5240 u32 32) u96 96) u112 112),Z7641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7735,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1443 u91 91) u96 96),Z3083,(R (R Z5349 u32 32) u96 96)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u4 Z1833 4),Z3550,(R (R Z5620 u32 32) u96 96)⟩,⟨Z705,(R Z2237 u111 111),Z3880,(R (R Z6871 u47 47) u111 111)⟩,⟨(R u68 Z1013 68),(R u53 Z2732 53),(R (R Z4939 u32 32) u96 96),Z7439⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7788 u47 47) u111 111),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1500,Z3103,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114)⟩,⟨Z541,Z1935,Z3651,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩,⟨Z742,Z2328,(R (R Z4372 u32 32) u96 96),Z6992⟩,⟨Z1155,(R u120 Z2905 120),(R (R (R Z5075 u32 32) u86 86) u96 96),Z7481⟩⟩,⟨⟨(R (R (R Z277 u66 66) u86 86) u102 102),Z1565,Z3244,(R (R Z5506 u91 91) u126 126)⟩,⟨(R u74 (R u68 Z587 68) 74),(R Z2055 u56 56),Z3758,(R Z6730 u64 64)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),Z4544,Z7243⟩,⟨(R u57 Z1239 57),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z5176 u86 86) u112 112) u126 126),Z7576⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z1761 u66 66) u102 102) u114 114),Z3382,(R (R (R Z5590 u32 32) u96 96) u102 102)⟩,⟨(R Z646 u78 78),(R u106 (R u74 Z2171 74) 106),Z3833,Z6819⟩,⟨(R Z968 u91 91),Z2649,(R Z4818 u78 78),Z7353⟩,⟨(R u74 Z1331 74),(R u57 Z3012 57),(R (R Z5246 u32 32) u96 96),(R Z7651 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7684 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1358,(R u121 Z3027 121),(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z361 68),Z1803,Z3425,(R (R (R Z5597 u32 32) u96 96) u102 102)⟩,⟨Z654,(R u106 (R u74 Z2180 74) 106),Z3860,Z6835⟩,⟨(R u4 Z982 4),Z2666,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R (R Z7389 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7745 u47 47) u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1471,Z3088,(R Z5395 u126 126)⟩,⟨(R u65 Z427 65),(R u68 Z1848 68),Z3585,(R (R Z5627 u32 32) u96 96)⟩,⟨Z711,Z2242,Z3885,(R (R Z6914 u47 47) u111 111)⟩,⟨Z1087,(R u53 Z2819 53),(R (R (R Z4979 u32 32) u96 96) u102 102),(R (R Z7450 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7809 u47 47) u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1509,(R u57 (R u53 Z3123 53) 57),(R (R Z5451 u91 91) u102 102)⟩,⟨(R u4 Z554 4),Z1977,Z3691,(R (R Z5685 u102 102) u126 126)⟩,⟨(R Z754 u111 111),Z2348,(R (R Z4440 u32 32) u96 96),(R (R Z7031 u47 47) u111 111)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u57 Z2920 57),(R (R (R Z5116 u32 32) u86 86) u96 96),Z7508⟩⟩,⟨⟨Z315,Z1572,(R u120 Z3295 120),(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨Z602,(R u121 (R u106 Z2112 106) 121),Z3784,Z6775⟩,⟨Z882,(R (R Z2475 u47 47) u64 64),(R (R Z4784 u78 78) u91 91),(R (R Z7262 u47 47) u111 111)⟩,⟨(R u121 Z1279 121),(R u57 Z2951 57),(R (R Z5215 u91 91) u112 112),(R (R Z7594 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7694 u47 47) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1398,(R u121 Z3039 121),(R (R (R Z5340 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z371 68),Z1815,Z3501,(R (R Z5603 u32 32) u96 96)⟩,⟨Z661,Z2189,Z3873,Z6844⟩,⟨(R u4 Z989 4),(R u120 Z2697 120),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),(R (R Z7408 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7760 u47 47) u111 111),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1476,Z3095,(R Z5423 u91 91)⟩,⟨(R u106 (R u74 Z482 74) 106),(R u68 Z1857 68),Z3594,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114)⟩,⟨Z719,(R u106 Z2284 106),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z6945 u64 64)⟩,⟨(R Z1100 u54 54),(R u120 (R u118 Z2896 118) 120),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z7467 u64 64)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z7834 u47 47) u111 111),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,Z1519,(R (R Z3182 u54 54) u64 64),(R Z5476 u91 91)⟩,⟨(R u4 Z566 4),(R (R (R Z2024 u101 101) u111 111) u119 119),Z3733,(R (R Z5800 u112 112) u126 126)⟩,⟨Z759,Z2356,(R (R Z4452 u32 32) u96 96),Z7191⟩,⟨Z1185,(R u57 Z2928 57),(R (R (R (R Z5121 u32 32) u86 86) u96 96) u114 114),Z7522⟩⟩,⟨⟨Z328,Z1599,Z3341,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨Z637,(R u121 Z2121 121),Z3799,(R (R Z6790 u47 47) u111 111)⟩,⟨(R (R (R Z916 u66 66) u86 86) u114 114),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R (R Z7284 u47 47) u111 111)⟩,⟨Z1310,Z2999,(R (R Z5236 u32 32) u96 96),(R Z7629 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7729 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1435,(R Z3073 u64 64),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨(R u68 Z379 68),(R u4 Z1827 4),Z3540,(R (R Z5617 u32 32) u96 96)⟩,⟨Z668,(R Z2212 u47 47),Z3877,(R (R Z6853 u47 47) u111 111)⟩,⟨(R u68 Z1006 68),(R u53 Z2728 53),(R Z4871 u78 78),Z7428⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1497 u85 85) u125 125),Z3099,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩,⟨Z514,(R u53 Z1879 53),Z3620,(R (R (R Z5637 u32 32) u96 96) u112 112)⟩,⟨Z734,(R Z2319 u47 47),(R (R (R Z4320 u32 32) u91 91) u96 96),Z6972⟩,⟨Z1136,(R u120 (R u118 Z2901 118) 120),(R (R (R Z4989 u32 32) u96 96) u126 126),(R (R Z7476 u47 47) u111 111)⟩⟩,⟨⟨⟨Z248,(R (R (R Z7847 u47 47) u64 64) u111 111),Z248,Z248⟩,(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R Z3233 u64 64),(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨(R u68 Z581 68),Z2030,Z3739,(R (R Z5852 u112 112) u126 126)⟩,⟨(R (R Z805 u78 78) u96 96),Z2363,(R (R Z4468 u32 32) u96 96),Z7217⟩,⟨(R u120 Z1218 120),(R u121 Z2937 121),(R (R (R Z5126 u32 32) u86 86) u96 96),Z7567⟩⟩,⟨⟨(R u4 Z340 4),(R u65 Z1689 65),Z3357,(R Z5571 u112 112)⟩,⟨Z641,(R u121 Z2128 121),Z3809,Z6808⟩,⟨Z956,Z2634,(R (R Z4810 u78 78) u91 91),(R (R Z7304 u47 47) u111 111)⟩,⟨(R u74 Z1322 74),(R u57 Z3003 57),(R (R Z5242 u32 32) u96 96),Z7643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7736,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1445 u91 91) u96 96),Z3084,(R (R (R Z5350 u32 32) u96 96) u126 126)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u4 Z1834 4),Z3566,(R (R Z5622 u32 32) u96 96)⟩,⟨Z706,(R Z2238 u111 111),Z3881,(R (R Z6875 u47 47) u111 111)⟩,⟨(R u68 Z1016 68),(R u53 Z2735 53),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R Z7441 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7791 u47 47) u111 111),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1505,Z3104,(R (R (R Z5438 u32 32) u91 91) u96 96)⟩,⟨(R Z543 u91 91),Z1937,Z3675,(R (R Z5646 u32 32) u96 96)⟩,⟨Z743,(R (R (R Z2342 u101 101) u111 111) u125 125),Z4380,Z6997⟩,⟨Z1161,(R u120 (R Z2910 u119 119) 120),(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),(R (R Z7483 u47 47) u111 111)⟩⟩,⟨⟨(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102),Z1566,(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z5509 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z589 68),(R u120 Z2062 120),Z3759,(R (R Z6761 u47 47) u111 111)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z2465,(R (R Z4668 u112 112) u126 126),(R (R Z7245 u47 47) u111 111)⟩,⟨(R u57 Z1242 57),Z2946,(R (R Z5195 u32 32) u96 96),Z7578⟩⟩,⟨⟨(R u4 Z347 4),Z1765,Z3385,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112)⟩,⟨(R Z647 u78 78),(R u106 Z2173 106),Z3837,Z6823⟩,⟨(R Z969 u91 91),(R (R Z2660 u113 113) u119 119),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),Z7358⟩,⟨Z1336,(R u57 Z3013 57),Z5263,(R (R Z7657 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7686 u47 47) u64 64) u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1363,(R u121 Z3028 121),(R (R Z5320 u91 91) u112 112)⟩,⟨(R u68 Z365 68),Z1808,Z3427,(R (R Z5599 u32 32) u96 96)⟩,⟨Z655,(R u106 (R u74 Z2181 74) 106),Z3861,(R Z6838 u64 64)⟩,⟨(R u4 Z984 4),Z2668,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R (R Z7392 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7751 u47 47) u111 111),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1472,Z3089,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R u65 Z428 65),(R u68 Z1851 68),Z3589,(R (R Z5629 u32 32) u96 96)⟩,⟨Z713,Z2248,Z3886,(R Z6916 u64 64)⟩,⟨Z1088,(R u53 Z2820 53),(R (R Z4980 u32 32) u96 96),(R Z7452 u64 64)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7812 u47 47) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1510,(R (R Z3179 u54 54) u64 64),(R (R Z5457 u91 91) u112 112)⟩,⟨(R u4 Z555 4),Z1984,Z3719,(R (R (R Z5691 u102 102) u112 112) u126 126)⟩,⟨(R Z755 u111 111),Z2350,(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7033 u64 64)⟩,⟨(R (R Z1179 u85 85) u119 119),(R u57 Z2921 57),(R (R (R Z5118 u32 32) u86 86) u96 96),(R (R Z7509 u47 47) u111 111)⟩⟩,⟨⟨Z316,Z1593,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z5515 u32 32) u96 96) u114 114)⟩,⟨Z603,(R u121 (R u106 Z2115 106) 121),Z3786,(R (R Z6776 u47 47) u111 111)⟩,⟨Z892,(R (R Z2477 u47 47) u64 64),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z7275 u47 47) u111 111)⟩,⟨(R u121 Z1280 121),(R u57 Z2953 57),(R (R Z5222 u32 32) u96 96),(R (R Z7602 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7702 u47 47) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1404,(R Z3050 u91 91),(R (R Z5341 u32 32) u96 96)⟩,⟨(R u68 Z373 68),Z1816,Z3503,(R (R Z5605 u32 32) u96 96)⟩,⟨Z662,Z2191,Z3874,(R (R Z6845 u47 47) u111 111)⟩,⟨(R u4 Z990 4),(R u120 Z2709 120),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z7410 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7763 u47 47) u111 111),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1479,Z3096,(R (R Z5424 u91 91) u112 112)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R u68 Z1862 68),Z3595,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩,⟨Z722,(R Z2293 u112 112),(R (R Z4072 u32 32) u96 96),Z6961⟩,⟨Z1129,(R u120 (R u118 Z2897 118) 120),(R (R (R Z4985 u32 32) u96 96) u114 114),(R (R Z7471 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7837 u47 47) u111 111),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1520,(R Z3183 u54 54),(R (R Z5479 u91 91) u126 126)⟩,⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z2027 u101 101) u111 111) u119 119),Z3735,(R (R Z5821 u112 112) u126 126)⟩,⟨Z760,Z2357,(R (R Z4460 u32 32) u96 96),Z7197⟩,⟨(R (R Z1207 u32 32) u56 56),(R u57 Z2929 57),(R (R (R Z5122 u32 32) u86 86) u96 96),(R (R Z7528 u47 47) u111 111)⟩⟩,⟨⟨Z329,(R (R Z1601 u91 91) u96 96),Z3351,(R (R Z5520 u32 32) u96 96)⟩,⟨Z638,(R u121 Z2123 121),Z3801,(R Z6792 u64 64)⟩,⟨Z917,(R u57 (R u53 Z2518 53) 57),(R (R Z4802 u78 78) u91 91),(R (R Z7287 u47 47) u111 111)⟩,⟨(R Z1311 u10 10),(R u57 Z3000 57),(R (R Z5238 u32 32) u96 96),(R (R (R Z7631 u47 47) u64 64) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7731 u47 47) u64 64) u111 111),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1441 u91 91) u96 96),(R Z3074 u64 64),(R (R (R Z5346 u32 32) u96 96) u114 114)⟩,⟨Z384,(R u4 Z1828 4),Z3545,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩,⟨Z672,Z2225,Z3878,(R (R Z6860 u47 47) u111 111)⟩,⟨(R u68 Z1008 68),(R u53 Z2729 53),(R (R Z4901 u78 78) u126 126),(R (R Z7431 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7779 u47 47) u111 111),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1498 u85 85) u125 125),Z3101,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨Z515,(R u53 Z1881 53),Z3642,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩,⟨Z737,Z2320,(R (R Z4369 u32 32) u96 96),(R (R Z6979 u47 47) u111 111)⟩,⟨Z1137,(R u120 Z2902 120),(R (R Z4990 u32 32) u96 96),Z7477⟩⟩,⟨⟨⟨Z251,(R (R Z7849 u47 47) u111 111),Z251,Z251⟩,Z1553,(R (R Z3234 u47 47) u64 64),(R (R Z5493 u91 91) u112 112)⟩,⟨(R u74 (R u68 Z583 68) 74),Z2032,Z3741,(R Z5866 u126 126)⟩,⟨(R (R Z806 u78 78) u112 112),Z2364,(R Z4472 u102 102),(R Z7226 u64 64)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u121 Z2938 121),(R (R Z5130 u86 86) u102 102),Z7568⟩⟩,⟨⟨(R u4 Z341 4),(R u65 Z1700 65),Z3373,(R (R (R Z5587 u32 32) u96 96) u102 102)⟩,⟨Z644,(R u106 (R u74 Z2166 74) 106),Z3823,Z6814⟩,⟨(R Z964 u91 91),Z2635,(R (R (R Z4811 u78 78) u91 91) u126 126),Z7349⟩,⟨(R u74 Z1326 74),(R u57 Z3010 57),(R (R Z5244 u32 32) u96 96),Z7648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7737,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1447,Z3085,(R (R Z5351 u32 32) u96 96)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u4 Z1836 4),Z3574,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩,⟨Z707,Z2239,Z3882,(R (R Z6878 u47 47) u111 111)⟩,⟨(R u53 Z1027 53),(R (R u53 Z2736 53) u54 54),(R Z4957 u91 91),(R Z7443 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7793 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1506,(R u57 (R u53 Z3110 53) 57),(R (R (R Z5440 u32 32) u91 91) u96 96)⟩,⟨(R Z544 u91 91),Z1939,Z3682,(R (R (R Z5650 u32 32) u96 96) u126 126)⟩,⟨Z745,(R (R Z2344 u111 111) u125 125),(R (R (R Z4424 u32 32) u96 96) u102 102),(R (R Z6998 u47 47) u111 111)⟩,⟨Z1163,(R u57 Z2914 57),(R (R (R Z5102 u32 32) u86 86) u96 96),(R Z7485 u64 64)⟩⟩,⟨⟨(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102),Z1568,(R (R Z3259 u119 119) u125 125),(R (R Z5510 u32 32) u96 96)⟩,⟨(R u68 Z590 68),(R u120 Z2066 120),Z3762,(R Z6763 u64 64)⟩,⟨(R u65 Z840 65),Z2467,(R (R (R Z4738 u32 32) u78 78) u96 96),Z7248⟩,⟨(R u57 Z1248 57),(R u57 Z2947 57),(R Z5201 u112 112),Z7586⟩⟩,⟨⟨(R u4 Z351 4),Z1782,Z3386,(R (R (R Z5593 u32 32) u96 96) u102 102)⟩,⟨(R Z648 u78 78),(R u106 (R u74 Z2175 74) 106),Z3854,Z6825⟩,⟨(R u4 Z976 4),(R (R Z2661 u113 113) u119 119),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z7359 u47 47) u111 111)⟩,⟨Z1346,(R u57 Z3014 57),(R Z5285 u112 112),(R (R Z7675 u47 47) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14334 ok14334)
