import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s15118 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1117005965339246644) (lf 155659) (lf 155659)) (node (lf 8781505959783715618958) (lf 91268994875406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1958115) (lf 1026907583170199557)) (node (node (lf 774698310208405636) (lf 17046683724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723570860061) (lf 846761398649716762) (lf 68723570860061) (lf 68723570860061)) (lf 2007251) (lf 113258623778892)) (node (node (lf 102815008776331) (lf 139646433460314) (lf 102815008776331) (lf 102815008776331)) (lf 52232104501263) (lf 14093884496544902529118) (lf 622620)) (node (node (lf 1035920284480454790) (lf 15235317828) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 827491) (lf 3514795) (lf 927828390697353246))) (node (node (node (lf 1089541) (lf 16643981366) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 693635712783958036) (lf 3691421747) (lf 3691421747)) (lf 7315497005) (lf 94566926483500)) (node (node (lf 3288473613) (lf 16643981402) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672799) (lf 103360401735712) (lf 69823216672799) (lf 69823216672799)) (lf 8389566517) (lf 1080981567239487574)) (node (node (lf 10478020867438799962132) (lf 1022408384810631188) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1728595) (lf 3162383) (lf 963883575726948380)) (node (node (lf 11879653541) (lf 6789068428839538032652) (lf 11879653541) (lf 11879653541)) (lf 1892455) (lf 3441009) (lf 1144001175227154462))) (node (node (node (lf 1630343) (lf 1144046255204073526) (lf 1630343) (lf 1630343)) (node (lf 93696104730989123407855638) (lf 104463537258516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16175194319) (lf 136347495333895)) (node (node (lf 29139004465171) (lf 139654620758136) (lf 29139004465171) (lf 29139004465171)) (node (lf 1026930679425286276) (lf 6789194543922755797030) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114800375) (lf 1080990363332509798)) (node (node (lf 52228882915343) (lf 1022408385213284378) (lf 52228882915343) (lf 52228882915343)) (lf 52232641372183) (lf 3408175) (lf 783713201681711134)) (node (node (lf 1417261) (lf 76972122439692) (lf 1417261) (lf 1417261)) (lf 108807751456828358694338600) (lf 3416479) (lf 7600896323561772761134))) (node (node (node (lf 1646745) (lf 9150512904345811009594) (lf 1646745) (lf 1646745)) (node (lf 94905178115550791936065562) (lf 6789149499130388987926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16175145137) (lf 1089612)) (node (node (lf 5972893719) (lf 1080977167783510094) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 846777891324133432) (lf 15638012103) (lf 15638012103)) (lf 136905708339384) (lf 86869740339228)) (node (node (lf 11208532131) (lf 1022420480646676518) (lf 11208532131) (lf 11208532131)) (lf 12765696389844703002698) (lf 3359055) (lf 837756400431480862)) (node (node (lf 8707709976289488437388) (lf 675618011578810382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9150666052578913616040) (lf 9060122652) (lf 1144009971320176686)))) (node (node (node (node (lf 1204357) (lf 1080989262411497524) (lf 1204357) (lf 1204357)) (node (lf 11215841098488869093392) (lf 846754801177296910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2056363) (lf 1144001175697211422)) (node (node (lf 81604190059559036492267526) (lf 131955220676686) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 68723570745373) (lf 882790195668746266) (lf 68723570745373) (lf 68723570745373)) (lf 2023635) (lf 125353251864652)) (node (node (lf 102265185853578) (lf 1080990362728530022) (lf 102265185853578) (lf 102265185853578)) (lf 13893198023) (lf 140204511772910) (lf 15435874332)) (node (node (lf 2751782949) (lf 15234482264) (lf 2751782949) (lf 2751782949)) (lf 1859779) (lf 3408231) (lf 927828392979054622))) (node (node (node (lf 565253) (lf 963883575726948406) (lf 565253) (lf 565253)) (node (lf 12550824099) (lf 81369766297620) (lf 12550824099) (lf 12550824099)) (lf 7584211047) (lf 963865986829303854)) (node (node (lf 1187983) (lf 131956697071716) (lf 1187983) (lf 1187983)) (node (lf 140200551866527) (lf 107758045659168) (lf 140200551866527) (lf 140200551866527)) (lf 2007269) (lf 1144031962022789206)) (node (node (lf 34636831121435) (lf 15234924564) (lf 34636831121435) (lf 34636831121435)) (lf 1728659) (lf 3227927) (lf 117653784674332)) (node (node (lf 15637815465) (lf 6936651388628737638412) (lf 15637815465) (lf 15637815465)) (lf 108203214782563297027211302) (lf 3391859) (lf 1116979577328959518))) (node (node (node (lf 79791760605869320014184452) (lf 113262180548666) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772813337) (lf 693636808134836246) (lf 31339772813337) (lf 31339772813337)) (lf 16040911023) (lf 113258623778870)) (node (node (lf 84022336846697872777953286) (lf 1144027563506122828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 127007486173379) (lf 7231952430489609371686) (lf 127007486173379) (lf 127007486173379)) (lf 17114783959) (lf 1144040758250029158)) (node (node (lf 87421577519247) (lf 1022421579353014298) (lf 87421577519247) (lf 87421577519247)) (lf 135804116066455) (lf 3309873) (lf 9150368773764572102686)) (node (node (lf 103915728511141) (lf 7231862344203410636812) (lf 103915728511141) (lf 103915728511141)) (lf 132506789404841) (lf 3539325) (lf 11677679662))) (node (node (node (lf 1812062219) (lf 9150548933142830039098) (lf 1812062219) (lf 1812062219)) (node (lf 103916399648923) (lf 846759199223808022) (lf 103916399648923) (lf 103916399648923)) (lf 958547) (lf 1089626)) (node (node (lf 3825475609) (lf 1080981565830021206) (lf 3825475609) (lf 3825475609)) (node (lf 5302231115) (lf 891816086218522684) (lf 5302231115) (lf 5302231115)) (lf 1040507) (lf 11677319196)) (node (node (lf 55528894341157) (lf 1022420481317765168) (lf 55528894341157) (lf 55528894341157)) (lf 104576584825607806998102042) (lf 3424599) (lf 10603937822)) (node (node (lf 34637904994319) (lf 675618015739559950) (lf 34637904994319) (lf 34637904994319)) (lf 892971) (lf 9060319260) (lf 12482723892)))) (node (node (node (node (lf 1204359) (lf 1117024657037197364) (lf 1204359) (lf 1204359)) (node (lf 97318524526737) (lf 108861181181966) (lf 97318524526737) (lf 97318524526737)) (lf 7584194661) (lf 94566925910060)) (node (node (lf 6420178585566483398790) (lf 14362034262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548460) (lf 11006148640) (lf 1548460) (lf 1548460)) (lf 1859763) (lf 963883579015348302)) (node (node (lf 33537319477275) (lf 124807187226684) (lf 33537319477275) (lf 33537319477275)) (lf 1071970524325265550) (lf 1148555360443678910) (lf 17046683676)) (node (node (lf 3825541157) (lf 15571116136) (lf 3825541157) (lf 3825541157)) (lf 107598678076773038304280644) (lf 3260777) (lf 8855401012569777553438))) (node (node (node (lf 1613957) (lf 117653784674358) (lf 1613957) (lf 1613957)) (node (lf 31339638464533) (lf 7010510426915794632724) (lf 31339638464533) (lf 31339638464533)) (lf 8523735143) (lf 1116988374025961518)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044446) (lf 6789149506826970382372) (lf 139650796044446) (lf 139650796044446)) (lf 8121147479) (lf 136348368306266)) (node (node (lf 52229017165847) (lf 1022408384944848918) (lf 52229017165847) (lf 52229017165847)) (lf 16443285653) (lf 3178785) (lf 131948912263196)) (node (node (lf 3154485291) (lf 693631310576697356) (lf 3154485291) (lf 3154485291)) (lf 9076870068535266394278) (lf 3252619) (lf 11543167020))) (node (node (node (lf 1384583) (lf 126456320278586) (lf 1384583) (lf 1384583)) (node (lf 16644513944) (lf 84672461881366) (lf 16644513944) (lf 16644513944)) (lf 1974385) (lf 126452763508790)) (node (node (lf 711652314142883974) (lf 139646433181772) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8486466154191170060422) (lf 846767995719483430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13872496543863466164312) (lf 10603446300)) (node (node (lf 87421510402190) (lf 124807186710560) (lf 87421510402190) (lf 87421510402190)) (lf 1108003719927611542) (lf 3391803) (lf 86866519310366)) (node (node (lf 130304007577741) (lf 101164465455116) (lf 130304007577741) (lf 130304007577741)) (lf 132506789388457) (lf 3441023) (lf 7896134300734210031662))) (node (node (node (lf 13624254603) (lf 9371972912422530613306) (lf 13624254603) (lf 13624254603)) (node (lf 9224218816401005428890) (lf 10067099670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 974899) (lf 16644087928)) (node (node (lf 12416393367) (lf 9372026971011221946454) (lf 12416393367) (lf 12416393367)) (node (lf 13893197963) (lf 12617236540) (lf 13893197963) (lf 13893197963)) (lf 2056379) (lf 95665833492508)) (node (node (lf 1026913085091496068) (lf 1022421581366280248) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 69825364451407) (lf 3277145) (lf 10604216350)) (node (node (lf 105015240155307) (lf 693632414249074702) (lf 105015240155307) (lf 105015240155307)) (lf 811083) (lf 8926216220) (lf 14362001460)))) (node (node (node (node (lf 1335443) (lf 13825065014) (lf 1335443) (lf 1335443)) (node (lf 1080961229026328744) (lf 82473304375316) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8389501029) (lf 963864887183458348)) (node (node (lf 1140973581) (lf 14362312790) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705591) (lf 11811553312) (lf 69823216705591) (lf 69823216705591)) (lf 8389599349) (lf 113258758373454)) (node (node (lf 18143888187405) (lf 16845488142) (lf 18143888187405) (lf 18143888187405)) (lf 16174932113) (lf 3383707) (lf 131948912148508)) (node (node (lf 11342766245) (lf 78074720927756) (lf 11342766245) (lf 11342766245)) (lf 9003074085041039229092) (lf 3539307) (lf 1035914782559649822))) (node (node (node (lf 581639) (lf 126450683035702) (lf 581639) (lf 581639)) (node (lf 31339772796967) (lf 828743701202665492) (lf 31339772796967) (lf 31339772796967)) (lf 8523735087) (lf 1089588)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (node (lf 8338874188302428700867) (lf 101166076067876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523800631) (lf 1080989263820882020)) (node (node (lf 17044242358287) (lf 124804636852246) (lf 17044242358287) (lf 17044242358287)) (lf 48934106587159) (lf 3227943) (lf 1144050653250650140)) (node (node (lf 11611234467) (lf 84671790792716) (lf 11611234467) (lf 11611234467)) (lf 66527500755045) (lf 3449251) (lf 1144008871808548908))) (node (node (node (lf 1646725) (lf 139650460008506) (lf 1646725) (lf 1646725)) (node (lf 1531963) (lf 82469680578582) (lf 1531963) (lf 1531963)) (lf 16175194345) (lf 139647037456438)) (node (node (lf 963857191810515078) (lf 8855401038958056620110) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7047028805) (lf 846773492874969136) (lf 7047028805) (lf 7047028805)) (lf 136905708437736) (lf 86867458637852)) (node (node (lf 18144022470673) (lf 1022420480512458788) (lf 18144022470673) (lf 18144022470673)) (lf 12691900403601495359512) (lf 3522875) (lf 86869740535838)) (node (node (lf 8707709976289488486564) (lf 9395961868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9150666052579048063144) (lf 8925904903) (lf 9371873826633658515502))) (node (node (node (lf 11476885643) (lf 737356) (lf 11476885643) (lf 11476885643)) (node (lf 33539064504349) (lf 84668703834138) (lf 33539064504349) (lf 33539064504349)) (lf 111830139851395718072385586) (lf 17046683653)) (node (node (lf 50029859676187) (lf 1080990361923141722) (lf 50029859676187) (lf 50029859676187)) (node (lf 1495254455082893324) (lf 15570108510) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1711436586065690684) (lf 6040240156)) (node (node (lf 88859811084653856798556166) (lf 124807186939964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232641437727) (lf 3473755) (lf 1080950779504328734)) (node (node (lf 7010555477762724118670) (lf 78071231414286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1958125) (lf 10604290078) (lf 16643981364))))) (node (node (node (node (node (lf 286731) (lf 136347495645236) (lf 286731) (lf 286731)) (node (lf 8781505959233624260750) (lf 792711605648752654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056431) (lf 1116979577932939294)) (node (node (lf 79174300680324) (lf 117661569302606) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661785629) (lf 103364428267546) (lf 33538661785629) (lf 33538661785629)) (lf 2007219) (lf 117656670355532)) (node (node (lf 837756402512576650) (lf 9371981942711529554020) (lf 837756402512576650) (lf 837756402512576650)) (lf 12322920488879339946054) (lf 14093884496544902529086) (lf 13825064988)) (node (node (lf 1035923583082487942) (lf 124807858028614) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 843875) (lf 3424613) (lf 8486430102297896402974))) (node (node (node (lf 106501) (lf 1015862) (lf 106501) (lf 106501)) (node (lf 3959857203) (lf 84672327663636) (lf 3959857203) (lf 3959857203)) (lf 16175177957) (lf 95666437521454)) (node (node (lf 3288604689) (lf 1015898) (lf 3288604689) (lf 3288604689)) (node (lf 69823216607263) (lf 12616957984) (lf 69823216607263) (lf 69823216607263)) (lf 7852564533) (lf 1117010364258517078)) (node (node (lf 1302559) (lf 1022418280415428628) (lf 1302559) (lf 1302559)) (lf 6107619411) (lf 3244303) (lf 113255738097692)) (node (node (lf 12416524453) (lf 6936642381429482881036) (lf 12416524453) (lf 12416524453)) (lf 57731273252903) (lf 3457393) (lf 9150620975343705309214))) (node (node (node (lf 204807) (lf 136347764326454) (lf 204807) (lf 204807)) (node (lf 93696104703966975552176150) (lf 9932832788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16175194287) (lf 8926494772)) (node (node (lf 29139004497941) (lf 17046683772) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630279) (lf 8560081975002093977638) (lf 1630279) (lf 1630279)) (lf 16712130791) (lf 1117019160351539302)) (node (node (lf 52231030431771) (lf 1022413882771505178) (lf 52231030431771) (lf 52231030431771)) (lf 103367511432038939215151174) (lf 3457327) (lf 7895990176750040891422)) (node (node (lf 90673421238057828838834188) (lf 9395503116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132506789404901) (lf 3441021) (lf 9371783754641110941742))) (node (node (node (lf 1646761) (lf 9371873833230728282170) (lf 1646761) (lf 1646761)) (node (lf 94905178124557991190806554) (lf 747680007421476886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1085498367919587504) (lf 13825515598)) (node (node (lf 2214797333) (lf 113258019897422) (lf 2214797333) (lf 2214797333)) (node (lf 1646789) (lf 103366441533496) (lf 1646789) (lf 1646789)) (lf 136905574121656) (lf 1144001175226662940)) (node (node (lf 12013854883) (lf 1022425978204897318) (lf 12013854883) (lf 12013854883)) (lf 12765696389844703002650) (lf 3440975) (lf 10603823134)) (node (node (lf 26941189349415) (lf 6124994650483552600078) (lf 26941189349415) (lf 26941189349415)) (lf 909421) (lf 229381) (lf 1144009971320455214)))) (node (node (node (node (lf 1335429) (lf 1117018059967332404) (lf 1335429) (lf 1335429)) (node (lf 11216124826914795094032) (lf 846754801579950094) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1663147) (lf 1144001175831429150)) (node (node (lf 81605370651179753903570950) (lf 136353267253326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685099180) (lf 891797394923503642) (lf 12685099180) (lf 12685099180)) (lf 2023603) (lf 126452763508812)) (node (node (lf 102264984453258) (lf 9372026979807314968678) (lf 102264984453258) (lf 102264984453258)) (lf 13893197967) (lf 1148555360443678910) (lf 16107044892)) (node (node (lf 3288670247) (lf 2056280) (lf 3288670247) (lf 3288670247)) (lf 1859747) (lf 3424615) (lf 9371873817837565493278))) (node (node (node (lf 1155205) (lf 113255738097718) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 81370168950804) (lf 12550824083) (lf 12550824083)) (lf 8523751535) (lf 95666437832750)) (node (node (lf 11879456909) (lf 136354743648356) (lf 11879456909) (lf 11879456909)) (node (lf 140200551768223) (lf 1044942872669356064) (lf 140200551768223) (lf 140200551768223)) (lf 2023543) (lf 1144031962157006934)) (node (node (lf 52229017165851) (lf 16845537300) (lf 52229017165851) (lf 52229017165851)) (lf 14430134467) (lf 3277079) (lf 1117010363385823260)) (node (node (lf 15637881001) (lf 7010438364923710062604) (lf 15637881001) (lf 15637881001)) (lf 128108608413863) (lf 3424627) (lf 9372062969021915398174))) (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (node (lf 66524279136309) (lf 6936669408524805292054) (lf 66524279136309) (lf 66524279136309)) (lf 17114718415) (lf 117656670355510)) (node (node (lf 84023517438318590189256710) (lf 117653784674380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127008023109831) (lf 8560118003799113007142) (lf 127008023109831) (lf 127008023109831)) (lf 16577781975) (lf 131950321827952)) (node (node (lf 105014032031895) (lf 1044959918455324698) (lf 105014032031895) (lf 105014032031895)) (lf 135254360342726) (lf 3424565) (lf 783713204902936606)) (node (node (lf 97318390243469) (lf 90169349013516) (lf 97318390243469) (lf 97318390243469)) (lf 136904835915977) (lf 3359103) (lf 136351119769646))) (node (node (node (lf 9597722763) (lf 9371909862027747311674) (lf 9597722763) (lf 9597722763)) (node (lf 105015911211163) (lf 846759199626461206) (lf 105015911211163) (lf 105015911211163)) (lf 958515) (lf 15301910628)) (node (node (lf 5972959257) (lf 117656066408534) (lf 5972959257) (lf 5972959257)) (node (lf 6107537483) (lf 891816086621175868) (lf 6107537483) (lf 6107537483)) (lf 1007707) (lf 963865983540641820)) (node (node (lf 88255274378863047984037892) (lf 16845766704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 52232909938767) (lf 3490135) (lf 126454441230366)) (node (node (lf 25841409253391) (lf 82472901722126) (lf 25841409253391) (lf 25841409253391)) (lf 909411) (lf 113258757996572) (lf 963872580610506804)))) (node (node (node (node (lf 1204363) (lf 1144046255204073524) (lf 1204363) (lf 1204363)) (node (lf 132503030849709) (lf 9530179598) (lf 132503030849709) (lf 132503030849709)) (lf 8389533805) (lf 11543814188)) (node (node (lf 7600770206283894702214) (lf 126458199326806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564735) (lf 91265370996768) (lf 1564735) (lf 1564735)) (lf 1728691) (lf 1026933973664432206)) (node (node (lf 15944730714125) (lf 1022401787338113038) (lf 15944730714125) (lf 15944730714125)) (lf 1695945) (lf 3416479) (lf 113254932774940)) (node (node (lf 3825606697) (lf 639588115048153100) (lf 3825606697) (lf 3825606697)) (lf 107598678076773038304280612) (lf 3359083) (lf 9150548917749667250206))) (node (node (node (lf 122887) (lf 1035945568885194806) (lf 122887) (lf 122887)) (node (lf 33538661720085) (lf 91269397528596) (lf 33538661720085) (lf 33538661720085)) (lf 7449927759) (lf 1144009971924451374)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 7010510435711887654948) (lf 4765294659) (lf 4765294659)) (lf 8121147447) (lf 8926494810)) (node (node (lf 34636831121423) (lf 1022420479572934678) (lf 34636831121423) (lf 34636831121423)) (lf 134154513055892) (lf 3244321) (lf 136347495645212)) (node (node (lf 3959791659) (lf 6789095450437302304780) (lf 3959791659) (lf 3959791659)) (lf 9076870067985174806694) (lf 3375481) (lf 102266124582956))) (node (node (node (lf 1187973) (lf 131953878499386) (lf 1187973) (lf 1187973)) (node (lf 136351858360472) (lf 846759197344530454) (lf 136351858360472) (lf 136351858360472)) (lf 1657386792662171752) (lf 131950321729590)) (node (node (lf 7895918115861830975622) (lf 126452159529036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486466157489772093574) (lf 103365233573926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13872496543863466164280) (lf 86866519113756)) (node (node (lf 104464276209814) (lf 2056224) (lf 104464276209814) (lf 104464276209814)) (lf 135254360244374) (lf 3440955) (lf 927828389891850270)) (node (node (lf 103915460010125) (lf 846753702068322316) (lf 103915460010125) (lf 103915460010125)) (lf 136905372803273) (lf 3473791) (lf 8486430111093989425198))) (node (node (node (lf 10403045515) (lf 9372062984415078187066) (lf 10403045515) (lf 10403045515)) (node (lf 9224227823600260169882) (lf 828746997589868570) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 811091) (lf 1015813)) (node (node (lf 12416393365) (lf 1117010363654537302) (lf 12416393365) (lf 12416393365)) (node (lf 113263322349706) (lf 127555966140476) (lf 113263322349706) (lf 113263322349706)) (lf 1711436586065756268) (lf 426012)) (node (node (lf 1368103) (lf 15235219512) (lf 1368103) (lf 1368103)) (lf 52232909873183) (lf 3359067) (lf 139648580960286)) (node (node (lf 97318524510351) (lf 84671925010446) (lf 97318524510351) (lf 97318524510351)) (lf 811051) (lf 126452897726492) (lf 737332)))) (node (node (node (node (lf 1597587) (lf 14362001462) (lf 1597587) (lf 1597587)) (node (lf 1080961229026328720) (lf 693635708623208468) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315693613) (lf 94566926204972)) (node (node (lf 2214731791) (lf 139652339056726) (lf 2214731791) (lf 2214731791)) (node (lf 69823216705583) (lf 846777889042399264) (lf 69823216705583) (lf 69823216705583)) (lf 8121131109) (lf 117656670388310)) (node (node (lf 33537319477269) (lf 1022401787740766228) (lf 33537319477269) (lf 33537319477269)) (lf 1974473) (lf 3227913) (lf 136347495530524)) (node (node (lf 11879653543) (lf 5682263784414951669772) (lf 11879653543) (lf 11879653543)) (lf 8707908163813707907236) (lf 3285391) (lf 1080950779504443422))) (node (node (node (lf 1171591) (lf 136347495645238) (lf 1171591) (lf 1171591)) (node (lf 34638441930791) (lf 101165002326036) (lf 34638441930791) (lf 34638441930791)) (lf 7449731119) (lf 117656670355508)) (node (node (lf 14161207443) (lf 16107143280) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 103365099356196) (lf 1613893) (lf 1613893)) (lf 7986798679) (lf 1117018060839911524)) (node (node (lf 34636696870935) (lf 16845553686) (lf 34636696870935) (lf 34636696870935)) (lf 52232775721031) (lf 3260711) (lf 94568603549726)) (node (node (lf 12550774955) (lf 792710503452639244) (lf 12550774955) (lf 12550774955)) (lf 57731273498697) (lf 3187075) (lf 11677368366))) (node (node (node (lf 1253521) (lf 1144016568389828666) (lf 1253521) (lf 1253521)) (node (lf 94905178124558541550665770) (lf 10066591766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16175194289) (lf 12483338298)) (node (node (lf 1253401) (lf 9150548944137946316878) (lf 1253401) (lf 1253401)) (node (lf 7047159881) (lf 846773493277622320) (lf 7047159881) (lf 7047159881)) (lf 1121531563521933496) (lf 1035914782559158300)) (node (node (lf 10625473221738958618640) (lf 1022421580024102948) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12691900403601495359512) (lf 3547567) (lf 102265185058846)) (node (node (lf 8707655931444491223180) (lf 9396011020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8855486620552901755048) (lf 94566925828124) (lf 963865983809404974))) (node (node (node (lf 13624369291) (lf 16107044940) (lf 13624369291) (lf 13624369291)) (node (lf 68723570860085) (lf 10335027226) (lf 68723570860085) (lf 68723570860085)) (lf 2023669) (lf 17046741118)) (node (node (lf 50031738724379) (lf 1144040757645852762) (lf 50031738724379) (lf 50031738724379)) (lf 12249124496039062568972) (lf 14020088513050675347516) (lf 126450682740764)) (node (node (lf 127005338427555) (lf 1044959920737026108) (lf 127005338427555) (lf 127005338427555)) (lf 69825364418591) (lf 3490139) (lf 1116979577060163614)) (node (node (lf 8781505959783715651750) (lf 78071634067470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1941731) (lf 10604306462) (lf 1015860))))) (node (node (node (node (node (lf 286739) (lf 139646433181748) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 6936804512115580141582) (lf 1450033) (lf 1450033)) (lf 1958059) (lf 86869740339205)) (node (node (lf 94567664820356) (lf 13825163342) (lf 94567664820356) (lf 94567664820356)) (node (lf 68723570810925) (lf 855768597904474138) (lf 68723570810925) (lf 68723570810925)) (lf 2056439) (lf 117656804573260)) (node (node (lf 86871821664394) (lf 9372026978707803340900) (lf 86871821664394) (lf 86871821664394)) (lf 12322920488879339945998) (lf 14093884496544902398014) (lf 14362001436)) (node (node (lf 1035923583015338118) (lf 124807858077766) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1876195) (lf 3457381) (lf 8855364983772758523934))) (node (node (node (lf 172037) (lf 17046683702) (lf 172037) (lf 172037)) (node (lf 3557187603) (lf 828743699054985236) (lf 3557187603) (lf 3557187603)) (lf 16175177901) (lf 11678031918)) (node (node (lf 9731956877) (lf 17046683738) (lf 9731956877) (lf 9731956877)) (node (lf 105015911243935) (lf 104459913379872) (lf 105015911243935) (lf 105015911243935)) (lf 16712114405) (lf 117656670666838)) (node (node (lf 18144022454295) (lf 1022420479438716948) (lf 18144022454295) (lf 18144022454295)) (lf 1761491) (lf 3293455) (lf 1117005965339246620)) (node (node (lf 15637749925) (lf 666609716973174796) (lf 15637749925) (lf 15637749925)) (lf 108203214782563847118798918) (lf 3482023) (lf 1035914784036143134))) (node (node (node (lf 335879) (lf 139646433460278) (lf 335879) (lf 335879)) (node (lf 1515577) (lf 9932881940) (lf 1515577) (lf 1515577)) (lf 17114718439) (lf 1089590)) (node (node (lf 83572884127876) (lf 963883575726948428) (lf 83572884127876) (lf 83572884127876)) (node (lf 56630687948871) (lf 6936804525309719674918) (lf 56630687948871) (lf 56630687948871)) (lf 16712130775) (lf 126452763689062)) (node (node (lf 52228882882575) (lf 1022418280818081818) (lf 52228882882575) (lf 52228882882575)) (lf 103367511432038389123694614) (lf 3178801) (lf 783713202621235230)) (node (node (lf 103915728511147) (lf 6789140486433576091660) (lf 103915728511147) (lf 103915728511147)) (lf 136904835916005) (lf 3473789) (lf 113261375242286))) (node (node (node (lf 7379454317793767374980) (lf 963872580879171642) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105016045559979) (lf 8560036930209727168534) (lf 105016045559979) (lf 105016045559979)) (lf 974965) (lf 14362386518)) (node (node (lf 3825410069) (lf 1144027563506221134) (lf 3825410069) (lf 3825410069)) (node (lf 15638012101) (lf 12348801080) (lf 15638012101) (lf 15638012101)) (lf 2056315) (lf 11543085084)) (node (node (lf 8338730055520019054755) (lf 124805710544934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12765696389844702937114) (lf 3457359) (lf 113260301500446)) (node (node (lf 34637904994343) (lf 6936651389728249266190) (lf 34637904994343) (lf 34637904994343)) (lf 893027) (lf 1089564) (lf 117653515976756)))) (node (node (node (node (lf 1597573) (lf 1080990361923141684) (lf 1597573) (lf 1597573)) (node (lf 11216124826914660876304) (lf 855762000834707470) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9224444023323630321834) (lf 783720902088310828)) (node (node (lf 81605370723245044590043142) (lf 13825441870) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1548474) (lf 84668704292890) (lf 1548474) (lf 1548474)) (lf 2056403) (lf 136348368306252)) (node (node (lf 18143888236565) (lf 9372063008604333998182) (lf 18143888236565) (lf 18143888236565)) (lf 16040714439) (lf 140204511772862) (lf 16643981340)) (node (node (lf 3825541159) (lf 1859678) (lf 3825541159) (lf 3825541159)) (lf 1876069) (lf 3457383) (lf 963857187716382750))) (node (node (node (lf 1220741) (lf 1117005965339246646) (lf 1220741) (lf 1220741)) (node (lf 33538930286629) (lf 9932374036) (lf 33538930286629) (lf 33538930286629)) (lf 7584211023) (lf 1026916381478387758)) (node (node (lf 1187981) (lf 15301836900) (lf 1187981) (lf 1187981)) (node (lf 105015844126878) (lf 770080) (lf 105015844126878) (lf 105015844126878)) (lf 8523817079) (lf 125353251864666)) (node (node (lf 18144022421519) (lf 1022401787874983958) (lf 18144022421519) (lf 18144022421519)) (lf 14430134419) (lf 3293463) (lf 1144031961552699420)) (node (node (lf 8560118009301034123428) (lf 675616916227932172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 135805189808295) (lf 3473779) (lf 1144001175227432990))) (node (node (node (lf 1187975) (lf 12482986042) (lf 1187975) (lf 1187975)) (node (lf 12416516248) (lf 7010456384819777716246) (lf 12416516248) (lf 12416516248)) (lf 17114718383) (lf 8926216246)) (node (node (lf 118208171548823) (lf 117656066375756) (lf 118208171548823) (lf 118208171548823)) (node (lf 7896134315035445444742) (lf 101166210285606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2039929) (lf 136348368339064)) (node (node (lf 105014032031887) (lf 16845586458) (lf 105014032031887) (lf 105014032031887)) (lf 118211594469526) (lf 3424567) (lf 10603626526)) (node (node (lf 103915728511117) (lf 96766418878476) (lf 103915728511117) (lf 103915728511117)) (lf 136905372803301) (lf 3383707) (lf 11677958190))) (node (node (node (lf 10403029131) (lf 102262903619642) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 103364159832086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 974947) (lf 15436128358)) (node (node (lf 5973155865) (lf 1144031961552732246) (lf 5973155865) (lf 5973155865)) (node (lf 6107553867) (lf 103360401965116) (lf 6107553867) (lf 6107553867)) (lf 1007675) (lf 1035923578652311580)) (node (node (lf 125905692598437) (lf 846777891659677752) (lf 125905692598437) (lf 125905692598437)) (lf 69825364451415) (lf 3178841) (lf 131951999451166)) (node (node (lf 91277957943850287122137102) (lf 693632410088325134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 909387) (lf 117656670355484) (lf 622644)))) (node (node (node (node (lf 1335435) (lf 12482723894) (lf 1335435) (lf 1335435)) (node (lf 132503030833321) (lf 9530228750) (lf 132503030833321) (lf 132503030833321)) (lf 7584194637) (lf 94566926090284)) (node (node (lf 7600842263877932630150) (lf 131955757547606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638576148527) (lf 11140382752) (lf 34638576148527) (lf 34638576148527)) (lf 9224480056518695862450) (lf 1080977169192976462)) (node (node (lf 33537051025429) (lf 1022420479036063758) (lf 33537051025429) (lf 33537051025429)) (lf 1974479) (lf 3482023) (lf 117653516156956)) (node (node (lf 7046832169) (lf 6493893502061884063756) (lf 7046832169) (lf 7046832169)) (lf 107598678076771388835266596) (lf 3391851) (lf 963857189998084126))) (node (node (node (lf 188423) (lf 1117010363385823286) (lf 188423) (lf 188423)) (node (lf 93091568025198314593337380) (lf 96766955749396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7449927727) (lf 8925921332)) (node (node (lf 10403094675) (lf 15436054630) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 91270471270436) (lf 13356277955) (lf 13356277955)) (lf 8523800679) (lf 9060712538)) (node (node (lf 52229017165839) (lf 1022425977131155478) (lf 52229017165839) (lf 52229017165839)) (lf 1761367) (lf 3277089) (lf 8322236444)) (node (node (lf 3959808043) (lf 6936669403027247153164) (lf 3959808043) (lf 3959808043)) (lf 1908841) (lf 3408249) (lf 11543740460))) (node (node (node (lf 1253509) (lf 136351925076026) (lf 1253509) (lf 1253509)) (node (lf 136351858360472) (lf 855766396733489174) (lf 136351858360472) (lf 136351858360472)) (lf 13577312605488510992432) (lf 136348368306230)) (node (node (lf 963853893275631750) (lf 136347764326476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286983) (lf 8560118009296671146032) (lf 5973286983) (lf 5973286983)) (lf 13872496543863466033208) (lf 927828389891653660)) (node (node (lf 104464276209806) (lf 1022408385884373028) (lf 104464276209806) (lf 104464276209806)) (lf 1108003719927611542) (lf 3473723) (lf 963857187447685150)) (node (node (lf 130304812884109) (lf 103363488743436) (lf 130304812884109) (lf 130304812884109)) (lf 136905372803241) (lf 3506559) (lf 9150512897748741242926))) (node (node (node (lf 11476787339) (lf 13825065036) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 846761396367786010) (lf 1548349) (lf 1548349)) (lf 811059) (lf 1089660)) (node (node (lf 1269787) (lf 1144031961553010774) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 127556503011396) (lf 42336231399437) (lf 42336231399437)) (lf 14020088513050675347516) (lf 8321925148)) (node (node (lf 56628540203047) (lf 1022421581634715708) (lf 56628540203047) (lf 56628540203047)) (lf 69825364451359) (lf 3391835) (lf 963857187447865374)) (node (node (lf 105015240155303) (lf 792711602964267022) (lf 105015240155303) (lf 105015240155303)) (lf 614443) (lf 136348368306204) (lf 15301640244)))) (node (node (node (node (lf 1597603) (lf 737334) (lf 1597603) (lf 1597603)) (node (lf 1080961229026295952) (lf 6789095454835348815892) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8389501005) (lf 1026915281966759980)) (node (node (lf 3288473615) (lf 15435874394) (lf 3288473615) (lf 3288473615)) (node (lf 69823216705567) (lf 101160975794208) (lf 69823216705567) (lf 69823216705567)) (lf 8121131061) (lf 117656804606038)) (node (node (lf 33537319477261) (lf 124804502126612) (lf 33537319477261) (lf 33537319477261)) (lf 1974417) (lf 3260681) (lf 8322121756)) (node (node (lf 12416524455) (lf 666609712812425228) (lf 12416524455) (lf 12416524455)) (lf 9003056068993060733092) (lf 3375473) (lf 1116979577060278302))) (node (node (node (lf 1237127) (lf 139646433181750) (lf 1237127) (lf 1237127)) (node (lf 31339772698647) (lf 846758100114833428) (lf 31339772698647) (lf 31339772698647)) (lf 16175194343) (lf 125353251864628)) (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940559313576148996) (lf 104464611000356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798647) (lf 1117018059967332359)) (node (node (lf 52228882915351) (lf 124804904779802) (lf 52228882915351) (lf 52228882915351)) (lf 52232775720983) (lf 3309863) (lf 9150359766565317345310)) (node (node (lf 12550791339) (lf 828739301008474124) (lf 12550791339) (lf 12550791339)) (lf 66528037642343) (lf 3375485) (lf 11677384750))) (node (node (node (lf 1384593) (lf 7896134307331279798330) (lf 1384593) (lf 1384593)) (node (lf 94905178124558541550665754) (lf 6125057705276382412822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175177961) (lf 963872583764852794)) (node (node (lf 1677910037) (lf 963883578277150798) (lf 1677910037) (lf 1677910037)) (node (lf 13490512069) (lf 103365904662576) (lf 13490512069) (lf 13490512069)) (lf 136905708437688) (lf 1080950779503951900)) (node (node (lf 1297054836638023696) (lf 15235055652) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1549304248486395928) (lf 3260741) (lf 7896044219945569435678)) (node (node (lf 8707709976289488486540) (lf 127552744914956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9150634525732254580904) (lf 95666437472284) (lf 963865986091106350))) (node (node (node (lf 42333143965709) (lf 16643981388) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064438813) (lf 96767358402586) (lf 33539064438813) (lf 33539064438813)) (lf 2056437) (lf 17046683655)) (node (node (lf 50031738740763) (lf 1144046255204073562) (lf 50031738740763) (lf 50031738740763)) (lf 1695823) (lf 2089087) (lf 12482723868)) (node (node (lf 783718705347707014) (lf 16845865020) (lf 783718705347707014) (lf 783718705347707014)) (lf 69825364353055) (lf 3539291) (lf 86869740716062)) (node (node (lf 8781442908838841073806) (lf 9529720846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1941707) (lf 963857190602063902) (lf 17046683700))))) (node (node (node (node (node (lf 1138821) (lf 1035953265466703924) (lf 1138821) (lf 1138821)) (node (lf 62125695688749) (lf 101164599672846) (lf 62125695688749) (lf 62125695688749)) (lf 1859755) (lf 86870479306782)) (node (node (lf 1171471) (lf 126457662455886) (lf 1171471) (lf 1171471)) (node (lf 68723570810909) (lf 104463939911706) (lf 68723570810909) (lf 68723570810909)) (lf 2023651) (lf 8926216268)) (node (node (lf 102265185853586) (lf 9372063007504822370404) (lf 102265185853586) (lf 102265185853586)) (lf 100949364644899552838074382) (lf 115457101795695841518534718) (lf 737308)) (node (node (lf 1384489) (lf 16845946950) (lf 1384489) (lf 1384489)) (lf 1892579) (lf 3359079) (lf 9150512888952648220702))) (node (node (node (lf 303109) (lf 6040420406) (lf 303109) (lf 303109)) (node (lf 3959873587) (lf 846758097832902676) (lf 3959873587) (lf 3959873587)) (lf 15906676909) (lf 963865986695086126)) (node (node (lf 11879456911) (lf 126459138850916) (lf 11879456911) (lf 11879456911)) (node (lf 140200551866543) (lf 12751192096) (lf 140200551866543) (lf 140200551866543)) (lf 2040053) (lf 117656804884566)) (node (node (lf 18144022454287) (lf 1022421578950361108) (lf 18144022454287) (lf 18144022454287)) (lf 1728707) (lf 3162391) (lf 1144027563506122780)) (node (node (lf 12416589993) (lf 81373255860236) (lf 12416589993) (lf 12416589993)) (lf 108203214782563847118798886) (lf 3359091) (lf 1080950780309930014))) (node (node (node (lf 598023) (lf 12482871354) (lf 598023) (lf 598023)) (node (lf 31339772813353) (lf 127553281785876) (lf 31339772813353) (lf 31339772813353)) (lf 16040911055) (lf 8926101558)) (node (node (lf 47832447049751) (lf 113258019799116) (lf 47832447049751) (lf 47832447049751)) (node (lf 118211393151171) (lf 7010591501604692099110) (lf 118211393151171) (lf 118211393151171)) (lf 17114783975) (lf 126452897906790)) (node (node (lf 52231030431767) (lf 1022420479841370138) (lf 52231030431767) (lf 52231030431767)) (lf 118211661586583) (lf 3260721) (lf 8486285987109820284958)) (node (node (lf 103915460059277) (lf 6936714439023520940044) (lf 103915460059277) (lf 103915460059277)) (lf 136905372803303) (lf 3506557) (lf 117659421818926))) (node (node (node (lf 1138699) (lf 8855401027962940342330) (lf 1138699) (lf 1138699)) (node (lf 105016045559963) (lf 7305757412386998288406) (lf 105016045559963) (lf 105016045559963)) (lf 958563) (lf 737285)) (node (node (lf 5972893717) (lf 1144027563506499662) (lf 5972893717) (lf 5972893717)) (node (lf 1908937) (lf 8560172059089269456956) (lf 1908937) (lf 1908937)) (lf 1024123) (lf 95661135872028)) (node (node (lf 1351717) (lf 16845684774) (lf 1351717) (lf 1351717)) (lf 12765696388194831515674) (lf 3490127) (lf 117658348077086)) (node (node (lf 26941189316623) (lf 7305586271203111387150) (lf 26941189316623) (lf 26941189316623)) (lf 893003) (lf 1105948) (lf 8321941556)))) (node (node (node (node (lf 1138823) (lf 1117019159478976564) (lf 1138823) (lf 1138823)) (node (lf 97318524526761) (lf 107761669537806) (lf 97318524526761) (lf 97318524526761)) (lf 1941613) (lf 94566925893676)) (node (node (lf 113811198828687) (lf 139651802185806) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685099180) (lf 10335535130) (lf 12685099180) (lf 12685099180)) (lf 1859795) (lf 8926494796)) (node (node (lf 18143888236557) (lf 1144050653250683000) (lf 18143888236557) (lf 18143888236557)) (lf 13893165199) (lf 140204511707326) (lf 1015836)) (node (node (lf 7046766631) (lf 2056286) (lf 7046766631) (lf 7046766631)) (lf 57731139018789) (lf 3506535) (lf 8486466131094915432478))) (node (node (node (lf 1351813) (lf 1144027563506122806) (lf 1351813) (lf 1351813)) (node (lf 33538930286613) (lf 90169885884436) (lf 33538930286613) (lf 33538930286613)) (lf 7584210991) (lf 1080959577006932014)) (node (node (lf 1450129) (lf 139653278580836) (lf 1450129) (lf 1450129)) (node (lf 139650796044462) (lf 15570108448) (lf 139650796044462) (lf 139650796044462)) (lf 8121147495) (lf 131950321729626)) (node (node (lf 34636831121431) (lf 1022407285433204758) (lf 34636831121431) (lf 34636831121431)) (lf 1613973) (lf 3490077) (lf 126450683035676)) (node (node (lf 1400875) (lf 82472767504396) (lf 1400875) (lf 1400875)) (lf 9076870068535266394310) (lf 3539315) (lf 11543150636))) (node (node (node (lf 1253511) (lf 125356808634426) (lf 1253511) (lf 1253511)) (node (lf 16644513960) (lf 693636812295585814) (lf 16644513960) (lf 16644513960)) (lf 16040714415) (lf 125353251864630)) (node (node (lf 118208171532435) (lf 131948912263244) (lf 118208171532435) (lf 118208171532435)) (node (lf 8486430125394151096454) (lf 846767995316830246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500640313) (lf 86865042718748)) (node (node (lf 105014031999119) (lf 124806918242336) (lf 105014031999119) (lf 105014031999119)) (lf 135254360342678) (lf 3359035) (lf 10603642910)) (node (node (lf 130304812916909) (lf 6936804511016068513804) (lf 130304812916909) (lf 130304812916909)) (lf 132506789388489) (lf 3408255) (lf 139649654702126))) (node (node (node (lf 11476770955) (lf 1144016568389943354) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150619963546) (lf 855766398881218582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 974931) (lf 16107217008)) (node (node (lf 10268893333) (lf 1035945570361720918) (lf 10268893333) (lf 10268893333)) (node (lf 13893198019) (lf 12617187388) (lf 13893198019) (lf 13893198019)) (lf 2089211) (lf 1080959575597105180)) (node (node (lf 774711505958748292) (lf 1022420481854636088) (lf 774711505958748292) (lf 774711505958748292)) (lf 52232909938719) (lf 3227993) (lf 136350046027806)) (node (node (lf 91277957943849737030778894) (lf 7010456380421731205134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 909355) (lf 117656804573212) (lf 13825065012)))) (node (node (node (node (lf 1597579) (lf 622646) (lf 1597579) (lf 1597579)) (node (lf 797232803100295312) (lf 127552879132686) (lf 797232803100295312) (lf 797232803100295312)) (lf 7584194605) (lf 927836090164428844)) (node (node (lf 7600842271574581174406) (lf 136353804124246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638576148511) (lf 96762929217568) (lf 34638576148511) (lf 34638576148511)) (lf 2007157) (lf 1117005966212005966)) (node (node (lf 33537051025421) (lf 15234875406) (lf 33537051025421) (lf 33537051025421)) (lf 1695889) (lf 3514795) (lf 6040420380)) (node (node (lf 7046897705) (lf 6936615359831718608908) (lf 7046897705) (lf 7046897705)) (lf 9003074085041039229124) (lf 3457387) (lf 9371909846634584522782))) (node (node (node (lf 319495) (lf 117656066375734) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337364) (lf 6936804515414115024916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523735119) (lf 425989)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 96768029491236) (lf 13624729795) (lf 13624729795)) (lf 8523800663) (lf 1035953267547095140)) (node (node (lf 52231030448159) (lf 124804636803094) (lf 52231030448159) (lf 52231030448159)) (lf 48934106587207) (lf 3309861) (lf 139646433181724)) (node (node (lf 11745468587) (lf 693631314737446924) (lf 11745468587) (lf 11745468587)) (lf 62129454243941) (lf 3424633) (lf 139649520484396))) (node (node (node (lf 1384581) (lf 12483264570) (lf 1384581) (lf 1384581)) (node (lf 136351858360472) (lf 82469277925398) (lf 136351858360472) (lf 136351858360472)) (lf 1657386792662171696) (lf 8926494774)) (node (node (lf 963857191877664902) (lf 963883575995449422) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 5973286981) (lf 101166881374256) (lf 5973286981) (lf 5973286981)) (lf 113643491687329514818043960) (lf 963857187447488540)) (node (node (lf 104464276177038) (lf 1022418281489170468) (lf 104464276177038) (lf 104464276177038)) (lf 1549287205854838808) (lf 3506491) (lf 86867458834462)) (node (node (lf 6936768500368374268044) (lf 104463000387596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9150666052579048063176) (lf 3539327) (lf 927837189072076846))) (node (node (node (lf 13624270987) (lf 14362001484) (lf 13624270987) (lf 13624270987)) (node (lf 33539064504365) (lf 855768595756744730) (lf 33539064504365) (lf 33539064504365)) (lf 679987) (lf 1106044)) (node (node (lf 32437673631771) (lf 1144039658134208602) (lf 32437673631771) (lf 32437673631771)) (node (lf 1495254455082893380) (lf 770136) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 1711436586065756220) (lf 442396)) (node (node (lf 88858040197222780681601030) (lf 1022425979681292348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69825364418639) (lf 3440987) (lf 86867459014686)) (node (node (lf 105015105872015) (lf 855761998686978062) (lf 105015105872015) (lf 105015105872015)) (lf 109412288176133264657432618) (lf 8926494748) (lf 16107044916)))) (node (node (node (node (lf 7158066364012550996100) (lf 16107044918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1080961228892078224) (lf 6936669407425293664276) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8389500973) (lf 1035922481221517356)) (node (node (lf 2214731789) (lf 16107044954) (lf 2214731789) (lf 2214731789)) (node (lf 69823216672815) (lf 12348489760) (lf 69823216672815) (lf 69823216672815)) (lf 8389566565) (lf 1026938371710943318)) (node (node (lf 33537050976269) (lf 1022407285298987028) (lf 33537050976269) (lf 33537050976269)) (lf 131955221397648) (lf 3293449) (lf 139646433067036)) (node (node (lf 15637749927) (lf 6051198665889813790732) (lf 15637749927) (lf 15637749927)) (lf 9003074083391570215076) (lf 3408241) (lf 86869740830750))) (node (node (node (lf 1368199) (lf 1117019159478976566) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123407855654) (lf 103364025614356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114734831) (lf 136348368306228)) (node (node (lf 1220629) (lf 16644014200) (lf 1220629) (lf 1220629)) (node (lf 15369543875) (lf 127554355527716) (lf 15369543875) (lf 15369543875)) (lf 7986667575) (lf 125353252061284)) (node (node (lf 34636696870927) (lf 1022407285701640218) (lf 34636696870927) (lf 34636696870927)) (lf 48934106488855) (lf 3457325) (lf 95668115193886)) (node (node (lf 12550758563) (lf 846753699786391564) (lf 12550758563) (lf 12550758563)) (lf 66528037642341) (lf 3391869) (lf 102266258800686))) (node (node (node (lf 1384601) (lf 927843783860142138) (lf 1384601) (lf 1384601)) (node (lf 94905178124558541550600218) (lf 7305649325995941199894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175177905) (lf 622597)) (node (node (lf 3825410071) (lf 9371909873022863589454) (lf 3825410071) (lf 3825410071)) (node (lf 1646791) (lf 846777890921480248) (lf 1646791) (lf 1646791)) (lf 1121531563521933496) (lf 1116979577059786780)) (node (node (lf 2617548835) (lf 1022418281623388198) (lf 2617548835) (lf 2617548835)) (lf 52232909905947) (lf 3457357) (lf 9150422816960100646942)) (node (node (lf 8707709974640019669132) (lf 81373390077966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9150666052579047833768) (lf 8925904924) (lf 95665833852974))) (node (node (node (lf 42334217805837) (lf 1015884) (lf 42334217805837) (lf 42334217805837)) (node (lf 68723570860077) (lf 101165404979226) (lf 68723570860077) (lf 68723570860077)) (lf 2007267) (lf 17046757502)) (node (node (lf 102815008776339) (lf 1144050653250650202) (lf 102815008776339) (lf 102815008776339)) (lf 43435743043599) (lf 69826438225983) (lf 102262903357468)) (node (node (lf 8486285992611741450374) (lf 16845881406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1859683) (lf 3318163) (lf 7896134291938117009438)) (node (node (lf 8781505959783715651726) (lf 90169483231246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1941675) (lf 86870344810526) (lf 1080977167783411764))))))
set_option maxRecDepth 524288 in
private def p15118 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2da402a802d005e1914126817512be24841188954860300b4017892512b208c44b741ed8c7219d401883970096002c02b817d131e26d4518866b06021914312866d02ea0a7c25c804b00ae002c0be81ec860300ac0178275050a184c0dd81de83db10641c0866d0c4a12840178ab10872139c015802f0376076c10284fb0b8a16f42d285cd0a8616342e581ed0752141c18083150cc528c627e805500ae0934025800b02fa00b401782af0c4a196c322866d053605d45638a3104622aca558c61302d22ad227bc4e709ed26fe0da8b02936b013433d84c116ed263e1e384c30b15262e51689c3022629ea4c3c3c712ff10f4231496b86ea19a24b3c32306da0d8a238c4f5168211c22b0c561060515962d2856492770db428048ad909e26fc0898a74909f043408c89b48a9f2c842a747e789da06d414a825a85170a2c55d4629852209b22e0c02b005e084c0db81da8b77084c14845a9805e00c45588acb071e2b222c5c43d07610e5e1c283968b0b162c2dc8562872f12941e68396809b01340168031091a11f4199456f8b4a16122b6c2a11029149e21883a48a3716c428d804889cb160c2dc85c2881303c4032435b82ba15bc1ad44038ada16ec29343d5968e15e21a8c5c10b5211e2026c84f009a2cb41ea83b5115a118418e8351090a11f426e849f08320e04272848d16720ccc15d83910b0616e42e184f286a3262c4b5848d090a1024201803d007600fc020893b1232259c0fe898706a2079c19f86288a4b15242bf8524816302c4065404d890a11f402684dc8cef0b44188454d863a0192026c04d09de13c44be88c28633088c11387e6809f16e42a6404d965a2e441e383d5109e22b40268677009e03cc078897f1726060400e838d091a11f41608332809b2e4418c80a9009a2cb41e383d5115a12342428409080625fc0fe8181003a0b3c1a5898e8cef19dc0324b95894616ae2dc85ab08f114862dd85208adf15bc2d88532972713bc24684850812100c27881fd03f60ac4047834f131f263c27788dd1202239c1b588f491bb2e4c46e88ea97270db41bb88e292ff13bc278897e97231184596497f855e25fa4bec97d10ad2e3e5a3855492fb0a6441148ad890a11f41e984d8909f2e342788b2d12fa0f3445683cd109d2cb6242847d09b1213e596827b109d2e36278828c8a3b012428e85708af700ec1014109896e0db419183630af616042ab85d504be0fbc28341078212004c08348dd86e223725c5c213088607fa5b5c25f0ab20da22adc4ef089a2daa2acc5590ab615f2285c4ef098e11142854b8989da0a641a945698b7215a25c3c5810acd2c7627680fb16392e162ad8558968f16942c6450389da0a645a344718b96153c274850308e2096a5c1cb130b7915862de85cd0ac12d2e1c18b4a970312d4218850096ff0b141d24b5b86522d6a0d3c1a704ad2df62e7850096f713c4153850e8a3310ac28c4b79885614022cbc59707ed2dde21f85088b7f132428445138a2616fa5a8c4eb05d610745a8451989d60ca428c8b5a8ae70c941a745198ae6140428c84650b7a13ca5bac5cd0ae52d6e275836506c60fb45ad4575887e143a1a9c4b90a090ca627385cb0b9e146428985bd0aea0d941b183e708d213ca10dc0b701b108661938329003d017610d805d04310d361a9848906992dce21c84e909720a7c28142ef85e20bbc00f4b7189d213cc17f8b6f89d212d4218850296db0e0c1d44b6b854e142a5b4c387071605fa5b3c4fb0b270fdc2de85cd0b25145e28b857a96cb10745b1c37109d22d8427985bd0a3215cc2e58b0a96c30dc4176843709d21194234850116220d825afc5c10ae92c46588857496bb006c0824b5b88de14025acc3890716007a5abc4b706ee14022afc5a50abd105e20b82e916ab01fc17c459f8b7e17042cf4b5395f616725a8c5cf0a2615d42e585190b7a13cc23483608aa30e1c2a84b4f8856275e27485028aa30ff425483988a832a9c520811913ad145604781bd054a07fa17fcb410b9507be1c185510aaa144c28a85410b12165c0f783a905fe0fda5a6c5b90b15094612883f696970b141d44b4981560872587cb0f0a0d2d1e113825a968b06d411382628a0313a42804b438ae62d062e685bc889305f42248180967f00fc0be8449165514762cd851c967b0ad41674b3b805e06640b08170861b0b7c186831e967300b40798064966f066c0cc81d8966b13c40dd840c966300fc5984b33855a11341584b31830200741684b2f816a0312040c02b01012c9e01f8b26965706645954b2d879a1fd2595c03f02c20602594c1f516492c9e0c0800b00c92c9601f819b03052c8e2738b1f06ca09742b9846b164314642de84fa963f139c2a785570a32145c2de857b06c60d9423483e709f52c76130847706cd2c6e27484b90542141a58cc2e700c92c5e58b84fb0b7a14642a785a704b60fcc23c4b1787ca0fa423c825b0b5616e42a94b15889e0c42589c5cd0a9d2c4628985ce961f2c1c12f4b018702128c20d8b00961b0e141cb4b0b89d210dc176850108de0d82584c4a1083e0a1427a4b078b9e2c162e085509607088c12d4b0182d20e522cac4e90ae615d428c85130b7a173c27983e30a0109462e08594849f094402f824e95ff126420e84f495fb08a40c04afb8b9a172a1ecc5170ba90f5e1eb806307b1) (q (ReplayFast.packedGroup 6 0x2e424a40a580d6029404141bf845206fc1384bc9884e0e625e3c0f1033a094a5e2c45d08b2103210ec05f04390016064800502ed2f0e22682ab0a1d16665a38598833306640be4bc180da020a5dfc46d08ea2ef64eb8b07960e096a5ddc1a102e12ee6157808f05612ede1b68a5e967b0db459e4bb587c6275a1c8c4e507212ece195834e84ab018412a4bb1850e1b925d7c2a1103d2eb60dd826e975710e42834ba9893213da10ec05b04390bee17582fa974f107427c4ba5880a09ca5c8c4ad17212e8e1a9881e9743111c26582cb075d0e4e0b484a307250d4e1508352973f08842d5450587ea098a151c2a30a09169613d85a4973b12bc2d54b9b836e07fa5ccc4c109b12e5e588836497270bbc2064b9189e60bfc2824b8b850203ec5b34b578a1a143c2458b56970f1304286410981f6042257fc4a115fd2c6e21b8b1a959310745644b7f894216545ad4b7b81de03425bbc3290a092dae14384a109ed147e28f85bc96d3089c12e4b67963e09725abc40504d92d1607b825c9683099c0834b3f884e0e7a59ec4ad09322c72597c5cf0a2613ca596c419093e13ca593c06f01012c8626384450a112c762ca836107ce0fb427982ff0a012c5e57d836107da1402587c2ff03d92c2e15a82cc9613067c0be4b0396be0d8257fc28703d916ce2c385b2909f06f4101409180e602422dac5130b691736174884e8b1f173400d82ce8ad706ac1ed434589360ee4269430785da0c8c2c4858f16be2e1c2b58369060e04e41a24afd837a09b257bcac906c916e62dc8af895932d0c0f64ac780e6024a55ec44d157713042844ab5889a16fa559c44d0a1d2ac620e84f294ff126420e8967168613ca12fcb8304bd025e0548096937f112c2df496786460bac1b0484f89ce06d41408b668a930bb41b0420d816e0342024c0490a9208322e6c34d06960cb4068456983520f7a2b1c44b0a110d0e2b18569068516e657284cf15ed0946128858883df10ec0f745b789da2daa178c4e7162d003e00782f08b630bac58e410989da04222d7c4bb16fd16b61b88b0a87b30e0c1ec45a78236213a2d2c4ed137d02c601a80b08a4f0e0c293459b89d2259a2c8c29516890d4e274835284bf13b412f439187020e421d2c383074905ae013816a857b00a415e40cb806a032a064c035019102260198088811700cc045408d806602320bcc03702f105de01b81768a0b13a428243a787060e9a28fc5cd0a3d161e2e685868abb166c2ae453b8b3614ea2c0c59b0b21151e2cd85468a7316c429c45298b6214a22b5c5810ad514be2c0852e8b2f16942cb45a38b4a168a2c1c5b90b6d152e2dc854a8aff16e42c145498afe152229ec57f0a7914de2bf853688f316bc23c45998b5a11e228fc5a708f10fde2cc83f68093147c0244a5f853610e427480fb036a2c3a12dc4ed04b5098e276826284bb13b412e426189da0982279c4e709e513e627384f894bb139c57f450789d2141a1b2c4eb06c90da6275836886c313ac1b0436389d60d8a1b3c4eb06cd0e4e1c08392872b0e041ca42b780820ada2c5c3870b1528c60db8b8a8aeb13bc2ba49b589de2dda4c7c44d16f516fe27785be930f066459f4449807e11224b5c041167914562278514843700f410d495f886e2d5a4aac02d165d05f601f817c82ff00fc0bf4181807e06020c2c03f03090b4602082d0859f010416742cd80820b32169c04105a51436277850c8a1f13bc287450989de1422288c4ef0a21060e01f8182925f00fc57e427389e209ca041c02b010505961c5816485730e2415c40c5805a031204ac03b01290ece1c383b281a700f406940d5807a035206cc03d01b1035e01e80d6812f00ec04b409180760242049c03b01250216015808481a300f40684399870a0e621cec38507390ec61c383b0875f0e1c1d7416f805e05ba0b8c02f02e10b0601882c084db13c4136426f89e209ba138c4f104e124862738b0887370e141cd439f870a0e7a03bc03b00ed0e5e21183968b8310942e0432b86560cb400f45678036004c17943d988620e9a185c4e9086e0c1428383d90acd01de054830b00ed0ade18482b7059d19de23f848709b101de03b80928c5300ec01f81fc8b9728ec0868a7e8b1b13141a7848109b9156e262854f894e1372178c01705e219da2a1c3250665138e253833289c3138423d84e28a7f22d416288988023003c008810489eb129c26c447189ce153a1d4c383086a12f40ba83a68517139c23841f5893e10640f6c4e709e901360dd81da801b003431c404b915a287a006c1ed0b8219d40188397005e19ac309828502d20a2c0f6800d0cf613042ad400d83da06f42e0804d001a0ea4006805500ae01340f68031072e19ac2e0861302d2093432281bd00a600bc02c8abd157208ec55a8629164e120c1e384da801b015402b867503da00c41cb866b0b82184c0b4824d0c8a106425080530012012c0178059054a034400681f5070e255c4978b27047a2552006c5f90012015402580d10c8a0e04029800d005e015c02c84c3098a19b459382d10cca10c4063837b14ba297c58d83a30ba615bc1c941f583da0a942fc867500620e5c33585c10c26191414284190942139c0fa866d086225ac58d8b210b9513ee2d2853e8753122c31441f588860f1c1d881f5130d07b631c81ed070e19b4312804b00ae) (ReplayFast.packedGroup 6 0xa6c21c81b5177914ae176852a97df023c0ab4bb5976a13ca5f6c43706fa140206ec3b901b9077621281dc97b710c45b64bd58b8e2daa12fc25f09ed2f3e0da826088070e0c20145bf977e2ccc2df4b0982ce08d2069c0ef01a50b2e16584cb088e2c225e6c5c715612f2e2898ab088f313a423c493f979a16f223cc93f08f216ac5c285d117b124fe1f9893e812b055c0a98073012928462218a10978f0a345714bbf899214324d8c11f13612eee018802f073d1446264834a889b11342884bb1870610cc1768596973b0e0c5ce4b9f87e611d412d426f837a0a9413743af89860eba2e6c2e90b2d14ee20e843b0b9914ae21d8596876700fc02083b282ef05dc29d852a961b10a458643a788520ef425783a696f70ef425784d296770e0c59d455d80b615725aec42d08a501b6036810a96b72dd41b34b4586ce0fc42d54b3b897616aa1d8c445098e0ec2183c2c5060e151259bc0f701fa1cd2598c17307612c6e2598b9e93cb2c6c535813513c92c6e098812d14152c6608a8a72961f0bb41b445b382ea16ca586c3bd08a92c2e1758366960701bc0414af7823604744d04a37878a130c1d8459d802e2d722c3c5870b39240e1de8902942f00f401d81569083088442045b3895e10a41de83a70b66134a22fc39f08be05ba2d8c1bd054a09ca1fbc2eb07ee165c5c285790b61284e49d832306da2c0c2e740d38166034a21ac37501f22d6a0ecc42503760762201c1b5086a13b42014a11836e10942064a0f89460efc4ab4a07802a00640824a0185d62bda2d0c5a108a906e600a81b91235271e03f8283138d27fe58789d68a9b0c6c2a645a597962e0c2d2499b844609e45a24277844609dc5e74957849612cc2694939882624e2183c373060d0b5625c895685670b54159498981662dea4c3c43717a924fe1f58bbe8b5f089c49f459188562fb22b8c28517610d162578344834302ac0d0446185ce11822a2c4330b5d0f661be8b1a81bb12d41ec40b181ba02c2293c4b50a4d082e2768590814f027410585710a8901d60538074808700cc021498585ba2c2a15bc2df056d05860b0898692d70b744b54203889e023c101495785322f6c281493f83660a6412d4939965e2fb2491c119146d0d6626089b486930dc41b242bd9622141a0e5c3e307d22ef20d0c1a10396087a159c0e105660cfc15e834906b1237e0568084873b12a41ce4405894a0e62040c0ab01010c46202840b0621151e0568bc08a6b151c29a47a1815202520d4c1a9124515a603d8079081911862308568833305840cc42f7883a0bac17b479785d20bda2cfc59f08ad147e57f82210a3d1e2e1c48387091e121c1a583ff85be0b3a1bcc3790f2e1e2c1b587a086f30de446f837311d90de61bc836f11c90806277844d0a12121c20641f9840210140fc408180da0202166c2df061e0b320f0c0ad0105075e0eb83ff03c1182e0d5806481ab02dc06a46098c16182403240718896143a037c06f00e21032492c017012907ce19284e280eb01d40f98094924702bc58c491f80d202222d3c5a7133604444d1491b83b2077c055808292330a9408248a79022255c4b782331245202e247847f05760cca404c3bd114d201e1c28387100e202c1de8808922f00bc01581de901f0e141c58bba8a230aac28845818b02203a408c811124a08b448f4811845e08c44ac4255870e0e140d5825507b91af635e811b0222246a35ec925021a251a320cb3703011786230856a8807165c2aa826086af0edc45c40cb8196100c1ab45df876e22ca2c0c3b710210d76077835c8ae3148404441a3870a0e2c0d1455d8026020a28ec945127e08c448d4049814601221fcc487091e0d3a0d2c385071606940b843db8bbe178403243c185c60b021d6cb0504b90eae243847f05ce13620d1c1a302e10e364c28989067e24e2112c21308c503060608225046d0d1e0d5824c86630e141c381ff80c2017c1ed4163885612b44eb4043806a010c4f540478a3a0d5a022c3f907fe07fa021c039006e2844500816307560eb419884d914260d1c1c6803714022f1c50380391422058c1d58a170742011c02284cf078216042b88042868f00dc5008bc7140e245c48c80391422058c1d6833101760eac50b8b3b13fe284c267864117de08c406289de866300e450880371402058c1d58a17094e12a45e38b3b140e27fc1988a12833b109c5864163806e280401c8a111232245c0ce81810032058c2ae8347166203522aec039142200dc500819d14262cac4ff84a709522f1c5038331142e0b841ee43318952129c2ae84cf141e1904198823113bd067601b8a01165627fc509803714020674503819f142e017c26784e10c8208c44ef835d81660312021c043008e0d74509455d899e0e3c35e43498aba15c21a3c34706921252598c06100be2cc25f7c0ef01e2277c1188a0696130ecc58483ae88bf0e7c0d28b0c88b7117c22d840c97db12e44eb4beb8a2e17544af4ac99592259a2d7c3830b5d2fa65a1836697cf13cc2da84d097cb03c406b4be38b6a13525f0c5870b792f7e2e285a308a52f7616584cb069524ee25b893a97b72e142eb89d697b3275c1f7825a8b43134c2c185a097af10fc2df4bd5858a257c1bb8bd38ba62f462b28302979f06cc12d4bcd95f6275a5e5c4a104f607b25a9cb5308a508a606a80bb8176))) (q (q (ReplayFast.packedGroup 6 0xe1c1c581ab0302123c1c28389062a0c741608539125217841c3803d0cb21b2431983f902ea1aac4b28931067e258a494c385071209541e984010582123c0d5831d080e18a42f0cb3909c50b9e1c2838705ce1782493c95b12e208c4493437385da0dca48dc1690f6d24364ae8973046224a229cc387071214e2481c38712050ede1c28387115e0edc45b49078f9e081c3db490392060efc1db890c92070e141c38903120d1f06243847f09bd164e5208a3503d2277a2a9c2eb05da21d2283c41316c513fe4e5811915210a16142828907b510861918b3c880b107424c83bd17be2ac215ec49905790fbe1748986831310dc0c443ed85da284a1d7c3c7075d0d5614388b0860b28c40438304808300f40208354833328dc21383c5033210121f1c083010a1094037430985be0c3418f830908190f561ea8470851710e414541b387fa145c13e80fb05d606cc49f836509fe0f8a0d9c1b304fa13ac49f842108e60fda19cc1271419098e1b6832307da0ce413185cf07de141a23ac323161d11c625d87c088db12f42a9437386e60d92233c3810832164c0fa426188e20982178c47308ce11b423a82f085170a2c48d846b160d246e4eb8465051516be13f85ae920b0a642c848b1882607b222fc4b917b10ff613f841f0366155c2e380fb03da11ac13042bf857e12a40b7845f073a0ff421183df05c20ae23e0c433169519fe191836d096e2c721a4c2ed0691182e20e8afe87c711dc23483ef07c6096a2bbc15300e6055a2a8c3bf077222c22a5c42d0a5114e617082ce8027004c412452b8586149e1dc8526868b0a6c29540dd8b8a170c5a3858301ba08ec1a2452d96e62072295c29f102914a61df845289af2dd458b42439622090a257c43708721f02224cb5106a511061408b2287870a0414c8576860f12ec1834399815e0c7a17cc36f12cd0b1e1638354857b12bc20983bd17cd09de20983a717c213ca121c43706e2140211bc36d057a166a0efc2ed03bd08d6154850c842b10ac1bd84b70a01084e173860a83d728540968a7083bf10dc50941d98856284a0dcc4b716f10626256850082cf144c27c40cb802a006408540058a5214e40024081839a020205dc0d701a2131405d40139186004c38840c3850e1ff2009c881002622f424c8ab10b8a157c209899b01862d543db40c389322ac42e185830a96030c5a287fc8187004c24c83b504ee109c254852d0ffa0e6411082871611030628b8bcc80fb0c8c1b585488027004c14887fd050e08842968499110210740f685c50b86157c2a5823502ce229417580c3018201f417c40c3884a088424c84e704b22164191890516362e74447838106fe22dc22088af0786154459a40c1896614b424c87fd11020a1c20e81ed0b8a157c2e185830442152c11b8235018622940dc80c1009e19f433c81d9008e062411f8243019603e40a38a0083b312cc29684990ffa2204143841d17c607b20dcc49901c2135c16c82f681c30b5c17b40138ffa088429684cd049e126412c885912ae1edc44081bb084a0a1c4b6896f09ce13c433f867b083a07b42e285c30a9608d40b381d91236077c0dc88a504260854009806b00de11243e780e1140a2b140f5852b111d255e20f8287044224842e285c30abe152c11a816702d222bc44088a50952108c1cf807f05760bea12cc4cd0162230c388828104b214b44ab499b85d622924abc24f178d24161b58ac884f709ec3fe43d7870a0f5a20dc4b517b50e4e20d83928fcf129c5cc451f8942147a2e8c3b9120915de2388b688aa7089c2a983508a5b092c3fe43f38aee15f42d58b8507e609820f7c17503dd14162848b330a1911e6030847889ab0ef45ef447980b60c7a1f2c7a5077a1e9a1afc24b0f750d4611387e684ef22bc1df88bc81630d441f2835f053212cc05889d707c60fbc113827687cb0a6425980b113ae10dc4468bfb0e050d7e3838bfb11450d4624c849d0ff509de13b8263170a17242798b0a84ef0a6425980b11712089c1af8351161509065ee8708816302c41f2827b05021bca058c5cf160a09dc2e88583009e0a6425982270ff61c3c125849d12ae090411f818f01610da615a82c086732c145af8368833b12a40ce4225884a110c112415f8856114a070c4411725032e07080ca816317442c184d50b9e2c142a5827913362ef411a8479046e057c19c852d01610da628283688b9b10742e64bfb85020f925a2c49d12ad2cc601e80cd0a99175e5af836482f3113c0bc416b8bae1c3a0afc15f02d52c2e14c8b8916de0db444c832517ba22d22ebc0fb11450fb65c285d70aae145c191836d0a0e0fb41b4434f864a0d341a7847b099625ae4b5833287cb12cc24c83e48a7b0ef42a24537864a2f720bcc08f03f905ae29e853702f20d140b5493f81f62c2a3ffc0fb16891bd61bb889087d710dc3ff43e5844e0a640e581ed07ca0faa2ccc1171385140e1c18599075109de14c8bfb04ee1bd210bc1bb042d0fae0e589fe87cb16f41f78b130a0502e605c80d884b711c412d435186a20f941f5893f09e5111622284c716612ff620984f297f709f42d7455382ea154c027823e97f30ef42598b4d0b060e9c11d84d297ef02ec06c4bf584162e3c1d44bb582ea0e9a1a8c4e706a216ac2e785c317692fce2568b7897e3166c588893a87af0e1c1eb8990977b) (ReplayFast.packedGroup 6 0x69e003804b005a00c40f984e309122cb435986a50d1e0bac509842b08621b2c10186c481ef001c016803103e603dc11d84e30642124c02584b90b7a069c26b8668834f012c2de81fb034e07dc1b6866883ef2c4c5ba804b0d361a9417583670b5e03d42d8865c834f13f402a805300ae01640d381f706f61a6a11dc007006200b40f985bd15f6012c32581fd0ca606bc21886510986080e1e384f481ef001c018802d03e616f457d804b01ee184432585c10ca607f621581af9276193207bc04b097200c4003802d0b860e0427486390442128c2d5832109c50086211839a80130a1c2ed4007804206bc003864309521afc0b480f70bee01fc02a802b005e015c12981fd1389001e00380f70042002433441b38cc6257c3324009809617940d9865a800f06bc241802103820a440de8009000e2bf448c8270835f0374334804b035e03dc332836d14fe19d206ec02d0062150a010c1af01ee012c02b80590cd20cc406e85c107c20084173820316ca108411d42e7805a00ac01889dd148e2be41998aaf06da0c9408c85ec8043015c02c804b035e0cc407b866901ba17041f08675092e012c2568b65156210842e18583004208ee11d83b9077e1b043508ba105cd08ee35c86930d3e0ef429b86b68043125c016802b004200bc0188af513ba2afc52384d109a60b5c0c8823101ce2abc2ec809f008d037619886210476187424c8b651562185c21086190a6e187c1dc80dd16e10cc6017803109520e7c213861284071afc1df86ca835f03dc02584e9005a00c435886cd0bea0bac5b2841d0d2e0cc435183250a6e0ccc361847b092e0e0c2188b7106962ac414982c30b8a16f45a3859716ea106c0d7843502e6080c3014331896e0c8c1b68311163a10ac24f88b905a21aea188c2eb142503de346804b005e00c402b805906221a241ce84a905a21a3c1ef80f70d0e10845b186830a6e1a02188c04b093600b401886870d1e108420c84f30d062d8c2e283250d022d1c199853708f61a2c295834a81bb171406e856f0c220e4c31a430196a62fca173c6950b82185a16ec6af077e1ab2168c02f006212a4211839e82cf0e045ca404b809619ea081c41d02cd012e0258bc30bf103de207841908262eec35c404b8cea048c00480070bca263c32d810301ee0a04146802d0056012a14bc41309f104e60a0813914b109ce4fd813d13c109b62528b3e849b268c513810f143d09260748a38848f023c18882028477106420f861c83fb195c321824b0d9907ee341836d0d0d07de0d3837506de1aa20d3c6090bfe0db42fe415982b205720d2c2dd06d103fe07f822b0b61068e05482df061e2494167419f897a140a0bbc80b01c105c61c3838907fd03260bb80c882b314d41044063870e201c0ac8063077e20320adc1ab167105661c38581100d052e1c680fd81fa0cec19e893481fb260c1a0893681c30cc44c040b3890e123c02040a785321efa034c66b0726184a031c3b906ad012605380490526018c03487cf104a1004203849103f61dcc14b885901c209b2034c06300920a4c3e780690802101c1c38b2b101e07ea034c539104a0124203838507f60e1c1c580fd047602cc4ac89610c8201a2059c0b3051903f629c80b303460a344b740b380c61f3c33d80b280c709344124049904a09343e7804900c603861c288af11861064102827503ea17142d180e10b7622f2070c387116e0edc26d40b3816600fc2008407054a15ec05940a7814e0f4a024c0490ff902ce24882e68093018c059804901fa03843b9871101f2229207ec04901ea018c203849104e60a32070c2a5051901262038401016618a403181a3070a0e1c1c580e106ba03f40fe8181014e017c0c38955128a244c4a1894b049200cc14883b7116e22bc0e0893d077619e402440fd81fa25240fb83a881fb00b41c5838900e602d400f40e18166018c2008407070e03f459581a503f60a3413380e1129503f603181a3124e1474077c267051903861da83d2816709343e740a7870e0e2c0cf818080c709341c7853900c625d2034c7fd123622ba031c1a312de069c48884bd080e12441bf838500c609c43fe8301048e092412a8951118622bc33e8679114a1c443b984a1083205640f6851f0b8a0c8c2af89791102038402340638ffa068c4b783870716091c124806312c206040c281f716522cac02f819f122a25a4453897b016624cc0348955128d01a60348139076e029a059c0b30295018e0d1896f049609241c2838b047a24cc031814b00be03bc0b8881080c7068c4b78487070a0e1c1c5838908fe02cc05b8811128e06940b8897b00c60e8c4bb82d1019e137c3d588ff01fa21ca0a5c0d10246052c0a7894712a2245404d891f0a4214c40ad80c50d79069e01e803f034d14e63fe88c3050e1c4226dc42908a90f4e00981a30f810ea64a0892d047a2512126c013070e22dc0d1848708fe136c1da83a90b12144c1c288af11861c443fe841915fd069e499823d12c1068e12683850712068c33b83d3034e018416043d387a626421fcc9071179069e20083fb0cee069c23143d392060e141c388b90ba2242a1c7c387116d0cc61c2838907810b9e12a85b08347068c1268385132226044ae838f115d095607f810116b1004e00988c0849b06ac12a8331049909ee42c827b11850956173825507a6)) (q (ReplayFast.packedGroup 6 0x1bca0c6c18d031e06540c58aca831f0634560818f15a906360c6819703262b0a1c6cacd03162b5a03fc6df00fe1cf21c5c24d023a169a0f1c1e31619045e08a811713390936456824c8003079c0004389821e04344d34127824e049409589e884e70e240938272871327b4524814514f106460c88193156d0e060ba81fa86ff215c105882281db0c8c1b7836281d72c4c57d82270532117a073c0e701d603b451243698ece1dcc1b6876882730b6c0758046824f049c09c436781f608b21abc01901890d5625c84b5096e20ca1a2c42b07d50b560da82d4833f29140868aac81e308840cf40bb81e202ea1a1c42f085a10a43e94337823e04745154331862e0c4c032432b86da0dc4390432193a628f408c8aa0860f13142b940298052009c01189c885f72c940b242f5858a03265e88578814f12c45a68583173a0e9419b84d08113047c4de4005868a029c3de4003870a129424a40018316001429180890002000c06442f385522d5a177c29b17550b9e26183cb09e905fe07d817e85730bac5f48ab08433086415c428b8ce6199c2f1865f083a0a2c2af85c515fe18da145c41d05150b7625384c109b90b46056831e853f0b8c18f4277883209dc0fa428b804600a417d428589f22d0c03e427789ca009c014849f0729095625d82c508660dac176832306860c0a003c00704a909b60038b3084c7001c2a641a9800e06a212fc0071765095e003832a84a7001c1774219800e086200fc007003d01960038064847f0ddc1bc423b8d6a1a9c34c81fd0d8d01ee03d82f2846f123c244848d09022fda119c0fb088108b625b8262843f10442a54213896e08da103c4a106a907f6219830683f7126413b41d7852a11b2049c0a90125070e26082348367139c28f41b189ce173206ec0dd05120a1c3d7417f8502097a0b4c3c912fd057e003821281bb15c43794093861e024a041c2b708b501a646f808303a201ba02cc325098a0d2a02bc3a50b0a0c0a02ac08f089e0a94427404f8b06013c259824b168a08fc1da8444801f01cc0074053877a057a026c4c509e900be51f811913a900b600b801b021500ae2ab8b850a2e17241b383e709f10036003803d0811002e1a88b8314b900261b58b8a800f014c02c800d063e002433d8007006219c2003c675000e189402680550016081410384130c721274015802f0c26075c0168275084e07b433585c3077e160c5a2864480ab013431c80070cea189432d864508260a542d2404d801a19ba005c00d0cde00c433a8639000e19c431284130942001c0058057085e05f4322824b096616cc2d0866d076a0ec2018c4c10ac5003631c8009001a19ea010c32306cd003602b8055001a095c33a821f004219c2016c02b005e0132010c021076a00b432281f50b6a2d12010c0210cd60374003800b00ae00c4034866c8063001c312800b00ae0e840bf803081bb001c312800b00ae131c0bf866d0063191412580dc804300bc018802080d305f42c5400d8cea129c004867b00620e5c260800d09b210941da861302d201a206ec1750b5100b601680dc835f05d423841a789d60fda016c02d005e08b41178a2e81bb00b40178ab9046628ea004c0090ce9012e14d81fa8013198400481a70096125c5fe404b834e0024209842b01ba0c445fe8499093e1ac4356804b0be2186c14484f881bb037455884a10c75069e2de8afb0b8a168c0048413085600bc01881a7073a12a45dd83b501ba109c22a81b1040e06cc30c41a7834e16f457d81af01ba06c45b9864b036700245b981fc8363002421580070c4e0c4431541af8b8a168c00484130856129c31e85290c7d069e0d781a7095206c42e285a30012104c21584510d620b7422941b1835e069c25481b10b7a2bec2e185830012001c5b9862d141e18c20d8c00908560c445b281a70952120423d81af0b8a2d1c32586490a6e0d2c16186550c9e149c32841a78b7a2bec004842b000e03740d341af8b7a2bec004842b000e00b401881f3034f069c315869b16e606ba0d3c5bd15f6002421580070622189c5b9864a80130024003862f034e1a8406e84a90d722cb42de8afb16e6194a0d3c007001218bc21c866106221aba0b4c57f0b862482004c2d1034e198400380090c4618343168169000e1834311802b005e177414889c68013069c0d8861d0c1e00240fa85bd15f62dcc30841b1836206cc49085bd15f62dcc32741b180aa014c02b8059050a06c421c866109d20154029805700b207d423385c50ade070c03f82f516020f6a0e1c1f50b7a2bec5b985c509f619840d8841d038605a431a41a78cc2107411d81a704a6169431c4253884a094c13a89170376196a129c253034e10e411d8661083a27fc25684b70972192c32a802d006207ca129c49f094206ca11dc0070c4a0a7c322421f85a219aa101c43d075d07ee0da828a83670b4431e41a7800e18920b3c22102cd03de21582a11271012e017803104d9001e07b81a7000e00c401681f30096193c32583970c8e194c21583110c99069e07b81a70cd6001c01883970cdd069e0d981a70cd506ce228804b097200c4003802d03e6014c02b81c1043e19d40fd8b4f120a0a840d9865b0a2a17e20fdc5cf0a26248431c41a7809610ac00384a7006200b40f9802f073e109c30c86150622186a07bc0f7034d07de26183c709b1) (ReplayFast.packedGroup 6 0xa0452f87c6848b1f6c16a8830800b091400281b183621f22002c281000a04220d8c377086e12dc14081b50536297c17785d30b9e2c141a88b9f0362209a1bfc371044e0a645b34245850212dc4428bb70f89085e0c482ff1751072e24c8281042d00260e5800910ae0dfc155850b048a22621bfc89907e605ac3e682bd8afa2e141bf4245914622d4064888c8013072c004884b17862c8444a82810826224444988830f8e206c07d82ed044e100a004c1cb00122f0c12241ef83de01f2122cb210443214440a88490f7e0fc40f7c17507a900260e5800903de22e4444889f05020fec1e441ef8502104c0f78499116217145a382210556142c15e88870852091215ec28504c314f444e42458502126445885c5168e12c42098885110e09841de82bd06760e92110c281093222c42de8b1309620884113835106c61f22110c41305022064142881c83df104c140888b050a22820ebc88b0f9622cc0da829503de0d42004cbc3170e0a4c0eb8889103e089c004889e83af2e1c1498b2105021f9c16e83b5048a075c202854504421622202c281080a089c004889c880b104c142883883af0a04443881903ae1f12064c2c508660dac17680c907910ffe03e83fb8a2e171c5d443ad95d62ba419e8a668443144c14b41cb8442226c44c81cb11d2219c46c82810741072e20981cb10ca2d8c42e41cb85020eb41d088310972072a1d6c2811052235c14c84b901f60eb2075c5bd01d6206a110c22107f6230a1ddc3bb11fd0fee13d88bd111e104c14288a48443088442b88bb11ba12dc215850107ef173c1facb5f07e722341e488a284430884429842b07d70fac2e78b5f07e3212403e884c87d724ec4af885e875b104c2158b4f13fe173c23583ac87c312dc07d836d16ed088625b822103970a64113828101d6072c2de84f88443088440e43c986d60e4212dc41d04b5067615d87b911ee0ed40ce43638b7a2dd42e184e706461ffa1a2c32301f60dac1e48390844312dc07d832106da2dfc1a2404f8442013a11cc32306d60f842a440a796f608e4053426183da16f45ba80fb06ca0d8c1fa847704c10f962c3845283cb0e9c0f28b0c87c3145c5ea41b389420a1c0f681b30b7a0fc45ad43db8a2e171c5d343d3870606ca1e8caef14da0cf457843cf858a015a1e5cb8f08e10f26111849d09da0fca1c8c0fb08e90cde191893e864303ec5f841138722044a10bc2f10a7506f60de8216859b28fc551810d1505067e0cf8a8e822728944de811314e504f609e832084e709cc54c413d866e270408d89a481ab03540aa409d94162b845358adb15a2000604e8000827729d409e8a52824b04ec0928aa48287050c53b81471491009e01388a90aa222e2032c3d1079e019209dc1250275024e049801705990f1e56d8a0b03ce2b4219cc3c702520ce21e3ca85026627c2092c125025e293c09b8a4c828704f40a18a54827f29ec4fe813f154d0496094812514dd04b65068a6f025a2a921e2c4a101ed026e04d8a9713f22a7452b8001152504ee53c813b14b1026e1e280a30136280a1e2ca97013a27e21c6c4991721076617581d8850710ac5f8427f81a60e3206ec0dd0e1e1ed414187fa84fb09fc13e87b30512215a13fc6fd0dca09fc38743bf8972206a1ddc83d04b221ba1dcca4513b6046455640b18026213440e80b111410ec61d88a2b1382044c53c43b793be079c51943b18762288408789a48763046408689b6875f206412587ee87530aa45df43a387b2208a081c1030b9d099e0ab826702a10e865b084f70b7a2dd457d85ac87370e6c52d41a7836a069a195c32b14750e7620985188727104c2cf8296828305044fb432b82322742139c27314690c9e1f287a8849302a40a84145828a07ae1ce81ea847f0bf411f40e381c6092215fc4eb1761065620c819484a70c9c15f40578866015a104c429080902de0ab8a17016e007a046c09d011a1494104416588160594129421984320cac39183770e510866396873706d61c9a0b6c16d04310846388870706da1c12107c211041e019204fc09b013e265a100c20114f6296c09e8aac812302a40484201872604940958a7083e32acc0f88200873b04d409889ea81bf037c54c414594b62ab40a289fc87130e74286402f805e2a8a11ec98b071208f4511439f855208d41cec50f09162e921cdc9af02322862050c413082a1c7204cc0a101310e5608e811b134d0e4e5288131151d0e461c8810f021a268213ec27d05021ed21c6c9e515450e2e04d809f133109ce08c89cc832306441c6424d885210bc3a340a18146028211ec119137102160428116824f09cc09389f3025a294206fca35021a29f2000c0df0001045635e8114800308f40004039806a00e208bc38b049a045c4d88a1a872326cc08c8a1c871f1b44172c75b05021dc213cc279050e215a15ac3bd0ed5035606a8156853b0a742b6421989522f220c7c219003d063629f888c807300e40c74027856a20244554025830e060c0c64023804a009c011899e856b0efc2ef4033806a00ca097c125025e04c45424033806e00cc4f1403f807e066c032424981ce092211dc2531629026611d89f5013226ea11dc09f01362652117c23b0c0d069617282b5034a0f14167419583ea127c1c8418f8066279a050c09d0142264a08ac93d129e24744a8822f022a)))) (q (q (ReplayFast.packedGroup 6 0x29a2061c0c3118502de05b837106da220a05bc6f51109023e4e789231535002e02e800b000a0aa4038405d80ba002c04783151175023e02e88c30856226443f88a305d6284c451405d80ba002c04783150016001405b810301e21fc2081c167084222e2078c005001602dc5b585c50b46128433f818d112a1454209842b01e102de18a80b681ff1fcc40e824b114102de05b87f2801312dc00440b7913e104c21582070b8a16f42d18afb01fd023e009805d80160c5402e8103016e023c0058005085605ac152851500aa08140cd892f15fa09d41c9408f80160014047816b016d023e22384c30766023a0b5c16702ea05ac3f2410380ba05fc3f982070b7a2bec2e285a30856104c002800b01ff14b43e4851501e3081422b405d800a002c02e831501e2139c07f881311e2242c2508b6b064605ea07fc0ff113503c606188bd01e2145410288fb08520e4a02ec00b000a111c26183b3011e002c18a800b018603c402e87fd0206226a02ec29100ba0fe456e410386462dac2e1844709ce066408140f18ffa1f3c45e82070b7a2bec078418d82ea1fe421087f082eb12845b5867f02e905fe44f80b7816e22520bdc5c310822cea0b5c16b0b9e144c10387f081ff20941918413097e22dc1e987fc816f19fc25087f6811f03fc152808f00aa05ec05b815482eb16f457d881b02d72dcc3e34103904a12fc081416788560c4433f84a10fd9040e3fe8167115d03c629688a4816f040405b82c90475002e0058bc30206002c00282a90a16070c2ba88a3113222fc27583230ff61f3445d88b5104612741de80f08207002c5e180050016040c154850b03860bcc1c482350aea09d407a84ab02d605d444a416b82d622e41ff888882d7104c0bf828502d505fe2098323050a20040d9882c82eb225c441849917fa17142d184130f8e224c0fd81e3057d05ae209849909e617145a387c5110e2ed440c410391220aa428581c3110a0bcc2ba8275113e228424c88b10b8a2d1c130400b8206230c08188990016040c0ef888c8213090c1a441038016040c44d87fd0472223a081c00b0206220c1d082870fe1040e0ef867f09421fba005c00b114503ae08d8a448017229400582870fe5002e442889112be173c2898ba710f1002625684b910690016002885700122f0c002800a80572a8c4ea810f1505002e0b588990f9a228c43f82bd066d002600288a3118625f407d8319045a2262002c00500120c54005803100560aac226850b095621444298855108e040c24c81d68057002c0188853102a215442387bf09322ac42e28b47176a2c84428400b850200c400582ab089a142c255802b112e126444a8109112500ae22684ab0556142c01880eb0055042608488b081d70a040758ba70b8a16f45a38b75066e227c081889c80570a0445c82970b7a2dd443e83371141002e140802b112e206c3e3800b10ed00ae0158499050203ac20e81ed0b7a2dd458983370f920d4440e40eb89621264140887b102e21e4458822706c500ae45c84130502139c43e87cb1042228419b81b5085e0a54175857905e2165a004c005062a002442c800904f6226c440802b1149012e2ac893e80130024429881f044e0a6444f836711290026004884b085621341888846801310ac004828101d6104c14084f8801312dc190804b001105ce1c181a6821317145a3810388520ef41d383a502e60b0c123402b86460f6c49f4009850200244528881064603ec15c802b08d60972004c28107c2227c43c8103169d00160048005136a2f0c59084ab0212215c44c87cd111a208c0c688b5087605d45b683f50b1104262ba8293136a12ac5908bc306b20424425828111061f1c0bf81cb10ed04262ba829316422f0c1ac81b104420c8c14080fb02120bb41b5823307d216da0d8c84d050222143e4881d036222720ebcbcb0b1106c60ba83cb06a105fe273882110fa10740eb410985021f1440c888b10ea06d4113849904b5001600480050212230c42b88a3113223744468beb07210426084817f10de21ac431807d0af2145c2af85c704f607d41ff887110e60e5c15d82f710b505fe426884b03be2122084c10902fe226c0098281111e01f428b85c707fa07d43db81b1115d05fe4528109850205fc07d810911060dfc40d4109850203ec1b681090b360a4c14c85790a2e15941fe88190f6210dc176830483630f34112417f910a22441bb8281051a2bc2025c299103900160028857000a012c3f188f511ce24041e480fb0afa2e1410588448097012c46e8899096e22341e485170baa0bbc3e6404b91ba23ac3ef84b707ee0bba002c005009605fc437886b10c621cc13d83fe82ff21340bf885d10d20dc410b82870fd505fe257842107da2182025c04b02fe226c140888f118212c41a287fc82ff0eec025c28100960e840d888db0fa212640da829b02fd06c614084b706da108452f87d480970a0444281b10fb6012c20e88ca800b002400282230f8621bc435886308760dac176807d0af2145c2b285c704f607d44388397130a080c42882c50605088e002884b000a12bc1f54005800a226c140824505aa03ec1b58b1f0f9e03ec5e782230ff90b56140883d0fc20d44253855503ee2d1c0d788fa848b23943ec832301f60914105882e848b155c28b893f119100161408005110610dc1228371077e) (q (ReplayFast.packedGroup 6 0x1e2c2438509009202dc4c6400d801a0e1c1c28026801b121c23f84dd006603cc01a8487070a0e1c23f84d907560ed40d5856b062a0c741318171001a17cc05985ef0bd617a425d80fd058a0ba402b40378e0e1c24368870503fa1c0a01ac033090e10041c2838708fe2aec26c84dd075601241da81ab01e615ac18a831d04c61e2c0b8800d00ba052c11786850d222d9434e4033891e038415d84e2805f02b41f14027804e0f5a015c989047900a621183c0804b04fc099812913e5008e52a89ab021e293200ec60104ee1812003c0070055005e03f877a802b0c1c026805905c20032000c00b000200541838017009900660f981a500b1005e0668346802b093c0004007800e166453d4007822204744dc40018016000400b803d019a001c0d484e0800f000400a82910392073c0e281cd04ea002c00e83a909e2005c1ae80cd019e00f400c823d077209a40808007029200dc18a83170046002c19a81a906260cc41848ba1007e083c0c3816d01d205940c782bb004a13fc11887f50ff6009c0ca4025808628b45218a47071604e200ac01706ba026c2a38001002e0d7404d80ab003a005400c800b075213c408a819f04e200dc245849300d20c54186834a803b002c00b80cf06ba0a3408182cd00da00ba00bc001001600742c68017051a0a441d48267039a0ee4016823d01de00dc5f7819a802f002c2c6801d002e000401984f10752006404d8029034202ac00a80dd00c607440db8035006e113c5a48051178206fc05e82710916009201ac0eb155900ce00e81030053026c2a382cc803b005c000800b066a038c2b98485090e132c1a680af08c20b7c1cc830d00d20c3c145815102ae010c4aa80ef043a0a940818af315de2a8c5718197013e04e200bc00b000215cc242848709960d3418d831501060b3c03a8017003605440ab826b0215006601980c5005a0204571401583762c9a000c00b0ab6000400a80ef00162e341468291003200a40a4801d04e6150401680450212164c0f489fd0232266200ec01d051900a6000800b051a0ea45c682910032099c01483b9005a00dc187834c805b0cac54f402980020a3400a801d8202078200ac00b0ab6002c0008b8d051a0a4400c8123002a08f40f080ad00d6019c18f851500390056014800b00022e34146829100320ea418a8015076200dc0894015814a05541528425019a00f40f0831d04da0054192806f00c900a60058001051a099c0a982a5033500661ae857304ce121c265801912aa066c1a6806100b6145415b8a11063d00661ae8573091616c403c40018016156c01680190002026c2a3802880672a7c08d8a3a8053002c01683a90032000404d8013024609bc0df80df059a067c06e817f038206ec5d68109032609c424584930456010407f803706e20b2c0c28025029e023408d83b6804b054403581608003002c19a812306ba15cc2658029020225541a6806100be016c06d832f03c20c7c1ef8515061e00941458047008602640198035011604740d88000805309bc03c4019801600b41d48087020200640f083150111006601680870202002c1d4833506ba15cc4aa848b09960d34030805f00b6036c19781e1062a006416781b300522bf404a40298302048c152826b029a077404c809d0002094c0b7803707ba00a454d8025036200d2043c00b005a0ea41378079059a067c047817e80f30d740cd8150805b002c2ad800b010e028c1ae857302d2255405a84c90996017c065810b005a060403c8179055d021e043810300160b341ae857302a605442648bb901520d741a682df063d021e043810d06ba028a086c08706ba040c16640878016021c0be8152810f002c0be800b17ae054404382930ae612ac0098bb9033202c41768371061503162e58a9e8147151c04d406387ae2434031402d805a285c2bb8157069a063418782df034d026e01783951386047c516408b9386276409c89dc80cf0c9416f82e3069611ec2a14045808a0312023c183030a017c1ab40338066026c02382d702ea2aaa00ec177064a070411e81c703a60754056801d0696068c184401d847a07840338015015a037c00e832508f6132c1998185053e064417e808d014605640ae83b70a620434290808b13e502364fe808d1529068e495894d021a254a0cdc573069a132c0d1417d862a05a61a6802d033501be0b4817c80cb10940e981e1035a005c22c8065078201ba0b4c169030906de0558b028367040c06e81bb03b9023e18a80368113093c09e8037011e2bdc04440e7895a12e4073417f82fe046c58c408981122a6a037c177066611f403741b185b60b5c57341a789960b3a0bac2db05b22aa205ec32d045602f20b0c01f04ae0b1a084c7bd06be1f2a062c1b7018a076a073c4b5107d039607f8013021205d201bc03701fd038e1ae8306806f05d41b88012806b0574299851b006e00d45308a6514c6133c1ad40c5973605840fc401d81c6039c0724019803a006416780610189066e2b984cb069e0b3c0308954833321244458259103103960728a9c81d30bec0ed40e581ca03a4514400180022b620c6c0cb04be033c085408981122892000cadf14d228240008ace82ff28740888a2482f70c944b5851082eb0ebc445416b95da0cfc535416794221eea046c1e70119040e13c87e905021fea078c33b0682) (ReplayFast.packedGroup 6 0x8340a240498056008c46888fd009223fc00cc015062e0062024c41d0932082455888fb0b8a14dc2af85a311ca105c3cb821f033a2d72015c02b008f008c383402b804601743b4805d008a151c10d814500e6041405a802b01de026a022c045040100fe01188a480570ee4015839a806b02a4563402b828e1502013c03500b2034c024402380461c3c0118027063a0c5401580150e22032c01f837101b61c4a01fc325013900ae0628710804f00fc0118711021e025418983170a6e005406f802700b61c3424c84f30b7a2bec3858499008e0434149802b0dd1009e073802700ca1c6200ac04d0ab606ac00a4019860e01341ae8018807f008c38887010422009a015c0550a2a2fbc066803e804700040158023020e230c030897d05622a1a030c0f901f61d82006c00d1789015e006822880a700341f1404b801a15a2021c00d14210106006845a805f0034206402b800200ac01180410086015c192804b063a1dc400684f106ea02cc221802f06ea03e45478aad07722b1c4c481ea8097012c3d387a90f1202241b8805280af1dc446e80a70a2e175405e40438056008c25380bb008607dc035877080870104011802b0176018405d80e905ce130c18f854f01522f940a240418056008c18a804100860c9429b805306ea1dc2029c103008621fc02587a70f520c9c20a8300809703e404180531175010e03080f90106020445d4041862a00ac01180bb00c20dd41898317094e03a4261854f09b2056c02c8547077100ae4618023800201040118107056200ac17287630e9e1d6c20e822701f60f0c14c825d08d2012a015c0f906ea0a745424023820e0ac43b98025014a00ac011404180d2015c02080b70ec62d943b2404180d2015c27884a70222010c18e81f700820da42a987670ed61d9403e843105e901060068111094e07dc1aa84cd06ea024c04585470b3a086c03d8ac70a2e1754151804101560a1c0b380dc808300341488b411422010409640698026015c088806880af0c540618043016e015c1928bdd0ec61dbc3b682090ed5015e05b876d021201d2021c0bb00de01e40218056818701a400980bb801a13c4253855b01760c1a034c0c31102107403484f8812703e41ba809282230c1c02689890031024e01a808b00b22a3453c89b70a2e0cbc069811d0b8e2a24527812703ea0acc0498a8a821f1c2c2838702821b104c5fe85c50b7a2d1c2d18afb02c62dcc0f286fa82171d9c3a7873f035e1daa07ec0fd0f0902de07c8375016e0ca41a98820821310843b3407981f201e2081c42b0862242207bc7050e0e1b441b7870114fe1c3204ac413083a1c62032cb790b9e144c5fe8499012a1cca013c0270e15016e02d837500c9016e02d86dc819f126407b40c5819e1c540ef87128147144c5af80c501461264558406580ca1cc202dc6d90dc2016c36f4085851e0212064c79f01921d8207ec7830f0e1dfc046875281e71e343ab87990f3602343ce40c98f2a1e2406487a481c303843a040eb97fa2ac43bc406d8ef61d7c3ce83370f25018603087a680af0da402b87a70f3601b440f405780ae0182074c8a300d722d4411889901f210c403540a18142233a03fc83b1062082403f4037876a00da071c0f9166e21b2070c7490e8a29fc3a140df8e1a1bf412c86f681b70c54067c70716ca1c0a04ec70109322ac42de8afb03122e0404e40a381461c5a065c71b0e662d9439240c58e361ccc4b3872a81831074150838c817b0e8c44640b786ea02da059c0f9117e12b405983730a2e175415187cc816f12b424c8595086902ce47188c70fae03e41758b970545005e3c98017067a26a2057c73b05121dc2056c0b50279029e07c80a6815709fc09e40a786ca166c17588cc81471c7c2108714814310743cd88b9093212b455885bd15f62fb447080a106f623a41928bdd11f22ebc5b840a197461e6a04fc09f06de225204fc89514fe21ea04ec2410e05019639984990db203dc37c405b89322ff42de8afb0b860284371806516c6058c19286d517ba016a04ac71b004e1ce2047c0c704362962046c49917fa170c2c184e708520ef405381fa809f12645fe85bd16ea03e4076887709322ff42de8b7501f203b42e182091036224c2858293009e1fc2045c0f901da0dcc1b282eb118902263be82eb0856132c5ee834b0f120b0c1b88bd30311014e1ba8bf30ba6173c2d18b5f06e60d941f382eb118e2f7402988d2810f10bc20a83bd07ca2ed2041c90f11aa0dd417583650a2e17541a9884281030dd41418bf3119a173c17585d680ff20ac5ee883880f30dd41ce40758ef61eac0ec879280c31eb42158060808b034c022406f903e01b41b683750f2101b63b6844910f501ae150821280d316f45ba87731136229417c888080cb1b6436986e10dae1b8c1b6802680c71dd43ae893f0f19015e14b80570b7a2bec5bc81b909721d52030c79f0f2a0c443be405b8d9e2fe436d4059806a0ec202bc2970b7a2bec10a83531035014609d812b0262292a011c125028604bc09b80228093293c4d6810f14b1011e0b18b6f0b2220fa012c025008e01240a08a76809304ac09a89ee808f0ce45524045806a08f2021c771050e1d32020c2a10f7900d6052812701ae157406c4015802a156a019c335047d009e5a88b7908ca0bac23780c106c10036200800d062a))) (q (q (ReplayFast.packedGroup 5 0x761da87650ece1dac2a983ce802f262406c8333022e006c2b382c104ca108c017400d812e03d42ce8a0700f6086c5a0826b030a010401c81dd001a00bc04c840f084600a419980bf028a02bc00e8033007e005c3ce403f893207b42e3852f02422b4c5798aef07a22b740c58138802f1e8c3c38793002e0952019c3c701c1004e4c78097164211e40098389004e0084093857301e603f4019804700f900864c480d701a2019c2c7401388f2263c59080f5041a00fc0098bbf01e603f417680330042011e2bc8b47021500ce3ba879300661e42009c0270ae6004a01fc98f012e11e402640278992004a001c23717ca035c05c84e1000607fa011c009001e0d6423c87e7068e0b7200fc0d7024e03cc07e82ed003e126407585bd16ea01f4031875d0e861dd4239853a803f139c45c8413004500560a28770801f002403889bf00620c541898013114601c414989bf08962c8400a800f054e041c0228770801f1dc445d800f119a23bc3ee8087106d003e1b780450a8e16745038b41001e02b400f40158f52210c47980c706de0054013401385262c8400988a1113e224444e8209011a209a009cb21007e041c023801300961e443c782090ee9004e009876b0eda0126104808d0ea1011e022876e807f2c844c7803f0092012c02387908097013c04f4049807e004c3b680478932104c1268bfd0b8a168c15a84528027013c1b7881f002a004a01fc76f112e22e420980f901da145c2e38aff0ff100ce104878e80570dbc54740238f4601b43a4875f070615e40da824d0b2d002601180091145005606385470436023c4d68a6f023a2d04535400980461c1c00080090056008c18e8315002a00ac011803f062a012200ac0150e2e1cdc39187330db210742568499165e2fb2016c1bd00810026023802b062a008c004805d0e521cdc3918219096e10dc0518b7c80130c5400487170e6e1ccc10c86f901821b62004c31500122f943b48045006a0512004c315001200b4019888506fa03fc57240338f1a1e743c080330b7100b647f83790b71004e063802680130c5418e845d08b2004c004802d09e202c2016c05300b203d402580e5020a02d40164059808a1da2023c02b062a008c25381f7008e016439487170e460fbc3974059862a129c0fb804700ba01263f98879103a1da4442860b05fe0f62023c73711da239440288d111f6017401982e90c1610cc16285608057011c024802b0046006402c800100b61da202cc3250a6e016202dc47900aa08044c4806705a208f202cc0010142000417e833500b60164067883b078a200a02dc79d0eee08243cc405980fe209a02ac035009b) (ReplayFast.packedGroup 4 0x1bac376808d0dcd000e009800700122c84277898f00060c745eb843f136a0c5423d8489012e005c4c480d701b2017c00d8567005a0ccc014801d806e118a00bc1270da1000e0038009131e1ba459080150012001c0098b210da2080427784c10032000a009c107000e00244c7809100262f5c10d81450da1005638786f70e121c2c1c0870c8027001c3688009000e004c4c7809116420c5401889bf0436051437086db0dba1b7c02486d6801f0eb4078816a801b13042824007801e00242778007001a0c7418d8bd7087e26d42ba805308f6122400a8017055a00743b880e3024e01dc021828f04fa014454040178aea10fc59084ef131e005c04b81270f3e1d2c3d287890eb207bc3ca4015806a086c00a400d803e2c8423c800d00422ad402280c8804300843cf87a70efa1d2c3b087a505ca0d0c20a81728043025c1568024801b2c844c78097001a1dc200fc771002711e402a400d824e262401080d708f605ea003c00f0012008c006810709de004c18e843f00a60a34003401d820e262406c80850ace010a009c4790026025c2df81071642007a009cab3004e1412006c00f0012263c04b8023164213bc009831d06362f5c21f89b50aea0b4c029847b091212ac0068017024e1da404b8127003a1d941b58766803b1dbc00e824f0b71)) (q (ReplayFast.packedGroup 3 0x1f9c1da86e90dee1bf45fa8708801f0004001400b978600c44df800b0e1a005400f400d97860aa41d4839f00e215d408087a108f20352003c0150dd1000e00480070026000c00686d1136a15d4156848908f60c54590831b17ae0b4c2778705001e262406c801b087e2c8419985670582108c0f8801c801f049c03b8043051e09f40074017870610cc0da841d05d209440d7400d8006004c00380091642003400b86e10db61b7436f82090da5005e00b800d004216fc23c80d6804326fc38280f70e6a1bfc59b802a802f2c8400b82010dc20e3c36d86dd0dbe2ea4214841309a9005e0188abd012e005a00fc6f10dde) (ReplayFast.packedGroup 2 0x180010bf6048c01d803d0022049a000c0010bcd000e0048b2100062f0c006800717ae0c5400286e90e1e139c37b87030dfa1c2438080170e09001e004800317862c84007800700320024001800f1642003400584790026130427784a70fce0b7402b824902bd004e5e180f51642)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15118 : (runProg 6 (evenMask 217) (s15118,get4 s15118 0) p15118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h91 h96 h104 h106 h110 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u126 := (R u112 (R u110 (R u106 Z2386 106) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2494 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15118 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5370 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1180,(R (R Z6970 u64 64) u128 128),Z1180,Z1180⟩,(R u117 Z2742 117),Z4097⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1510,(R Z7359 u111 111),Z1510,Z1510⟩,(R u121 Z2933 121),(R Z4470 u102 102)⟩,⟨⟨Z639,(R (R Z5837 u109 109) u126 126),Z639,Z639⟩,Z1995,(R Z3232 u64 64),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102)⟩,⟨⟨(R Z967 u91 91),(R (R Z6626 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3763,(R Z5004 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5440 u32 32) u91 91) u96 96),Z35,Z35⟩,⟨(R u57 Z1239 57),(R Z7065 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2763 53),(R Z4182 u126 126)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1572,(R (R Z7450 u80 80) u111 111),Z1572,Z1572⟩,(R u57 Z2953 57),Z4606⟩,⟨⟨(R Z675 u46 46),Z6118,(R Z675 u46 46),(R Z675 u46 46)⟩,Z2083,Z3382,(R Z4850 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z6737,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2613,Z3828,(R Z5035 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5505 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1364,(R (R Z7144 u64 64) u128 128),Z1364,Z1364⟩,(R u117 Z2835 117),(R Z4303 u90 90)⟩,⟨⟨Z446,(R (R Z5651 u32 32) u96 96),Z446,Z446⟩,⟨(R Z1761 u102 102),Z7567,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z3026 121),Z4694⟩,⟨⟨Z720,Z6242,Z720,Z720⟩,Z2207,Z3538,(R Z4925 u102 102)⟩,⟨⟨Z1076,(R (R Z6790 u80 80) u111 111),Z1076,Z1076⟩,Z2690,Z3875,Z5224⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5539,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1472,Z7216,Z1472,Z1472⟩,(R u104 Z2904 104),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩,⟨⟨(R u4 Z555 4),(R Z5728 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),(R Z7694 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3103 u108 108) u128 128),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u65 Z840 65),Z6410,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2316 u46 46),Z3680,(R Z4977 u126 126)⟩,⟨⟨Z1128,(R Z6902 u80 80),Z1128,Z1128⟩,Z2718,(R (R Z3988 u78 78) u90 90),(R Z5291 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5404 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u32 32),(R Z6996 u108 108),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u117 Z2750 117),Z4118⟩,⟨⟨Z302,(R (R Z5604 u32 32) u96 96),Z302,Z302⟩,⟨Z1520,(R Z7374 u111 111),Z1520,Z1520⟩,(R u121 Z2937 121),(R Z4490 u102 102)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5864 u126 126),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u104 Z2004 104),(R (R Z3258 u111 111) u128 128),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z973 4),(R (R Z6678 u108 108) u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 (R u117 Z2550 117) 121),Z3786,(R Z5010 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5455 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z7077 u80 80) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2807 53),Z4220⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5639 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1595,(R (R Z7463 u80 80) u108 108),Z1595,Z1595⟩,(R u121 (R u106 Z2980 106) 121),Z4618⟩,⟨⟨Z708,(R (R Z6166 u64 64) u128 128),Z708,Z708⟩,(R u121 (R u106 Z2119 106) 121),Z3425,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R u68 Z1015 68),Z6754,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2639,Z3835,(R Z5054 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5510 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1397,(R Z7173 u80 80),Z1397,Z1397⟩,(R u117 Z2845 117),(R Z4326 u91 91)⟩,⟨⟨Z514,(R Z5662 u102 102),Z514,Z514⟩,⟨Z1803,Z7580,Z1803,Z1803⟩,(R u121 Z3037 121),Z4708⟩,⟨⟨Z742,Z6258,Z742,Z742⟩,Z2235,Z3550,Z4934⟩,⟨⟨Z1113,Z6798,Z1113,Z1113⟩,Z2699,Z3879,(R (R (R Z5239 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5556,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1479,(R Z7252 u108 108),Z1479,Z1479⟩,(R u57 Z2917 57),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u4 Z563 4),(R Z5792 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1874 53),(R Z7749 u108 108),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨Z882,Z6454,Z882,Z882⟩,Z2321,Z3719,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩,⟨⟨Z1137,(R Z6914 u111 111),Z1137,Z1137⟩,(R u53 Z2725 53),(R (R Z4004 u78 78) u102 102),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5412 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1211,(R (R Z7021 u64 64) u128 128),Z1211,Z1211⟩,(R u53 Z2754 53),(R Z4130 u91 91)⟩,⟨⟨Z328,(R (R (R Z5617 u32 32) u96 96) u109 109),Z328,Z328⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R Z7410 u64 64) u80 80) u128 128),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u121 Z2943 121),Z4520⟩,⟨⟨Z655,Z5915,Z655,Z655⟩,(R Z2029 u111 111),(R Z3263 u111 111),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z6710 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2581,Z3797,Z5025⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5473 u91 91) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1302,Z7098,Z1302,Z1302⟩,(R u53 Z2817 53),Z4242⟩,⟨⟨(R u1 Z389 1),(R (R Z5643 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7490,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z3002 57),(R Z4638 u109 109)⟩,⟨⟨Z712,Z6182,Z712,Z712⟩,(R u106 Z2182 106),Z3469,(R (R Z4879 u78 78) u109 109)⟩,⟨⟨(R u53 Z1027 53),(R Z6764 u80 80),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2661,Z3854,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5516 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z7187 u64 64) u128 128),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,Z2859,(R Z4350 u91 91)⟩,⟨⟨(R Z540 u91 91),(R (R Z5686 u102 102) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1815,(R Z7594 u111 111),Z1815,Z1815⟩,(R Z3073 u64 64),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z6310 u80 80),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,(R Z2239 u108 108),Z3591,(R (R Z4954 u91 91) u102 102)⟩,⟨⟨Z1118,(R (R Z6838 u64 64) u128 128),Z1118,Z1118⟩,Z2705,Z3883,Z5259⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5576,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1498,(R (R (R Z7291 u64 64) u111 111) u128 128),Z1498,Z1498⟩,(R u57 Z2922 57),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u68 Z580 68),Z5813,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R Z914 u90 90),Z6498,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2415,Z3729,(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨⟨Z1157,(R Z6929 u111 111),Z1157,Z1157⟩,(R u53 Z2731 53),(R (R Z4018 u78 78) u109 109),(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1230 u96 96),(R (R Z7052 u64 64) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u53 Z2758 53),Z4154⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1566,(R (R (R Z7433 u64 64) u80 80) u128 128),Z1566,Z1566⟩,(R u57 Z2947 57),(R Z4548 u126 126)⟩,⟨⟨Z663,(R (R Z6100 u64 64) u128 128),Z663,Z663⟩,(R u104 Z2066 104),Z3341,(R (R Z4845 u78 78) u102 102)⟩,⟨⟨(R u68 Z999 68),(R (R Z6730 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2608,Z3809,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5483 u91 91) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1343,(R Z7123 u108 108),Z1343,Z1343⟩,(R u53 Z2821 53),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u65 Z427 65),(R (R Z5647 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1706,(R (R Z7521 u64 64) u128 128),Z1706,Z1706⟩,(R u57 Z3012 57),Z4678⟩,⟨⟨Z716,(R Z6222 u111 111),Z716,Z716⟩,Z2193,Z3501,(R Z4902 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6778 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2668,Z3861,(R Z5171 u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5520 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1447,(R (R Z7199 u80 80) u111 111),Z1447,Z1447⟩,(R u104 Z2891 104),(R Z4368 u91 91)⟩,⟨⟨(R Z545 u91 91),Z5721,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1834 4),(R Z7647 u108 108),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z3099 u108 108) u128 128),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z760,Z6362,Z760,Z760⟩,(R Z2266 u42 42),Z3596,(R (R Z4964 u91 91) u126 126)⟩,⟨⟨Z1124,(R (R (R Z6877 u64 64) u108 108) u128 128),Z1124,Z1124⟩,Z2714,(R Z3911 u90 90),Z5267⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1506,(R (R Z7304 u80 80) u111 111),Z1506,Z1506⟩,(R u57 Z2929 57),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z603,(R Z5828 u109 109),Z603,Z603⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z7852 u64 64) u111 111) u128 128),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z940,(R Z6550 u108 108),Z940,Z940⟩,Z2419,Z3738,(R Z4998 u102 102)⟩,⟨⟨Z1176,(R (R Z6941 u80 80) u108 108),Z1176,Z1176⟩,(R u117 Z2737 117),(R (R Z4070 u32 32) u96 96),(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5394 u90 90) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1181,(R Z6977 u108 108),Z1181,Z1181⟩,(R u117 Z2743 117),Z4110⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5599 u32 32) u96 96),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1517,(R (R Z7361 u64 64) u128 128),Z1517,Z1517⟩,(R u121 Z2934 121),(R Z4478 u102 102)⟩,⟨⟨(R Z646 u78 78),Z5856,(R Z646 u78 78),(R Z646 u78 78)⟩,(R Z1998 u40 40),(R Z3233 u64 64),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z968 u91 91),(R Z6634 u108 108),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3778,Z5007⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z7067 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u117 Z2780 117),(R Z4190 u90 90)⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1573,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1573,Z1573⟩,(R u57 Z2955 57),Z4610⟩,⟨⟨Z705,Z6126,Z705,Z705⟩,(R u57 Z2095 57),Z3385,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R u68 Z1010 68),Z6738,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2623,Z3829,Z5048⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5506 u91 91) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1365,(R (R (R Z7166 u64 64) u108 108) u128 128),Z1365,Z1365⟩,(R u117 Z2836 117),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z452,(R (R (R Z5652 u32 32) u96 96) u126 126),Z452,Z452⟩,⟨Z1765,Z7576,Z1765,Z1765⟩,(R u121 Z3027 121),Z4698⟩,⟨⟨Z721,Z6246,Z721,Z721⟩,Z2210,Z3540,Z4928⟩,⟨⟨Z1101,(R (R (R Z6792 u64 64) u80 80) u128 128),Z1101,Z1101⟩,Z2693,Z3876,Z5234⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5541,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1473,(R Z7222 u108 108),Z1473,Z1473⟩,(R Z2907 u128 128),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u4 Z557 4),(R (R Z5730 u109 109) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z7696 u64 64) u128 128),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R (R Z3104 u108 108) u128 128),(R Z4750 u78 78)⟩,⟨⟨(R u65 Z851 65),Z6422,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2318 u46 46),Z3683,(R (R (R Z4979 u32 32) u96 96) u102 102)⟩,⟨⟨Z1130,Z6904,Z1130,Z1130⟩,(R u53 Z2721 53),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z5312 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5405 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1207 u32 32),(R Z6998 u111 111),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u117 Z2751 117),Z4120⟩,⟨⟨Z303,(R (R Z5605 u32 32) u96 96),Z303,Z303⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z7380 u111 111),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R u121 Z2938 121),(R Z4494 u102 102)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5865,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u104 Z2007 104),(R Z3259 u128 128),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z6688 u64 64) u108 108) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 (R u117 Z2551 117) 121),Z3787,Z5011⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5456 u91 91) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z7079 u80 80) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2808 53),(R Z4222 u109 109)⟩,⟨⟨(R u68 Z372 68),(R (R Z5640 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1599,(R Z7466 u80 80),Z1599,Z1599⟩,Z2999,Z4620⟩,⟨⟨Z709,(R (R Z6168 u64 64) u128 128),Z709,Z709⟩,(R u121 Z2123 121),Z3427,(R Z4873 u78 78)⟩,⟨⟨(R u68 Z1016 68),Z6755,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2649,Z3837,Z5055⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5512 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1398,Z7178,Z1398,Z1398⟩,(R u117 Z2846 117),(R Z4334 u91 91)⟩,⟨⟨Z515,(R (R Z5672 u102 102) u109 109),Z515,Z515⟩,⟨Z1808,Z7586,Z1808,Z1808⟩,(R u121 Z3039 121),(R Z4714 u126 126)⟩,⟨⟨Z743,Z6286,Z743,Z743⟩,(R (R Z2236 u108 108) u111 111),Z3566,(R Z4935 u126 126)⟩,⟨⟨Z1114,(R (R Z6805 u64 64) u128 128),Z1114,Z1114⟩,Z2700,Z3880,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5558,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1487,(R Z7254 u111 111),Z1487,Z1487⟩,(R u57 Z2918 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R (R Z5794 u109 109) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1879 53),(R Z7751 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4775 u78 78)⟩,⟨⟨Z887,(R (R Z6492 u64 64) u128 128),Z887,Z887⟩,Z2412,Z3722,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z1141,(R (R Z6916 u64 64) u128 128),Z1141,Z1141⟩,(R u53 Z2726 53),(R Z4008 u78 78),(R Z5331 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5414 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1212,(R (R (R Z7030 u64 64) u108 108) u128 128),Z1212,Z1212⟩,(R u53 Z2755 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z329,(R (R Z5620 u32 32) u96 96),Z329,Z329⟩,⟨Z1553,(R (R Z7418 u80 80) u108 108),Z1553,Z1553⟩,(R u121 Z2944 121),Z4530⟩,⟨⟨Z657,Z6038,Z657,Z657⟩,(R u112 (R u104 Z2061 104) 112),Z3331,(R (R Z4838 u78 78) u102 102)⟩,⟨⟨(R u4 Z987 4),(R Z6716 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2582,Z3801,Z5026⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5476 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1305,(R (R Z7106 u64 64) u128 128),Z1305,Z1305⟩,(R u53 Z2818 53),Z4252⟩,⟨⟨(R u65 Z415 65),(R (R Z5644 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),Z7492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3003 57),(R (R Z4642 u109 109) u126 126)⟩,⟨⟨Z713,Z6194,Z713,Z713⟩,(R (R u106 Z2186 106) u108 108),Z3471,(R (R Z4880 u78 78) u109 109)⟩,⟨⟨(R u53 Z1032 53),Z6768,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2665,Z3858,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5517 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z7192 u80 80),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,(R (R Z2880 u40 40) u64 64),(R Z4354 u91 91)⟩,⟨⟨Z541,(R (R Z5700 u102 102) u126 126),Z541,Z541⟩,⟨Z1816,(R (R Z7596 u64 64) u128 128),Z1816,Z1816⟩,(R Z3074 u64 64),(R (R Z4739 u78 78) u102 102)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z6348 u64 64) u80 80) u128 128),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,(R (R Z2240 u108 108) u111 111),Z3593,(R Z4955 u91 91)⟩,⟨⟨Z1119,(R Z6845 u111 111),Z1119,Z1119⟩,Z2709,Z3884,Z5263⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5585,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1499,(R Z7296 u80 80),Z1499,Z1499⟩,(R u57 Z2926 57),(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z586 68),(R Z5814 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z7768 u64 64) u128 128),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R (R Z3179 u46 46) u64 64),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨Z917,(R (R Z6530 u64 64) u128 128),Z917,Z917⟩,Z2416,Z3733,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z1158,(R (R Z6931 u64 64) u128 128),Z1158,Z1158⟩,(R u53 Z2732 53),(R Z4032 u78 78),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1232 u96 96),(R Z7053 u80 80),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u53 Z2760 53),(R Z4158 u109 109)⟩,⟨⟨(R u4 Z339 4),(R (R Z5624 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1568,(R Z7434 u80 80),Z1568,Z1568⟩,(R u57 Z2948 57),(R Z4590 u109 109)⟩,⟨⟨Z664,Z6106,Z664,Z664⟩,(R u112 (R u104 Z2073 104) 112),Z3353,(R (R Z4846 u78 78) u102 102)⟩,⟨⟨(R u68 Z1002 68),Z6732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2609,Z3823,(R Z5032 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5485 u91 91) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1346,(R (R Z7127 u64 64) u128 128),Z1346,Z1346⟩,(R u53 Z2822 53),(R Z4278 u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R (R Z7530 u64 64) u128 128),Z1712,Z1712⟩,(R u57 Z3013 57),Z4682⟩,⟨⟨Z717,(R (R Z6232 u64 64) u128 128),Z717,Z717⟩,Z2194,Z3503,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R Z6781 u80 80),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2669,Z3866,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5531 u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1469,(R (R (R Z7201 u64 64) u80 80) u128 128),Z1469,Z1469⟩,(R u104 Z2895 104),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z546,Z5722,Z546,Z546⟩,⟨(R u4 Z1838 4),(R Z7649 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3100 u128 128),(R Z4746 u78 78)⟩,⟨⟨(R Z779 u32 32),Z6366,(R Z779 u32 32),(R Z779 u32 32)⟩,(R Z2267 u48 48),Z3620,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z1125,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1125,Z1125⟩,Z2715,(R Z3978 u78 78),(R Z5277 u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1507,(R (R (R Z7306 u64 64) u80 80) u128 128),Z1507,Z1507⟩,(R u121 Z2930 121),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z609,(R Z5831 u109 109),Z609,Z609⟩,(R Z1949 u46 46),(R Z3183 u46 46),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z956,Z6562,Z956,Z956⟩,Z2420,Z3739,(R Z4999 u102 102)⟩,⟨⟨Z1177,(R (R Z6943 u80 80) u111 111),Z1177,Z1177⟩,(R u117 Z2738 117),(R (R Z4072 u32 32) u96 96),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5396 u90 90) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,Z6982,Z1182,Z1182⟩,(R u117 Z2745 117),(R Z4113 u126 126)⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1518,(R Z7367 u111 111),Z1518,Z1518⟩,(R u121 Z2935 121),(R Z4480 u102 102)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5859,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z2001 u40 40),(R Z3234 u64 64),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z969 u91 91),(R Z6642 u111 111),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3780,Z5008⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1245 57),(R Z7071 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u117 Z2783 117),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1593,(R (R Z7458 u80 80) u111 111),Z1593,Z1593⟩,(R u121 Z2974 121),(R Z4614 u126 126)⟩,⟨⟨Z706,Z6130,Z706,Z706⟩,(R u121 (R u106 Z2112 106) 121),Z3388,(R Z4856 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z6745 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2634,Z3830,(R Z5049 u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5508 u91 91) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1394,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1394,Z1394⟩,(R u117 Z2843 117),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5654 u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1782,Z7578,Z1782,Z1782⟩,(R u121 Z3028 121),(R Z4702 u126 126)⟩,⟨⟨Z723,Z6250,Z723,Z723⟩,Z2215,Z3545,(R Z4929 u109 109)⟩,⟨⟨Z1104,Z6795,Z1104,Z1104⟩,Z2694,Z3877,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5551 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1475,Z7225,Z1475,Z1475⟩,(R u57 Z2914 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u4 Z560 4),(R Z5731 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3105,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨Z859,(R Z6430 u108 108),Z859,Z859⟩,(R Z2319 u46 46),Z3684,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z1134,Z6907,Z1134,Z1134⟩,(R u53 Z2722 53),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z5318 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5408 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1208 u32 32),(R Z7006 u111 111),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u117 Z2752 117),Z4122⟩,⟨⟨Z306,(R (R (R Z5606 u32 32) u96 96) u126 126),Z306,Z306⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z7389 u108 108) u111 111),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u121 Z2940 121),(R Z4502 u102 102)⟩,⟨⟨Z653,Z5867,Z653,Z653⟩,(R u104 Z2009 104),(R (R Z3260 u111 111) u128 128),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2560,Z3789,(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5461 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1299,(R (R (R Z7081 u64 64) u80 80) u128 128),Z1299,Z1299⟩,(R u53 Z2809 53),Z4230⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R (R Z7487 u64 64) u80 80) u111 111) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u57 Z3000 57),(R Z4626 u109 109)⟩,⟨⟨Z710,Z6170,Z710,Z710⟩,(R u121 Z2125 121),Z3428,(R Z4875 u78 78)⟩,⟨⟨Z1018,(R Z6761 u111 111),Z1018,Z1018⟩,Z2659,Z3839,(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z7179,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,(R u117 Z2847 117),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z526,(R (R Z5678 u102 102) u126 126),Z526,Z526⟩,⟨Z1813,(R (R Z7587 u64 64) u128 128),Z1813,Z1813⟩,Z3052,(R Z4722 u126 126)⟩,⟨⟨Z745,(R (R Z6292 u64 64) u128 128),Z745,Z745⟩,(R (R Z2237 u108 108) u111 111),Z3575,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨Z1116,(R (R Z6828 u64 64) u128 128),Z1116,Z1116⟩,Z2703,Z3881,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5564 u109 109) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1495,(R (R Z7256 u64 64) u128 128),Z1495,Z1495⟩,(R u57 Z2920 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),(R Z5795 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1885 53),(R (R Z7760 u108 108) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4779 u78 78)⟩,⟨⟨Z903,Z6493,Z903,Z903⟩,Z2413,Z3725,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1154,(R Z6917 u80 80),Z1154,Z1154⟩,(R u53 Z2728 53),(R Z4014 u78 78),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1221,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1221,Z1221⟩,(R u53 Z2756 53),(R Z4142 u102 102)⟩,⟨⟨Z330,(R (R Z5621 u32 32) u96 96),Z330,Z330⟩,⟨Z1564,(R (R (R Z7422 u64 64) u80 80) u128 128),Z1564,Z1564⟩,(R u121 Z2945 121),Z4538⟩,⟨⟨Z658,Z6062,Z658,Z658⟩,(R u112 (R u104 Z2064 104) 112),Z3335,(R (R Z4840 u78 78) u102 102)⟩,⟨⟨(R u4 Z989 4),Z6719,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2585,Z3803,(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5478 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1310,(R (R Z7117 u64 64) u128 128),Z1310,Z1310⟩,(R u53 Z2819 53),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R (R Z7500 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3010 57),(R (R Z4644 u109 109) u126 126)⟩,⟨⟨Z714,Z6206,Z714,Z714⟩,Z2189,Z3472,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨(R u53 Z1038 53),Z6769,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2666,Z3859,(R (R (R Z5125 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5518 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7193 u80 80),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R Z2881 u64 64),(R Z4358 u91 91)⟩,⟨⟨(R Z543 u91 91),(R (R Z5705 u102 102) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1827 4),Z7641,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z3075 u64 64),(R Z4740 u78 78)⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z6350,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,(R Z2241 u111 111),Z3594,(R Z4957 u91 91)⟩,⟨⟨Z1122,(R (R Z6847 u64 64) u128 128),Z1122,Z1122⟩,Z2710,Z3885,Z5265⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1500,(R Z7297 u80 80),Z1500,Z1500⟩,(R u57 Z2927 57),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z599,(R Z5816 u126 126),Z599,Z599⟩,⟨Z1931,(R (R Z7817 u64 64) u128 128),Z1931,Z1931⟩,(R Z3180 u64 64),(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨Z935,Z6534,Z935,Z935⟩,Z2417,Z3735,(R Z4993 u102 102)⟩,⟨⟨Z1160,(R Z6934 u80 80),Z1160,Z1160⟩,(R u53 Z2735 53),(R Z4038 u78 78),(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1233 u96 96),Z7057,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u53 Z2761 53),Z4166⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1569,(R (R Z7439 u80 80) u108 108),Z1569,Z1569⟩,(R u57 Z2950 57),(R Z4592 u109 109)⟩,⟨⟨Z666,(R Z6110 u80 80),Z666,Z666⟩,(R u112 (R u104 Z2076 104) 112),Z3355,(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z6733 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2610,Z3826,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5487 u91 91) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1349,(R Z7134 u111 111),Z1349,Z1349⟩,(R u117 Z2833 117),(R Z4290 u90 90)⟩,⟨⟨Z436,(R (R Z5649 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1736 u42 42),(R (R Z7538 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z3014 57),Z4683⟩,⟨⟨Z718,(R Z6234 u80 80),Z718,Z718⟩,Z2196,Z3505,Z4918⟩,⟨⟨(R u117 Z1064 117),(R Z6782 u80 80),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2671,Z3873,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5533,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1470,Z7202,Z1470,Z1470⟩,(R u104 Z2897 104),Z4386⟩,⟨⟨(R u4 Z548 4),(R Z5723 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1848 68),(R (R Z7651 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3101 u108 108) u128 128),(R Z4747 u78 78)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z6398 u64 64) u128 128),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,(R (R Z2268 u42 42) u48 48),Z3637,Z4970⟩,⟨⟨Z1126,(R (R Z6883 u64 64) u128 128),Z1126,Z1126⟩,Z2716,(R Z3982 u78 78),(R Z5283 u126 126)⟩⟩,⟨⟨⟨Z243,(R (R (R Z5595 u32 32) u96 96) u102 102),Z243,Z243⟩,⟨Z1508,(R (R Z7342 u64 64) u128 128),Z1508,Z1508⟩,(R u121 Z2931 121),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z615,(R Z5834 u109 109),Z615,Z615⟩,Z1977,Z3211,(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z964 u91 91),(R (R Z6568 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2421,Z3741,(R (R Z5000 u102 102) u126 126)⟩,⟨⟨Z1178,(R (R (R Z6945 u64 64) u80 80) u128 128),Z1178,Z1178⟩,(R u117 Z2740 117),Z4086,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5403 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R (R Z6991 u64 64) u128 128),Z1186,Z1186⟩,(R u117 Z2748 117),(R Z4116 u126 126)⟩,⟨⟨Z281,(R (R Z5603 u32 32) u96 96),Z281,Z281⟩,⟨Z1519,(R (R Z7369 u64 64) u128 128),Z1519,Z1519⟩,(R u121 Z2936 121),(R (R Z4482 u102 102) u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5861,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2003,Z3237,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109)⟩,⟨⟨Z970,(R (R Z6652 u64 64) u128 128),Z970,Z970⟩,(R u121 (R u117 Z2544 117) 121),Z3784,Z5009⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1248 57),(R Z7072 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u117 Z2786 117),Z4218⟩,⟨⟨(R u68 Z366 68),(R (R Z5638 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1594,(R (R (R Z7460 u64 64) u80 80) u128 128),Z1594,Z1594⟩,(R u121 (R u106 Z2975 106) 121),(R Z4616 u126 126)⟩,⟨⟨Z707,Z6134,Z707,Z707⟩,(R u121 (R u106 Z2117 106) 121),Z3422,(R Z4858 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2635,Z3833,(R Z5052 u126 126)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1396,(R (R Z7172 u64 64) u128 128),Z1396,Z1396⟩,(R u117 Z2844 117),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z512,(R (R Z5661 u102 102) u126 126),Z512,Z512⟩,⟨Z1802,Z7579,Z1802,Z1802⟩,(R u121 Z3036 121),(R Z4704 u126 126)⟩,⟨⟨Z724,Z6254,Z724,Z724⟩,Z2230,Z3548,Z4932⟩,⟨⟨Z1110,Z6796,Z1110,Z1110⟩,Z2697,Z3878,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z5555,Z175,Z175⟩,⟨Z1476,Z7250,Z1476,Z1476⟩,(R u57 Z2916 57),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨(R u4 Z561 4),(R Z5752 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7746,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨Z864,(R (R Z6448 u64 64) u128 128),Z864,Z864⟩,(R Z2320 u46 46),Z3686,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1135,Z6910,Z1135,Z1135⟩,(R u53 Z2724 53),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R (R Z5325 u90 90) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5409 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1209,(R (R Z7015 u64 64) u128 128),Z1209,Z1209⟩,Z2753,(R Z4126 u90 90)⟩,⟨⟨Z327,(R (R Z5607 u32 32) u96 96),Z327,Z327⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u121 Z2942 121),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨Z654,(R Z5872 u126 126),Z654,Z654⟩,(R u104 Z2010 104),(R (R Z3261 u111 111) u128 128),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2576,Z3791,Z5024⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5463 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1300,(R (R Z7094 u64 64) u128 128),Z1300,Z1300⟩,(R u53 Z2810 53),Z4238⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z5642 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z7488 u64 64) u80 80) u128 128),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u57 Z3001 57),(R Z4634 u109 109)⟩,⟨⟨Z711,Z6178,Z711,Z711⟩,(R u110 (R u106 Z2180 106) 110),Z3456,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨Z1023,(R (R Z6763 u64 64) u128 128),Z1023,Z1023⟩,Z2660,Z3841,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5515 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z7185 u111 111),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,(R u117 Z2848 117),(R Z4346 u91 91)⟩,⟨⟨Z532,(R (R Z5683 u102 102) u109 109),Z532,Z532⟩,⟨Z1814,(R Z7592 u108 108),Z1814,Z1814⟩,Z3072,(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z748,(R Z6306 u80 80),Z748,Z748⟩,(R (R Z2238 u108 108) u111 111),Z3589,(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨Z1117,Z6829,Z1117,Z1117⟩,Z2704,Z3882,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5565 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1497,(R Z7262 u111 111),Z1497,Z1497⟩,(R u57 Z2921 57),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u68 Z574 68),(R Z5809 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z7762 u64 64) u108 108) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4780 u78 78)⟩,⟨⟨(R Z911 u90 90),Z6494,(R Z911 u90 90),(R Z911 u90 90)⟩,Z2414,Z3727,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z1155,Z6923,Z1155,Z1155⟩,(R u53 Z2729 53),(R Z4016 u78 78),(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1229 u96 96),(R (R Z7036 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u53 Z2757 53),Z4146⟩,⟨⟨Z332,(R (R Z5622 u32 32) u96 96),Z332,Z332⟩,⟨Z1565,(R (R Z7429 u80 80) u108 108),Z1565,Z1565⟩,Z2946,Z4542⟩,⟨⟨Z660,(R (R Z6098 u64 64) u128 128),Z660,Z660⟩,(R u112 (R u104 Z2065 104) 112),Z3337,(R (R (R Z4841 u78 78) u102 102) u109 109)⟩,⟨⟨(R u4 Z990 4),Z6721,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2607,Z3806,Z5028⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5479 u91 91) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1311,Z7118,Z1311,Z1311⟩,(R u53 Z2820 53),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R u65 Z424 65),(R (R Z5646 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R (R Z7511 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3011 57),Z4674⟩,⟨⟨Z715,(R Z6214 u108 108),Z715,Z715⟩,Z2191,Z3495,(R (R Z4882 u78 78) u109 109)⟩,⟨⟨(R u117 Z1053 117),(R Z6776 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2667,Z3860,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z7197 u80 80) u108 108),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R (R Z2883 u40 40) u64 64),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R Z544 u91 91),(R Z5717 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z7642 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3076,(R Z4742 u78 78)⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z6358,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,(R (R Z2264 u42 42) u48 48),Z3595,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨Z1123,(R (R Z6855 u64 64) u128 128),Z1123,Z1123⟩,Z2713,Z3886,(R Z5266 u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1505,(R Z7298 u80 80),Z1505,Z1505⟩,(R u57 Z2928 57),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨Z602,(R Z5827 u109 109),Z602,Z602⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R (R Z7847 u64 64) u108 108) u111 111) u128 128),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R (R Z3181 u46 46) u64 64),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z938,Z6542,Z938,Z938⟩,Z2418,Z3737,(R (R Z4994 u102 102) u109 109)⟩,⟨⟨Z1172,(R Z6937 u80 80),Z1172,Z1172⟩,(R u53 Z2736 53),(R (R Z4042 u78 78) u126 126),(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1234 u96 96),Z7058,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u53 Z2762 53),Z4170⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1571,(R (R (R Z7443 u64 64) u80 80) u128 128),Z1571,Z1571⟩,(R u57 Z2951 57),Z4598⟩,⟨⟨Z669,Z6114,Z669,Z669⟩,(R u104 (R Z2079 u102 102) 104),Z3357,(R (R Z4848 u78 78) u102 102)⟩,⟨⟨(R u68 Z1006 68),Z6734,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2611,Z3827,(R (R Z5034 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5500 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1363,(R (R Z7136 u64 64) u128 128),Z1363,Z1363⟩,(R u117 Z2834 117),(R Z4302 u90 90)⟩,⟨⟨Z440,(R (R (R Z5650 u32 32) u96 96) u126 126),Z440,Z440⟩,⟨(R u106 Z1746 106),(R (R Z7566 u64 64) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z3015 57),(R Z4686 u126 126)⟩,⟨⟨Z719,Z6238,Z719,Z719⟩,Z2198,Z3531,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z6783 u80 80),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2677,Z3874,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5534 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1471,Z7208,Z1471,Z1471⟩,(R u104 Z2901 104),(R (R (R Z4421 u32 32) u96 96) u102 102)⟩,⟨⟨(R u4 Z554 4),Z5724,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z7692 u108 108),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R Z3102 u108 108),(R Z4748 u78 78)⟩,⟨⟨(R u1 Z814 1),Z6406,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2308,Z3675,Z4976⟩,⟨⟨Z1127,(R (R Z6900 u64 64) u128 128),Z1127,Z1127⟩,Z2717,(R (R Z3986 u78 78) u90 90),(R (R Z5290 u109 109) u126 126)⟩⟩,⟨⟨⟨Z248,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z248,Z248⟩,⟨Z1509,(R (R Z7352 u64 64) u128 128),Z1509,Z1509⟩,(R u121 Z2932 121),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z637,(R Z5836 u109 109),Z637,Z637⟩,Z1990,Z3231,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨Z966,(R (R Z6600 u64 64) u128 128),Z966,Z966⟩,Z2507,Z3756,Z5003⟩,⟨⟨Z1179,(R (R Z6958 u64 64) u128 128),Z1179,Z1179⟩,(R u117 Z2741 117),(R Z4090 u109 109),(R Z5369 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15118 ok15118)
