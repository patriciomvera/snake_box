import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s39383 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 140748495519780) (lf 90117)) (node (lf 10846892702916925472774) (lf 1035940073541779532) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 7896125292435443646508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022401787203895308) (lf 1941731) (lf 1941731))) (node (node (lf 1646737) (lf 3359083) (lf 1153022671488221232) (lf 1646737)) (node (lf 130304007577741) (lf 86865713807388) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 9371873826633658515502) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153051262549885104) (lf 1022408385884373028) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14026940557) (lf 139647037456412) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 139646432968732) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384919) (lf 927843783054721082) (lf 14564384919) (lf 14564384919)) (node (lf 141303956283609) (lf 846759202713157644) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237069845) (lf 1144009971790233646) (lf 51129237069845) (lf 51129237069845)) (node (lf 16912982188) (lf 1134993975837884446) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076773038304280644) (lf 1144039658134208576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 1153035863346249742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3162439) (lf 936849888300892216) (lf 1597575)) (node (lf 7046766629) (lf 1135020364721520718) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1135001672419639340) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 1022399588314824718) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 3187075) (lf 1153029269094957112) (lf 13624270987)) (node (lf 34637770711055) (lf 963864884028997660) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 102258876825652) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 1022431475763118118) (lf 2023651) (lf 2023651))) (node (node (lf 801725406134829203) (lf 86870479077406) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819259543) (lf 1026938369496236060) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 7896134307331279798330) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 936852085981970444) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282395) (lf 136347495333893) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866543) (lf 1026907583170478110) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 9371909871923351961676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 1153018271562596372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3260753) (lf 972881983854805054) (lf 1613957)) (node (lf 3959791659) (lf 136348502524000) (lf 3959791659) (lf 3959791659)) (node (lf 1695947) (lf 1035923578652360750) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 1022425976996937748) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 95666437472263) (lf 140750777450566) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 1116988373152940060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 139646432968756) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 140752723574840) (lf 2007269) (lf 2007269))) (node (node (lf 14429708439) (lf 837764097616855084) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023577) (lf 1144040757645852700) (lf 66524816023577) (lf 66524816023577)) (node (lf 2072797) (lf 9371972912422530613306) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 720660612304289806) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 1026922978548154426) (lf 12819095695) (lf 12819095695)) (node (lf 13624729795) (lf 9298086841542593069086) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 1144027563506270286) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391779) (lf 990879889018814486) (lf 3391779) (lf 3391779)))) (node (node (node (lf 598033) (lf 3440993) (lf 846773497975144484) (lf 598033)) (node (lf 11068262641749675245580) (lf 1135033558861054054) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59929625468941) (lf 95663954591790) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040730801) (lf 1022424877887946778) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842263877932630150) (lf 112155286536199) (lf 1153042464845299792) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 927843783054671900) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832672917) (lf 117654187327540) (lf 14832672917) (lf 14832672917)) (node (lf 2023655) (lf 140752723673156) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 95666437521454) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 783713200071098398) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401323098192) (lf 113256140750912) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 1153012773601722382) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 125353251864640) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 9372062969021915398174) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899593) (lf 1117019159478976608) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408175) (lf 828750302701617178) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 140748629737510) (lf 286731)) (node (lf 11745435815) (lf 1144026464464650316) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1022413881831981068) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 972880885416919088) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 86867861291036) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 1022421580024102948) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 783713205641134110) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716796102272647188) (lf 1026932871938015260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430036119) (lf 1035930175722225722) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185305) (lf 103364831576076) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1279072873654468620) (lf 8926003252) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823350956091) (lf 7600896314765679738910) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307766132901) (lf 1135043453861691456) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326221) (lf 846759203250028564) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3342663) (lf 140749837697080) (lf 1335443)) (node (lf 11342766245) (lf 1144027564110495822) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 9298185928430976794668) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 1022413881966198798) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 3416479) (lf 882809993186279486) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1116987273641295900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448463) (lf 102261024309300) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 1022418282294476848) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1035914784640122910) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577257623) (lf 1144031961552699420) (lf 16577257623) (lf 16577257623)) (node (lf 1810587) (lf 9298086856935755857978) (lf 1810587) (lf 1810587)) (node (lf 1711436586065756252) (lf 7231979437793722482700) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805829783) (lf 138547391594548) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196232862) (lf 1144001175226941470) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288199) (lf 1144026463994642508) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277079) (lf 1153029266679037972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3424599) (lf 936856485370658884) (lf 581639)) (node (lf 11745468587) (lf 139646433230855) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 7527109347266800336942) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 124805308399638) (lf 1958095) (lf 1958095))) (node (node (lf 43433863553039) (lf 94566925828124) (lf 140751985410136) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 4295393308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1026932871938015284) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 124807858847814) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 963864887183458348) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 774706000816341022) (lf 16711622825) (lf 16711622825)) (node (lf 2089175) (lf 9298276008120105762874) (lf 2089175) (lf 2089175)) (node (lf 1720444884832075838) (lf 828750301896310798) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805821592) (lf 1116994971095728186) (lf 10805821592) (lf 10805821592)) (node (lf 55530236715075) (lf 9150548917749667250206) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738601) (lf 1035945568885276758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 846773497035620374) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 855787294299766820) (lf 79791760605869320014184452)) (node (lf 11068532859376786243596) (lf 1135043454465704056) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 1135002771931004974) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919761) (lf 124805711134758) (lf 17248919761) (lf 17248919761))) (node (node (lf 1140973581) (lf 6442680325) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 1035930175722176540) (lf 11879686313) (lf 11879686313)) (node (lf 120960776175764) (lf 1144031961552699444) (lf 120960776175764) (lf 120960776175764)) (node (lf 66527500640313) (lf 140752723689542) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437673631771) (lf 918829990421299246) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 7895990176750040891422) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1144027563506122816) (lf 1859683) (lf 1859683)) (node (lf 3326211) (lf 1153022669206519822) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 139646432968709) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 918828887084269612) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150634525732254580904) (lf 1144050653250650208) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 972865490777735194) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 936845490254381104) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 113258623926350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 963864884700430380) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022424876948422668) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3252619) (lf 1153030368069730352) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1134993975837704220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1116988373153349678) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007667) (lf 1022435873675477028) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 86870478815262) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 963883575726948380) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348809) (lf 7600977394952135344186) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 990879888347725836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 34636696870935) (lf 113258623778868) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 8486340030305348829214) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307497435301) (lf 9150512914241415659596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260687) (lf 103364831641620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3539277) (lf 114361827065936) (lf 1089541)) (node (lf 11879653541) (lf 1135024762768031830) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9372080991117006307372) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 1022431474152505358) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 990896384243367998) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 837765192095219740) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893165199) (lf 1144016568389681204) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 1022431476434206768) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1134993975837704197) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 138546787385372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 9150548933142830039098) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 1153035863212032012) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87421577519247) (lf 102263507386426) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926223028280) (lf 8412634118803669221406) (lf 175926223028280) (lf 175926223028280)) (node (lf 135805189808295) (lf 9372062994310682837068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 747685509140365334) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3277145) (lf 990900780410830918) (lf 1630343)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 8412553062806469427246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 124807187447830) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 8925904924) (lf 1153029269497610302) (lf 81605370723237347941498886)) (node (lf 35737416622125) (lf 6442876956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1522263958621798418) (lf 1144026463994478644) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 17114800375) (lf 1022424880303865918) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1035922481221517356) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 7600833264370896437278) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2089119) (lf 963882476215304256) (lf 2089119) (lf 2089119)) (node (lf 17249067199) (lf 936836692953399310) (lf 17249067199) (lf 17249067199))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 1116979577060327454) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257893) (lf 9371972927815693402198) (lf 15638257893) (lf 15638257893)) (node (lf 3211559) (lf 891816090379272214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1153025969217847332) (lf 1384583)) (node (lf 103915460059301) (lf 1144050653250650119) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 9150503890549486485550) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248886961) (lf 124807321747518) (lf 17248886961) (lf 17248886961))) (node (node (lf 5435957261) (lf 125353386082332) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 112155286831132) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 138546787385396) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 1044959922616074328) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 963865986829303854) (lf 10671579283) (lf 10671579283)) (node (lf 846779546229620890) (lf 9297942726354516951070) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876195) (lf 1117010363385823296) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 7969849201842958352398) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 927853682350473292) (lf 125905692598437) (lf 125905692598437)) (node (lf 113812943986883) (lf 1144008871808237612) (lf 113812943986883) (lf 113812943986883)) (node (lf 892971) (lf 9372081021903331885156) (lf 892971) (lf 892971)) (node (lf 3391797) (lf 1153018271965249562) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 140749300826160) (lf 1597573)) (node (lf 3825541159) (lf 1035941172919189582) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 9371909854331165917228) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 1022438071088152588) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 3449251) (lf 1153049059767681072) (lf 11476770955)) (node (lf 34637904994343) (lf 837764092583575580) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758518798) (lf 9298194936729743179822) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 111830139851395718072385586) (lf 1022413883576811558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 927828393717252126) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 1117005965339246620) (lf 12416508055) (lf 12416508055)) (node (lf 12691900403601495359512) (lf 8486421110491804434490) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302006923448) (lf 8117315066942334484492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1288063580369010702) (lf 9060483124) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12819325103) (lf 918821190502973470) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 8412679180088710447180) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195157) (lf 990879888884596756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3490127) (lf 17181409440) (lf 565253)) (node (lf 15637815465) (lf 125353386082400) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 927837185984856110) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 124805308383252) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 3441023) (lf 972885284268736580) (lf 112711552835723)) (node (lf 131403519221903) (lf 963865983540641820) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 6442975284) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 140752723509296) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777031044682629126) (lf 1144001175697211422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737953542185) (lf 1135032458745249820) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718491165) (lf 1035930175722487866) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609204256988) (lf 720658413281001486) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10671579279) (lf 927843786880041018) (lf 10671579279) (lf 10671579279)) (node (lf 4765294659) (lf 7896134291938117009438) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 9371909873022863589454) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490077) (lf 855771900197453846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204805) (lf 3342685) (lf 140751985180760) (lf 204805)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 59929625501773) (lf 9371783754641110941742) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040927441) (lf 1022438071759241238) (lf 16040927441) (lf 16040927441))) (node (node (lf 96217938927759) (lf 8926003228) (lf 7969885260326791331908) (lf 96217938927759)) (node (lf 11215841098488869093392) (lf 138546787024924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449541) (lf 1035941170838618164) (lf 16443449541) (lf 16443449541)) (node (lf 17114783975) (lf 1022431477776384068) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1135001673023848492) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 8486276979910565527582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114456223) (lf 1117004865827602496) (lf 17114456223) (lf 17114456223)) (node (lf 17249067261) (lf 140748226936846) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476967587) (lf 113258623778880) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 9371972897029367824414) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 9372081014206750490710) (lf 15638257833) (lf 15638257833)) (node (lf 3440941) (lf 1044938477710147606) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3178857) (lf 855787294433984550) (lf 1384581)) (node (lf 97318390243469) (lf 774706000279355420) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 927837187193028654) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153052362330144944) (lf 124809066578008) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 11879456911) (lf 136348502523932) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 125351036977180) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 1144040757645852724) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456473) (lf 140753059471464) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627475) (lf 1035923580733145134) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198956) (lf 918821190502875166) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 126450683084864) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7674728318260832927758) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 112159246516300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173379) (lf 963864884029161516) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 15235022971) (lf 811051) (lf 811051)) (node (lf 3227961) (lf 828752502127525924) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 792724804620124198) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1117004866700378188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 918828888426643500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 124805308317708) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 3391851) (lf 855787295105073200) (lf 1384601)) (node (lf 103915460010125) (lf 918821190502694940) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 963865984212058158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 1022413883442593828) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 774706006252159006) (lf 11879587985) (lf 11879587985)) (node (lf 11363446580124630417428) (lf 927853678659469340) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804250415303) (lf 963872580610555962) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283577) (lf 720660612170072076) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237069837) (lf 1144009971924451374) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1144001175226843166) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1117019159478976576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 1153040261392826382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3211591) (lf 972878685319921720) (lf 1204363)) (node (lf 3825606697) (lf 1135020364855738446) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1144008871808598060) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 1022401787338113038) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 3219847) (lf 7969885253729721565240) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 94564442800156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448519) (lf 918836583665713204) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 1022435873809694758) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1026907583170199557) (lf 1220629) (lf 1220629)) (node (lf 12013854871) (lf 1035945568885194780) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 927843784262795322) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 972880883000999948) (lf 2072701) (lf 2072701))) (node (node (lf 10805829787) (lf 136348368306228) (lf 10805829787) (lf 10805829787)) (node (lf 12819226783) (lf 1035914782559436830) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1026932871938179148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 855787293226024980) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3293521) (lf 990896382364319806) (lf 122887)) (node (lf 3154468899) (lf 138547391594592) (lf 3154468899) (lf 3154468899)) (node (lf 13893197963) (lf 1116988373152989230) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1022431474555158548) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 138547391594503) (lf 972891881338503248) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 1135002771930857500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 927853678659469364) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 104466221916222) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 94566925991980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710483300376) (lf 1144050653250650140) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 16980353229) (lf 9150620990736868098106) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141422) (lf 1153006176531857422) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7010483411371519295630) (lf 1026922978682372154) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1017924579749298371) (lf 9371873817837565493278) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 57731273498665) (lf 9371972923417646891086) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522851) (lf 1044923084547358742) (lf 3522851) (lf 3522851)))) (node (node (node (lf 335897) (lf 3473761) (lf 7010555471708161441828) (lf 335897)) (node (lf 11068532859376786292772) (lf 1135033558995271782) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 1026916379263500334) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248919785) (lf 1022431474957811738) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842271574581174406) (lf 112159246352412) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 963872580610506780) (lf 11879702701) (lf 11879702701)) (node (lf 16443482261) (lf 1026938369496236084) (lf 16443482261) (lf 16443482261)) (node (lf 2023639) (lf 1022431477910601798) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 95666571739182) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 6862972508620426952734) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556802136) (lf 1035941170838618176) (lf 193520556802136) (lf 193520556802136)) (node (lf 3195139) (lf 846773496498749454) (lf 3195139) (lf 3195139))) (node (node (lf 55528894275619) (lf 126452763508800) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 9372080983420424912926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 1135033558256894048) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457327) (lf 103364831690778) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 828759099197292592) (lf 548875)) (node (lf 11745419427) (lf 1144026463994478599) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 927836087681400876) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1022418279878557708) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 3359091) (lf 140750106263600) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1026907583170199580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1022424878559035428) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 86870344499230) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741415444) (lf 1035940071326973980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804116066455) (lf 1116994970222854202) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 855771899526365196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1279072873654419468) (lf 9060220980) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356146207) (lf 7896044219945569435678) (lf 35738356146207) (lf 35738356146207)) (node (lf 134705812644037) (lf 1144050653250650176) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162383) (lf 7010438369321756573716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3375437) (lf 104466222415934) (lf 1597587)) (node (lf 11879653543) (lf 1026938371710943318) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 9371972904725949218860) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 124807187382286) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 3441021) (lf 891817192441036862) (lf 42334217805837)) (node (lf 97318524510375) (lf 1135001672419213340) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893198023) (lf 1035930175722176564) (lf 13893198023) (lf 13893198023)) (node (lf 8389599349) (lf 124807187660848) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1035914784774340638) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855785096216887446) (lf 125351037239324) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832722075) (lf 9371873833230728282170) (lf 14832722075) (lf 14832722075)) (node (lf 1711436586065690716) (lf 7969876222341210996748) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 105014166282383) (lf 138547525812276) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 7600977379558972555294) (lf 35738356228145) (lf 35738356228145)) (node (lf 135805324288167) (lf 9371972922318135263308) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 1153049057888632852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3178841) (lf 990899680899203140) (lf 1171591)) (node (lf 11611234467) (lf 139647037456480) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 7600896323561772761134) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958063) (lf 1022407285433204758) (lf 1958063) (lf 1958063))) (node (node (lf 43433863667727) (lf 94567060045852) (lf 1044956072446328924) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 112155286732828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1035940071326974004) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 124808529936464) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 94566926254124) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 1761439) (lf 9372062984415078187066) (lf 1761439) (lf 1761439)) (node (lf 14093884496544902529086) (lf 103364831592462) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805821584) (lf 1116994971229945914) (lf 10805821584) (lf 10805821584)) (node (lf 55530505183301) (lf 9298122870339612098590) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757368004648) (lf 1117010363385905238) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 1153018271696814102) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1106053) (lf 3391845) (lf 972880884611612708) (lf 1106053)) (node (lf 97318390292645) (lf 1135043454599921784) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 1144009971319963694) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248919729) (lf 124806382223408) (lf 17248919729) (lf 17248919729))) (node (node (lf 3288473615) (lf 6442680327) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 1116994970222805020) (lf 11879686289) (lf 11879686289)) (node (lf 134155184308372) (lf 125351037239348) (lf 134155184308372) (lf 134155184308372)) (node (lf 13872496543863466164312) (lf 1022435876628267088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404098780955983101962) (lf 927837189676056622) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855787295844221098) (lf 783713203023888414) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 827491) (lf 117654187327552) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 855787292823371790) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 139646903238720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 94564442865708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1144052852273938528) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 990879889287249946) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 972874287273410608) (lf 1138821)) (node (lf 1384489) (lf 113258758144078) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 8412679162496524402732) (lf 5436416069) (lf 5436416069)) (node (lf 1071986468854513834) (lf 1022425976460066828) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5033385995) (lf 3375481) (lf 1153035865627951152) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 1144001175226662940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 1135002771931267118) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811091) (lf 1022438072698765348) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 918821194328277022) (lf 5570256915) (lf 5570256915)) (node (lf 12819308711) (lf 113256140750876) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 7896125300132025040954) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 140748226920460) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636696870927) (lf 113258757996596) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 9150422816960100646942) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 9298086866831360507980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293455) (lf 855771900063236116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3359055) (lf 118759873577048) (lf 106501)) (node (lf 12416524453) (lf 1144031962022789206) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 837765192095268910) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 1022435872199081998) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 1044939579771912254) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 95661806960668) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 112155286831156) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 1022435874480783408) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256524826167014998022) (lf 1134993976442454046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974287171734) (lf 139646433230876) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725987057741) (lf 9298122885732774887482) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224522429) (lf 8560280119092047478796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014032031895) (lf 102263641604154) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926223028272) (lf 9150503881753393463326) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394310) (lf 9372081008709192351820) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 792721505414152214) (lf 3244315) (lf 3244315)))) (node (node (node (lf 139271) (lf 3293529) (lf 140750777221190) (lf 139271)) (node (lf 12550791339) (lf 1117018059967332359) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 8486340039101441851438) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 1022424877619511318) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590043142) (lf 9060122652) (lf 8117459209618201296958) (lf 81605370723245044590043142)) (node (lf 35737416622121) (lf 125351036878876) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832836805) (lf 963883575726948404) (lf 14832836805) (lf 14832836805)) (node (lf 16712130791) (lf 1022431477373730878) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1116987274514333740) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909018) (lf 7895981169550786134046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114521807) (lf 112156629106752) (lf 17114521807) (lf 17114521807)) (node (lf 17114718399) (lf 972865489972428814) (lf 17114718399) (lf 17114718399))) (node (node (lf 2617548835) (lf 1144016568994218042) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 1134993975838244894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 9150621006130030886998) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227943) (lf 936852086653059094) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3408231) (lf 846773498109362214) (lf 1646727)) (node (lf 95119232770189) (lf 1144050653854679160) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 9298077843139431333934) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638077617) (lf 124807724400708) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436219409) (lf 126452763508764) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 113254932676636) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587159) (lf 139646433230900) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956300009) (lf 140752723837016) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102815008776331) (lf 95666572099630) (lf 102815008776331) (lf 102815008776331)) (node (lf 855786745484361882) (lf 9371729702649489375262) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892579) (lf 1135024762163740736) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 8117423154432903200782) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 927853682484691020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118210990497987) (lf 837764095133827116) (lf 118210990497987) (lf 118210990497987)) (node (lf 909411) (lf 9372063008604333998182) (lf 909411) (lf 909411)) (node (lf 3424565) (lf 972880883940524058) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 103366442352696) (lf 1138823)) (node (lf 7046766631) (lf 1035941173053407310) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1026915279752134700) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1044959917515800588) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 3473785) (lf 855787295641944120) (lf 13624254603)) (node (lf 26941189316623) (lf 94562295316508) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 9371981913024715604014) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023669) (lf 1022418281623388198) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 963857190602063902) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 1135020364117164060) (lf 16577405095) (lf 16577405095)) (node (lf 12691900407449987383320) (lf 9150503897146556252218) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445854496202495295672) (lf 1153018271025725452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580368977934) (lf 125353251864628) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819325087) (lf 927828389891932190) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 8486466156383682871372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227925) (lf 140748226986004) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3178833) (lf 882809991307231294) (lf 1155205)) (node (lf 15637881001) (lf 126452763508832) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 963865983540690990) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 1022408384810631188) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552868493) (lf 3473791) (lf 990899682778251332) (lf 112711552868493)) (node (lf 105015105904807) (lf 95663954444316) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553310987325458780586000) (lf 125351036977204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 124807187726392) (lf 2040053) (lf 2040053))) (node (node (lf 14429659287) (lf 1144001175831429150) (lf 14429659287) (lf 14429659287)) (node (lf 35737953542169) (lf 1144039658134208540) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567320846489067596) (lf 1116994970223116346) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1153060609204256956) (lf 846759202847375374) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12819095707) (lf 963872583764852794) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 927828391100006430) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 1035941170838765646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359007) (lf 891800697216483350) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598021) (lf 3318163) (lf 140752253616220) (lf 598021)) (node (lf 6862972516324592599178) (lf 1144039658134208519) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 918829986595995694) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040927409) (lf 1044959918186889238) (lf 16040927409) (lf 16040927409))) (node (node (lf 113811198828687) (lf 4295196679) (lf 1153030369411907652) (lf 113811198828687)) (node (lf 11215908654132681310224) (lf 139646432870428) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564237461) (lf 1117005965339246644) (lf 14564237461) (lf 14564237461)) (node (lf 17114783959) (lf 1022435875822960708) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 1135001672419213319) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559987) (lf 9150359766565317345310) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652339712158) (lf 1135019264605519936) (lf 139652339712158) (lf 139652339712158)) (node (lf 17249067257) (lf 7010501416418004992014) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013838499) (lf 113258757996608) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 9150620975343705309214) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 1035953265466703968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 140750106050582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3211625) (lf 990895283255345190) (lf 1646725)) (node (lf 130304007577765) (lf 783713199668314140) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8486430111093989425198) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469257216176) (lf 124809335013468) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14026940559) (lf 138547391594524) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 126450682822684) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713690646) (lf 1144050653250650164) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775456441) (lf 720654015100207116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 1116988374025961518) (lf 12550627467) (lf 12550627467)) (node (lf 16912982202) (lf 927828389891833886) (lf 16912982202) (lf 16912982202)) (node (lf 57731139018789) (lf 136347495694400) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 1153029266276384782) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284316102788) (lf 1026932874152804428) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 94564442964012) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 1022395190134030348) (lf 614443) (lf 614443)) (node (lf 3277113) (lf 103365100175396) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 828753601639153702) (lf 155655)) (node (lf 10847144904496058220550) (lf 1117004866834595916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 8412634126500250615852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1022407284762116108) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 3457387) (lf 891816092124102704) (lf 1646745)) (node (lf 130304812884133) (lf 927828389891653660) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 8486466139891008454702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 1022418281489170468) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 774706006386376734) (lf 14027071633) (lf 14027071633)) (node (lf 11363716797751741530148) (lf 963882476215304220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311441649815) (lf 102261024358458) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 792721504743063564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237020685) (lf 102263507337268) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356244527) (lf 837756396404949022) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076771388835266596) (lf 1135033558256894016) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 1153049057485979662) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3260743) (lf 990893083829436472) (lf 1335435)) (node (lf 7046832169) (lf 1144027563976278094) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 8486529189186280128556) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 124805308334094) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 3375485) (lf 1153035866164822072) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1026915279751708700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 927843783054671924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859763) (lf 1044959919260631078) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1026907585385365534) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819161239) (lf 1117010363385823260) (lf 12819161239) (lf 12819161239)) (node (lf 1117012018962432152) (lf 8486430117691059191866) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347548) (lf 990895281510514700) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357582479) (lf 136347495333895) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 1116979577060065310) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1117004865827766348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 972880883537870868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3342673) (lf 1044939577892864062) (lf 188423)) (node (lf 3959808043) (lf 138547525812320) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 1144009971319865390) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 1044959918052671508) (lf 1958119) (lf 1958119))) (node (node (lf 918828891648401540) (lf 86870344319004) (lf 140751448539216) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 1144009971319816220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 963882476215304244) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 124807321976894) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 918828890909671468) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1144052852273938460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353229) (lf 9298194943326812946490) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 747685508603494414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521290481808) (lf 1035930177802911802) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 963857188119035934) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 9372062995410194464846) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 140748227002390) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3490145) (lf 1153018272636338212) (lf 598041)) (node (lf 11068532859376786292748) (lf 1144040758115811430) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827885064449117683724) (lf 1035923578652459054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906709713) (lf 140752723329050) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574514024582) (lf 113258757996572) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 102261024309276) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 1117010363385823284) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 1022435875957178438) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 837765197128482862) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 783713200876404766) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556802128) (lf 1117005965339246656) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227907) (lf 7674638246268285353998) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 138547391594560) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 783720899605282860) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 1144040757645852768) (lf 16712016073) (lf 16712016073)) (node (lf 3178801) (lf 855771900465889306) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 103365905481776) (lf 286739)) (node (lf 15503515811) (lf 1144026464598868044) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 8412643133699505373228) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 124807187365900) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3424627) (lf 1153025970023153712) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1035914782559158300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1026916379263762478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1022425978070679588) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 86870478716958) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 1117004865827602460) (lf 12819308723) (lf 12819308723)) (node (lf 1108004270018969750) (lf 1135009369000771642) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956054201) (lf 891800696545394700) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302559) (lf 112159112134708) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 837756398552432670) (lf 69823350956079) (lf 69823350956079)) (node (lf 134705812644005) (lf 1144052852273938496) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211535) (lf 720660612706942996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3457357) (lf 107764757299268) (lf 1597603)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 9371981911925203976236) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 1022424877082640398) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 936853188714823742) (lf 80999653353768227677749252)) (node (lf 105015240155307) (lf 1144008871808172060) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197967) (lf 1116994970222805044) (lf 13893197967) (lf 13893197967)) (node (lf 8121131109) (lf 1022424879364341808) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268876947) (lf 1116979577932939294) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974287270054) (lf 126450683084828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1663131) (lf 963872581281824826) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 1153029266142167052) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829775) (lf 139646903238708) (lf 10805829775) (lf 10805829775)) (node (lf 1441187619047669808) (lf 7896125284738862252062) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 128108608413863) (lf 9150621000632472748108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 720660612841160726) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3211609) (lf 140750643003460) (lf 1237127)) (node (lf 12550774955) (lf 1035953267547095140) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 7896044228741662457902) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 1022408384944848918) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 95666437472284) (lf 140752253845596) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 113254932578332) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1117004865827602484) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 127558584074344) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 3825410069) (lf 3825410069)) (node (lf 136351858360472) (lf 774706001621647390) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089167) (lf 9372080998813587701818) (lf 2089167) (lf 2089167)) (node (lf 17249067255) (lf 855771899660582926) (lf 17249067255) (lf 17249067255))) (node (node (lf 88521290481808) (lf 1135009369605242938) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953832472922519257092) (lf 1026907583170740254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196222757367775272) (lf 1135024762163822678) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3309861) (lf 855787293360242710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3424613) (lf 990895283121127460) (lf 1187975)) (node (lf 103915728511147) (lf 1144050653250650117) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 7896125293534955274286) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906513073) (lf 124806919094328) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957263) (lf 9060483100) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 1135009369000722460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134154915709076) (lf 126450683084852) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164280) (lf 1044959922079203408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404224881745549475850) (lf 927837189810274350) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855787295844221082) (lf 8486285987109820284958) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 843875) (lf 1026938369496236096) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 972880883135217678) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 139646432968711) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1026915279751774252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 9371981942711529554020) (lf 893027) (lf 893027)) (node (lf 3326257) (lf 1044923084815794202) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 990888685782925360) (lf 1204357)) (node (lf 2751782949) (lf 1026933973664432206) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 8486466138791496826924) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1022431474018287628) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3408249) (lf 1153040263674527792) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 783720896249823260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 1144009971320225838) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 1044959919126413348) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 918821194462494750) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 1026933971449659420) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348761) (lf 918836585008037946) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812229816) (lf 846766899294666764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696838159) (lf 117656670355508) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 9297996769550045495326) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 9371873843126332932172) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326223) (lf 891800697082265620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3440975) (lf 120958896832604) (lf 172037)) (node (lf 15637749925) (lf 1144031962157006934) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 95661807009838) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1044959917650018318) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 140750240579646) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 918829986595848220) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 113254932676660) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 1022438073504071728) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 1134993975837704199) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989973884518550) (lf 1035953265466703900) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332555702301) (lf 9371909862027747311674) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664395965) (lf 1153042460281896972) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671579287) (lf 918836587491065914) (lf 10671579287) (lf 10671579287)) (node (lf 175926222979120) (lf 9298077834343338311710) (lf 175926222979120) (lf 175926222979120)) (node (lf 9076870068535266394278) (lf 9150548944137946316878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 828750302433181718) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598023) (lf 3342681) (lf 990906277968969808) (lf 598023)) (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 9150422825756193669166) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 1022425977131155478) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723245044522893318) (lf 102263507337244) (lf 8117504245614475083838) (lf 81605370723245044522893318)) (node (lf 35737416622097) (lf 126450682724380) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443482329) (lf 113256140750900) (lf 16443482329) (lf 16443482329)) (node (lf 16712130775) (lf 140752723623998) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 1116987274648551468) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957843482) (lf 774706003769131038) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14430101663) (lf 1026932871938015296) (lf 14430101663) (lf 14430101663)) (node (lf 1153061708850118846) (lf 990879888481943566) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 87650737709102135901454371) (lf 112159112134720) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13758931139) (lf 1144001175227203614) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 9298194958719975735382) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 972880883672088598) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1153018272770555942) (lf 1187973)) (node (lf 103915460059277) (lf 1144052852743716988) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 9371864819434403758126) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248690353) (lf 124807858618438) (lf 17248690353) (lf 17248690353))) (node (node (lf 9731956877) (lf 126452897726492) (lf 9731956877) (lf 9731956877)) (node (lf 3959840787) (lf 117653516058652) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1144039658134208564) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 1044959922884509788) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10671579275) (lf 1026916381478387758) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021037) (lf 837756396002246686) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 1144031961552699456) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 8560145012202737745934) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 963882479369502796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 8412553061706957799468) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 9372081023002843512934) (lf 909387) (lf 909387)) (node (lf 3473717) (lf 140750106083354) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 855785095008075832) (lf 1204359)) (node (lf 3288670245) (lf 1117005966212005966) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1035922479141093420) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 140752723214348) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 3506553) (lf 1044938479991849016) (lf 10403045515)) (node (lf 34637904994319) (lf 918828887084204060) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 9372062977818008420398) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007267) (lf 1022424878693253158) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 86870344859678) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 1144027563506122780) (lf 16577405079) (lf 16577405079)) (node (lf 16711885015) (lf 9298077849736501100602) (lf 16711885015) (lf 16711885015)) (node (lf 1024123) (lf 1153022669072302092) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615255) (lf 125351036878855) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 963857187447767070) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 9150548943038434689100) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 846766899831537684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3211601) (lf 891817190561988670) (lf 1220741)) (node (lf 1400875) (lf 126452897726560) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 95663954493486) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 124807187431444) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 3506559) (lf 140750643232836) (lf 774698310208405636)) (node (lf 105015105904783) (lf 1026916379263352860) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 136347495432244) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 1022424879901212728) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 783720902088310828) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023605) (lf 1117019159478976540) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846287601692) (lf 1135009369001033786) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 1153060609204125884) (lf 7305586271203111387150) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10671546511) (lf 963872583899070522) (lf 10671546511) (lf 10671546511)) (node (lf 5570650179) (lf 8412643126002923978782) (lf 5570650179) (lf 5570650179)) (node (lf 1908841) (lf 1117005965339394126) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 936836693490270230) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3375457) (lf 140753058922600) (lf 204817)) (node (lf 1417261) (lf 1144039658738401380) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 927837185984954414) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936145) (lf 140752723296278) (lf 17248936145) (lf 17248936145))) (node (node (lf 6420178585566483398790) (lf 9060220956) (lf 1153035866970128452) (lf 6420178585566483398790)) (node (lf 11215908654132547092496) (lf 102258876825628) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16443449493) (lf 1135020364117164084) (lf 16443449493) (lf 16443449493)) (node (lf 2089207) (lf 1022438074846249028) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 1144008872278605868) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 9297933719155262193694) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800657) (lf 1144026463994478656) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 1153011674090078222) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476983971) (lf 8926265408) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9298194927933650157598) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016101) (lf 1117018059967332448) (lf 16712016101) (lf 16712016101)) (node (lf 3522861) (lf 747685509408800794) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3228009) (lf 140750106181670) (lf 1253521)) (node (lf 103915728511117) (lf 86864908501020) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 9150512897748741242926) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362329948336) (lf 127558583844968) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10805715085) (lf 138547525812252) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 136347495432220) (lf 12550824099) (lf 12550824099)) (node (lf 14564384967) (lf 1144052852273938484) (lf 14564384967) (lf 14564384967)) (node (lf 136905775325369) (lf 1152999579327774732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 837756402512576650) (lf 1135002772535476270) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198956) (lf 86867861471262) (lf 138551150198956) (lf 138551150198956)) (node (lf 59930162274341) (lf 138546787385408) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326217) (lf 1153030365788028942) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1026932874287022156) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1026915279751872556) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 1022398488668962828) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309881) (lf 855774099891798052) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 855775199403425830) (lf 155659)) (node (lf 10847144907794660253702) (lf 1135019265209892940) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 9298077842039919706156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 1022408384273760268) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 3285391) (lf 936852088397889584) (lf 1646761)) (node (lf 130303739076749) (lf 963857187447488540) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9150548926545760272430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 124807187562532) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 783713205506916382) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530132) (lf 112156629106716) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650887) (lf 1026922976333267002) (lf 16577650887) (lf 16577650887)) (node (lf 136905641238713) (lf 828750301762093068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1279038238836817932) (lf 102263641554996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 7527109338470707314718) (lf 35738356244511) (lf 35738356244511)) (node (lf 130307766132933) (lf 1144040757645852736) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293453) (lf 720658413683654676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1044936279357980728) (lf 1597579)) (node (lf 7046897705) (lf 1144027563506122759) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 9150611975841031946284) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 1022408384407977998) (lf 1941709) (lf 1941709))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 8560262128882793775160) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1035922479140667420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 963872580610506804) (lf 114912858267791) (lf 114912858267791)) (node (lf 135256306630834) (lf 140752723427366) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10182728842672787832836) (lf 1026907585519583262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577454231) (lf 1135024762163740700) (lf 16577454231) (lf 16577454231)) (node (lf 1810635) (lf 9150512904345811009594) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756268) (lf 140750105968652) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282391) (lf 136348502523956) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325151) (lf 1134993975837982750) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 1135019264605683788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227927) (lf 140750106034196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3342675) (lf 140750240350270) (lf 319495)) (node (lf 3959775267) (lf 139646903238752) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 837765192497971246) (lf 1663115) (lf 1663115)) (node (lf 2089199) (lf 140752723279892) (lf 2089199) (lf 2089199))) (node (node (lf 1171471) (lf 86870478536732) (lf 990910677894529112) (lf 1171471)) (node (lf 8781505959783715651726) (lf 102258474123292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448465) (lf 112156629106740) (lf 14027448465) (lf 14027448465)) (node (lf 8121147495) (lf 124807724630084) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 927836090164428844) (lf 1677910037) (lf 1677910037)) (node (lf 11511308769138242289688) (lf 6420241643651337650206) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1761487) (lf 9371981919621785370682) (lf 1761487) (lf 1761487)) (node (lf 1720444884832141374) (lf 792721504877281294) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88521290481808) (lf 1035930177937129530) (lf 88521290481808) (lf 88521290481808)) (node (lf 42336097181763) (lf 8486466131094915432478) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500754985) (lf 9372081009808703979598) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 846766899965755414) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3514795) (lf 846777896021721124) (lf 598057)) (node (lf 11068532857727317475340) (lf 1144040758250029158) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 1116988373153087534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709681) (lf 124805576917028) (lf 15906709681) (lf 15906709681))) (node (node (lf 1187857) (lf 117656804573212) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 1026922976333217820) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308420) (lf 1135024762163740724) (lf 134155184308420) (lf 134155184308420)) (node (lf 66528440295481) (lf 1044959921408114758) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 95666437619758) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 7600842271570151194654) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769360) (lf 1135020364117164096) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260675) (lf 1153018271159943182) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 138547525812288) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 8412499018511429255212) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016041) (lf 1135043453861691488) (lf 16712016041) (lf 16712016041)) (node (lf 3211569) (lf 891800697484918810) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 855780696961564720) (lf 548899)) (node (lf 15503581351) (lf 963883579015348302) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 9371873825534146887724) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1022421578413490188) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3539315) (lf 1153029268558086192) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1116979577059786780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1035923578652721198) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1022431475628900388) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 86870344597534) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 1144026463994478620) (lf 12416606375) (lf 12416606375)) (node (lf 1777753) (lf 1144016568389730362) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 936836692819181580) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 17044242358287) (lf 112159246352436) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823350956063) (lf 8412553054010376405022) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474179749) (lf 7896134317226884448332) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244303) (lf 828750302298963988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 108864268927046) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1117010364258517078) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 9372062976718496792620) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1022425976594284558) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 972881985733853246) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 95661001654300) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714439) (lf 1135009369000722484) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 1022425978875985968) (lf 8121131061) (lf 8121131061))) (node (node (lf 83572884127876) (lf 1116979578067157022) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287270038) (lf 136347495694364) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14765605018) (lf 8486466146488078221370) (lf 14765605018) (lf 14765605018)) (node (lf 141304224719069) (lf 8117459182130410602508) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819112095) (lf 139647037456436) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047669808) (lf 918821191845249054) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 131407143297191) (lf 9371981929517390020684) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 846761402407534614) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3227993) (lf 972886381901316166) (lf 1368199)) (node (lf 11611234443) (lf 1035953267681312868) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688581) (lf 837765194645454894) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 1022413882503069718) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370651179753903570950) (lf 95666571690012) (lf 140753059151976) (lf 81605370651179753903570950)) (node (lf 26941189365801) (lf 117653515960348) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151123) (lf 1135019264605519924) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 17181728956) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1026915282100977708) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 1695903) (lf 927853678659469376) (lf 1695903) (lf 1695903)) (node (lf 17249067247) (lf 891800696679612430) (lf 17249067247) (lf 17249067247))) (node (node (lf 10805772432) (lf 1135009369739460666) (lf 10805772432) (lf 10805772432)) (node (lf 11953940559313576148996) (lf 1035914782559698974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757233557544) (lf 1144031961552781398) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3162407) (lf 882808891124514838) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3457381) (lf 140750106165284) (lf 1253511)) (node (lf 97318390292621) (lf 1144050653720461432) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 918829987938271278) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248886993) (lf 15235252384) (lf 17248886993) (lf 17248886993))) (node (node (lf 3288473613) (lf 125353251864604) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 134155184144532) (lf 136347495694388) (lf 134155184144532) (lf 134155184144532)) (node (lf 13872496543863466033208) (lf 1022438076188426328) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776339) (lf 963865986695086126) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844155546) (lf 9150368773764572102686) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 811043) (lf 1035945568885194816) (lf 811043) (lf 811043)) (node (lf 3547567) (lf 140750105985038) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 139647037456448) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1135001672419278892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 9372063007504822370404) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 140748227035162) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1044931881311469616) (lf 1335429)) (node (lf 3288670247) (lf 1026933973798649934) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 9298122878036193493036) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 1022435872064864268) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 3424633) (lf 1153042462697816112) (lf 10403029131)) (node (lf 1433647) (lf 94561490010140) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 9371972905825460846638) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 140752723410980) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 927828393583034398) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 1035941170838618140) (lf 16577454265) (lf 16577454265)) (node (lf 12691792317210438467608) (lf 8412634134196832010298) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9187586568371679461560) (lf 7969732107153134878732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288063580369010710) (lf 8926265396) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 69823216607263) (lf 9371783745845017919518) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 963882476886474828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178773) (lf 972865490375082004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3457359) (lf 127555966599272) (lf 303109)) (node (lf 12416589993) (lf 125353251864672) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 918829986595897390) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 140752723230734) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3408255) (lf 936856487249707076) (lf 95117487743115)) (node (lf 131404458762415) (lf 927837185984806940) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 117653516058676) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980582645) (lf 1044959919931719728) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256777027746147745798) (lf 1134993976576671774) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1117018059967332380) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1026922976333529146) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 1153002877996924942) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 918836587625283642) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 9371864810638310735902) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 9298122896727891165262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391773) (lf 103364831658006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 139269) (lf 3277149) (lf 140751448309840) (lf 139269)) (node (lf 12550758563) (lf 1144039658134208517) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 9297996778346138517550) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936169) (lf 1022431474689376278) (lf 17248936169) (lf 17248936169))) (node (node (lf 96216999387275) (lf 102263641554972) (lf 1153049060707205182) (lf 96216999387275)) (node (lf 35737416605713) (lf 136347495333916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836757) (lf 1026933971449659444) (lf 14832836757) (lf 14832836757)) (node (lf 2040055) (lf 1022425980218163268) (lf 2040055) (lf 2040055))) (node (node (lf 12416393367) (lf 1135001672419213317) (lf 12416393367) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 8412490003615593103390) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114521759) (lf 1035940071326974016) (lf 17114521759) (lf 17114521759)) (node (lf 141304359002361) (lf 1044923084010487822) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 112159246352448) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 9298185920734395400222) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 9372062999808240975958) (lf 15638257865) (lf 15638257865)) (node (lf 3375405) (lf 990895282181603350) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3457383) (lf 7969822193439333613606) (lf 1253509)) (node (lf 103915728511141) (lf 1144052852877934716) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 7896134300734210031662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144976) (lf 124808529707088) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10805715087) (lf 136348368306204) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 6442975260) (lf 1532083) (lf 1532083)) (node (lf 65426915254295) (lf 1117019159478976564) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956299961) (lf 140752723869788) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12550660251) (lf 1026916381612605486) (lf 12550660251) (lf 12550660251)) (node (lf 12685099180) (lf 86865713987614) (lf 12685099180) (lf 12685099180)) (node (lf 1859747) (lf 125351037239360) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 1153025967741452302) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 963882479503720524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 9371783753541599313964) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 9372081032898448162936) (lf 909355) (lf 909355)) (node (lf 3522869) (lf 747687708834709540) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 882806692772347960) (lf 1335431)) (node (lf 3825541157) (lf 1117005966346223694) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1116987273641721900) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1022398488803180558) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3539321) (lf 140750106329144) (lf 11476787339)) (node (lf 34637770743823) (lf 927836086473162780) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448523) (lf 9372080992216517935150) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 1022425978204897318) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 86867861291015) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 117654187327516) (lf 12819259559) (lf 12819259559)) (node (lf 14564384921) (lf 9371864826031473524794) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 855787292689154060) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 126452763508788) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911243935) (lf 86867861569566) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 9298122895628379537484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 7231862348601457147924) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3244369) (lf 936853186835775550) (lf 1351813)) (node (lf 3154485291) (lf 136348368306272) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1026916379263402030) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 1022424877485293588) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 3539327) (lf 990900782289879110) (lf 918813498284261508)) (node (lf 105015105872015) (lf 1035923578652311580) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 138546787123252) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072821) (lf 1022431476971077688) (lf 2072821) (lf 2072821))) (node (node (lf 14429642899) (lf 94566925893676) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 1135033558256893980) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810637) (lf 1144016568389992506) (lf 1810637) (lf 1810637)) (node (lf 1139544861982818492) (lf 1153003977508569102) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12819095703) (lf 102263641866298) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9150512888952648220702) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1135020364117311566) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490079) (lf 972865490509299734) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3408225) (lf 6789194542823244169252) (lf 335889)) (node (lf 26941055082509) (lf 1117019160351539302) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 963865983540789294) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248936113) (lf 124805308432410) (lf 17248936113) (lf 17248936113))) (node (node (lf 7600770206283894702214) (lf 112155286536197) (lf 1153042464039993412) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 918836583665713180) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482309) (lf 1144027563506122804) (lf 16443482309) (lf 16443482309)) (node (lf 16577781975) (lf 1044959921273897028) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1144008872412823596) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 9371720695450234617886) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098192) (lf 963883575726948416) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291885304) (lf 846767998940528654) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12013887651) (lf 9060483136) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 9298275992726942973982) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 1144039658134208608) (lf 15638241481) (lf 15638241481)) (node (lf 3359023) (lf 792721505682587674) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384593) (lf 3309929) (lf 1153029267886997542) (lf 1384593)) (node (lf 130304812916909) (lf 837756396002066460) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 9298086850338686091310) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362061512880) (lf 17181728928) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 11879456909) (lf 139646903238684) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 138546787123228) (lf 12550824083) (lf 12550824083)) (node (lf 16577667287) (lf 918836583665762362) (lf 16577667287) (lf 16577667287)) (node (lf 141303956283625) (lf 720657313635139596) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 1135002772669693998) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 1116979577059967006) (lf 138551150198956) (lf 138551150198956)) (node (lf 64328208785445) (lf 139646433230912) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178765) (lf 8117504219226196017166) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266595) (lf 1035940073407561804) (lf 56628003266595) (lf 56628003266595)) (node (lf 7896134315035445444742) (lf 1144008871808335916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1022399588180606988) (lf 1958125) (lf 1958125)) (node (lf 3359035) (lf 1044925284241702948) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p39383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a661a58088a52f21343ccc8a30f314a563c087748ff3043409a47e98ff21fa2949c04d009e0cd2948c6b5111b226444686988fe322a43f8484f9122213a947c8a10f154a36365863909660f943a591b50b414a2e43b8804907b20f43c0c8a30f014a260b1928782060222942c38306594a0e026804f06614a062168710a4ff0414044527d8a461c5251cca371472022293dc7c70ee91de6034877910a149de93b8776a4f305840e75277912220fa93ac2eb011149ce02582ca8f9322443e4527194b22974044526fa1de0eba936c165011149ae17192698c960b1a933c335065a046c0ab8142a4cb14dc2b252638c3e1caa930c6d90c9a1d528d2c5412349497e08181cc90932264424483990ce20e292ec165046e496e0838088a4b3205c4044877911221da8d6c5fd235a201292bc2d1054949561fe85b2a4a722cc3ff87458e3e1d143478350a4a3451c452524f83460722926d1cb0c25492e0e48e7ea49322a442f51fda3fa229a923c85d0ac947361d086530c2614b42238445239a0dca922c8a5106722d441951b18ada46c2921c38f2421490636586390e8548fe07c80dea39b0bf48e6523d8c1a14ba91dc3e90b4148e634f82fd09ce0f540175237839240e291ac17706dd48ce29a86210156450a8d0c39f04a64682918c237069948be3209200a45b1894875522b898212ca914c42b0111489e12682f706e1489621d853f0a5d474691083710a5e0bf417f91d08f5f22843d752238ef201a2910c6110a5d1fe644887f8a43f05dc8f747fd90b61ff23b8c7710fad48763138676a437192c33e5219910a17f290bc629242b11048f452138c960b0a908c71d0d9a1d1a3b5c76b114d483e17b91baa41b094c309520b87c2120a221c4431091482612691aaa40f18cc8755205901a0eca901c3370769480638f8748a3ff020404281c6a3fb1dac42f8564a3f70ff40e551f98c7e1d228fbc3b323eb229c454880ea3e719248bc476d8eda21928e4c39b239147c635f84eaa3570bdc8d551ef85ee0e6c1b651e18c3e47843a151ed8dc6050419a51eb8c520e028f4c6490c25110e44c88b8887f110c21f802ea3cf1c7c39291e5a372478e38f86cb0c721d122d2c56d0b4947868dc872aa3bf1d643aa51dd874a1d528edc22f045216528ecc5730aee0842440c771110217f28ebc72d23ab17f445288b51101474622391d0a3a702940bc91d1888a00ba21ec43d087200ba8e7c3750c660a328e6c2ff005d46d68da88b8a39715d42bb802ea3930bdc1b951c78d9a1d0a8e2c8891059470e31a9178a3831c7c3a251bf8ae21af43158594a37b15c43179178a3771b8c0a0832ea373467c45951b78ee2229439351a185ee46828dac89910e946ce12282a2a1f743ec2fe51b187d216928d7c74b23360a8a8d6c889110946ae1cd836aa3530aa42fd84968e871c7c3a151a78a1a143c2b351a58d7e1ce28d1c165069946860bb8372a33f22d4452519d91121f8a8cdc7e3111222ea8ccc0e501c6008c03e8142a32f0d1c03487fb0ef3221c3bc5195877e10028c9c03f0452075c0fb51918206073a05ec03b04fa02f28c7c1190d4d463601e82fb025d072e37081caa02f13fc353500ba31a402c1139016a31b088c1129026a31700f40ae80888b5f15cc2d78612a313075c0fa518780a20f0421b83fea30b15c42ba83e2a30740f42089044a30308ac114828ca2ff39d42068e76895712ac1e083fea2fb43948bd84050806128c1df8482a2f7107c2108482a1cb12ac8725179849a184a8bbc165086245d27fbc21b04423fda8bac04f045a02228b9c17d06ce45c62968612a2df045c0ae812ea2db220c05f916b849218d48b4c43b0c25459e28386a6a2cb01442128088a2c71d4482e51618ea23e6a8afc2831105457608b812ea2b7220c05f8635051945661af817ca2af03f40e24883807602f2348c6950d221a3c2fe85a3110622a443947c791461f1a8aac1610399208645088208f7b200445487bca2a70e448a8c0cb0331453e21780888bdb17b439688a50ee21ffc44583510bf21a622f6c5ed0be2453634c8351111a2264401514b8a1e158a8a4c17102ea00ba8a3c8b50ffd4516891855ea28712dc21a8466a28342a478f8457215944fe29a913d896e159289dc5430a5d44e6298852ea26f0b441d9510f8c42443a89ac71f072619041228749222a0d52884c56b0d6a186c88451338ae2164a898c6e30d4d44be0f082cd04c544b61c4910ca25710ec29751298e3e0e540b4912784820d5240ac8bf07661dbe3b78814a24b10a43885123a1da2172890c2f70d4d447e39585f106a144762b883e10b35446e359861f0e4d446617b836aa2231c7c88c50ff8e3e44443b888a521fe20043b588b722331d1c3a486830bd61c9a87fc3530d1243fa88bc71f02d214dc8888771114a1ca434186890e8e0d4c88ac8b7222722a440051118e3e1ffc45983530d1e1d1a887c0ab04cd44361788350a2170bdc129836aa213079c2c251078d7e1cea882c33d0761440e2a0873ea20312dc2af50ff86aa17c439350fd8bfa22dc87dc8a9110543e6355861d0e4d43de28986c921eb1abc879c33d0ddd43c61688641071a0ebc3a290ef901a43b645a88b2a1d71afc39f50e981560622873c1670a5d072e2b98651041e16ea0e4c1c900fa072a872c3c1080d438e21a83e90925) (ReplayFast.packedGroup 6 0xf401d8eff1f1a060c2938f989f531b5c225907125c23ea42bd92b5059a0e0c30b803d0d661c749628faa9f531b5c7d492e193c64abc18992df8d761c4a969c24505e24b2e1a891b7a36e1ffa7d4d2b5059a0e0c30b803d00821acc38e8fa9258b1c9c18092c391621dbc1d7528d93a229944c0824505e20d4432285b3255e16bc4028677093a07f44448a250fc6190c1515071a0e244b494652b98ffe201445a888910d2229444285810e5a17f4298844f0866122c4ea528d86f6433a8f2c71d23ca1c9a3ecc03b008217d421986130c92198451284870fb144b636b82f720ff1aec353507180f201ac00b859d042215f23ecc435141117d64e88981048a0bc41a8863d235915f62bd859d0dae01ac00c804100f61aec388851d080641fc2cf90da889715f402092a914aa112c9678959007e26a40f383811d0d112e4f2857d0d4217d42ea8a610b7a01049548a5500d6005c03c897d04224ae44d4844b12b215fe0f392c4889725f431e86a10c1a183c2de856b00ea00ec01f8041051e19cc2438a07089627342bf92d525b515fe2bf8e708897186435a856b0e42091417883510ffe201445a888910d222142c085fd08a2112c70a457f92fa181c3068075002601ac1ce839b14ea24cc06e871f251a28840658e248afb01049548a550afa4b3c32585f50baa29842bf89a913ca256430d85bd0ad61ad42c188690dae47743ec88b514ea0b343ff887111661c7c36586390b4607f483882c3047a094c89689cca0e30e0c8f14f2185e20c122bfd2d30afb25f42bf803f13ca4b0c2be907100824aa452a85f50b7a25f44f289a9258a256401d803f25aa3c8403b91908afb01049548a550bea1754530897d13ca4b0c4d481e712b24b2c03c806b002e08442bf8075007600fc36b92db139a15f4390824505e20a3c1a8860b10121d5440b8a7525bb22fc8f152db85ee093419a8373065a06748aa52cb80824aa452a89a903ce25642bf803b007e4b542be8f2186f60a522bec97d13ca4b0c4e68721048a26a41788351100a22244428041255229540f389590d6a17d42ea8a610c7a16f42b5803b0cb619cc35d92cb0afa3c8296ac07700ea0e6c0e2486f860a21bc44487f48aff4b542bf92cf0c9617d402092a914aa01d4009806b0fb20b3433e92db05ee094c1cc83730c260b1c250817701bd4b6e01f92d986f241ba3ecc9590c3616f42b589a90d6a160c43688990fb2098c11e8241139a4b5e17b839907020daa96ac57f25a74b3c4ac8041255229540f389a8a59f00ec01f82e304920a3a2bfc57f259b00fc80052c58d6a15ac30d82d1047e160c959c26310eb21b444c87d8905b0b44416457fa59a01049548a55258a15fc2be803b007e26a40f3895910ea4b3c95952d18c1619f2967c9e50d7621d44be92c30bea1754530863d00824aa452a856b0076196c96882ef05ee2734390824506a2201444488851e4317f421984870c26281c136845108963c828a6c70f09d921d64d486d712fa279496185f50baa298431e8041255229542b5803b007e1964339828f229a1d5453a86cb10e94536126897d229a24cc1d480cb0a9a2882966c0412552295401d803f1352079c4ac92cd259e4ace959867ca59f1aec4be89e5258617d42ea8a610c7a0b3496792d18dae1a9a967c2ef05ee2734390824506a20a948ce8804a59b01049548a551352079c4ac85f5007600fc339828f052a09341bd514d847a18f41d3914d14ea1a3443a52cb8dae15ac01d803f00821a9c17782f7139a1c8412283510ffe22d443485810c32281c243861125930dec14952c7861a1a9a8a6c39b074e273453a872105e21b2c8a652c580824132961c38d25721b4453a47df916a1f7a2fac5f5007e3a5c2fa804125522954770857b1df14b0610a8ea4a52b4a5403445f58d7617d295fc2af056a0dca95ec069252a02d21d6c30107594aee03a807905d94ae61c1838d14ea4ade3238754a56b00ec01f86792567182c14752b1a4c213f41898718a55f19142da52ad807e01047fc9027a04e15ec80f45f58bea29d436886470e2619e43aa82cd13ca0e0c19b839d074a27344be89a911f71c8412282f1075a0d443a4d147101917d63a48a210c9219dc25a8a430bea1b0c3698a610c721d0c45988b510ba219601e804109da13bc28785310abd20b611f82a28beb1d2451085f50a9e24ca2fac041255229543a48a210c9219e433b84b509821c4428e8a310d9a143c503861914861c7c2b5803d0882184c277823d0a6223ec2b0886310ca2224433882d110a22f495685f50e960e3c4f252ad8e3e119c2fe80ab0c822564171897c8e93123c956864b0cee1d244f252ad92fa123c38f86d70e26279419b838d23f222cc45a880d0e921a0416683ae8e9301d403d874909994aa62b892a890eb1c7c11e824d139a0e4c3a582f1116e444c1a8483590ea226441a52ab85ee0cb23a4ca430982288425a843b0e914aa635c85dd0b251d2631f871f0076010424592a924821d243a18a61071a1b0c2b985d50c8a16d44be86790556184a954c531248f22cc45a9246a54f2224437478b808622843c580cea54b18e42d0477791221ddc0345277a4ee01a2951cb6507262e1293dc06924f607a2950c86d113222aa94fc2b104214a7694492870e294a6e42587a391421e8a943c161250d283e24884f5141d)) (q (ReplayFast.packedGroup 6 0x15f439688a5116a1ffc800838307264adc4f5457d8d3a00f4020844f8a6213ba1d6c44b0d6601ac15386a10ae60104954807700ea0eb44ba89790c2e4ba44c092b7074e073473f43ad889601ac15386a10ae60104954803f075a4adc2278a6513a20e147448ed114b215ec2fa444f871a3b521d6c2a70c1e00fc01d806b08960eb41bc828f059a1acc38e8041255200f41c18e471d2e0c041d7880f1152229c40087272002185c4e043ad8c0e183c34e8075007a00ec01f804100f20a4c71e82ed229a19e2035c3ad1312010495483ad13c201ac03c82a723b21a842b9844b00ea113c4f5857d0e964b6c7d4474b8c1e1a941b986a1089e27ac4b390a91ce115f696a83ad00d6112c02092a913c21ac4153857313c601e48ec86a10fb21d2c966857d1cf90eb615386a10ae6112c1d68e5c9e5338e47018ebb82fe397a72ec0412552113c4cd8961133e26b430b86b11e5138f601e803f125338f474383011d750eb622586b3054e1a8430786a50ae60104954844f075a24a41c1838d06e625d44bc861725c124a601f8e97007a391c1808ec11d9e1acc2b98075002601ac76a839b06be0c5406e8e651cba38dc0c78925221a24a21d6c06b00f24764350860f0d4a01d44c08a59075a467c96d837320e239c28cfd2d51cfd0eb64c08075007e01e4176895d03ce0b4474142a78896010495483ad25620a9c4c487e3a5ce1c744cd8961130a185c358919e854f2624958871d00824aa403a806b003201e403d86d705ee266c4b086170d620e3432092c5133e175432285b5110a16cc33b81fd059a0bb48bc849d07fe264439388ad114e222445487e3101e0a9c1d780cb066e242c1cd91baa58b4ac44b0838d00824aa44cd92b58d624432958c04125521b5c4cd89ad1312185c35892b707060e9c95892c520114ac632386d700d6006403d85d50b6a16cc33b92b109460ffa804c01300ea01ac06e89610e3a005c03c82110e4e3d6445388a9101e402414d83b2a1df43bc1d8510d8c2e4792394c71d0e514006122910c8bfb175436992ae875b112c38e804125521b5c2fe83ad200227844ba89c125ce4ad2800c44b00ea01e430b92cb20020bb44428fa8a597185c359871d12ce26c41c992d2a0031acc38e803b007e4b9c9748727114a229c45a88a90ffe203c1d982cd051e221411e910d13890eb62fe83ad08961acc02092a900ea01e480082ed110a3ea44f08975129a29341c6861f23c93ea630b8fa903ce00fc1c0906e8bfb1b5c1d692c500824aa452c83ad0dae4b142fe89eaa58b01dc03a92b7035e07128b0c26d0c2517f622583ad0bfa185c359871d1302274412282f1070a4b2a2fec6d700ea00fc03c844f13d6260480082ed0bf9400617b807700ea093496a837302ee07121d6c6d708961acc38e8041255201d403c83ad13c225d48008a59071a4ad44e0916105da253444292b98c3e479452652b58c820104954824505e20d4440288091112205c3f188bf23c629342ea92af110a4a360fe82cd0545458601d803f049a0a4c4779047007a00ec1af90d79f363c4c0bf8feea0031c7401e803f256e113c1c189c1048a0bc41a887ff116a20348b083b1060240021d6c6d7089601d401f80790c2e0eb417688850fb20de486b8fa903ce3fea86bc6170ad600fc86b925383ce41ba86bc0170026096c38e895d1282250c49e89510c8e091417883850c7a184c1a8843323591f6630b844f0fb23ea40f392cc9f531acc4a1893d12a23ca61c691e4910b175432286788fb301d403c82ed007e27ac4c085fd92ba0b440f39064889f0e7495b43ada59a112c30b856b0dae1acc38e803b00820eb495b87d913d6259c3208fa913620914178839306a21ffc40288b511122294442872d0bfa14c4219848b13aa114c2278f289f531b5c035801700f20bdc1268fa90baa0844971832c9f530bdc1b989671f5242a61cb8177121d1f6636b92b70c2e1acc38e87d921ae42a42ea8a6512f227141c6919f8c820914868c727233e494a854c71d008242a497390d0a1534ad416692b7008226044e88385251a09b485490b2a1af1b5c95b90d70baa29944bc838d208d435e12682f706e6010495c92c521a3435c2bd90d0a573093417b8373256e4ae241bc889106d1f6636b92b70c2e1acc97292e9130227443ec8385256a16f42fa52e9a3ca4b9e1c6838912c91f6630b856b0e3a01044c089d1070a1f642fa826d215315ec85452e580f201ac00b859d0422185c36b82f7049a0dcc19692e125724b8e38386a6a5c34794962c38d071e05dc48352b993023ea4838c38b02ee24e27d4cfa90af641127d4c04120750eb622586170d661c741c18fa90baa0eb44bc89e320e24b4c4e2507187061acc38e803b007e093414782cd23ee1c9a1d6cfa90b7a0e0c22586170ad61acc38e803b00820eb44b3863d0e9626c412282f125720d423a5c9670c7a0e0c30b871d007600fc126839d051e27ac33986cb11b241c439688a5116a22cc3a55071807601042988539091a27521d6cfa90706112c30b86b323ca0eb47d5c37b20711c96784817f1fc517d630b856b0d661c7401d804113a217d44c0824505e20d4421987ff116a21a445285810e5a14c4227848b14110eb61c186b30e3a00ec01f824d073a0a3c14982cd0cb60d7c8bc88ff1f560eb44078a47115214dc45387249f57) (q (ReplayFast.packedGroup 6 0x27406f52f1823605f21acc2f106b14b9629992bd8c3a1cb295cc62d0d824a961f09132911712dc445529f81f6038a943c6310a8a1ce2933c105038d498e3b6855ea3af1c7412291d6a4771adc38952398eea1f5416e521981ee02228f0c61d0a66479a8e6c5130dd546be1228358a14703e40715077a0ee167c8515199877e100a8bec5bf0dd51f8e35a87e2a2e70bfc91c516d837645ca8adc0332579449e12991cca23f1c7c8d750f18e3a47822f6c71d0bd9438e38e911ea003012c97248b58ae24ae2454d29324cd228e01d916c914300ec8ad48998e3e43c22c9c5710b25225e367923a912314dc81a488f80a245f2445c63b21c5168e2b685a291131c8480047f9808a1fe2443c56d254921fe027929e90fb08dc94348718e42449a436c71d24c521ae026919886ab1c841aa45818ad61602092c035024916862b685a083d700dc0f541ed806e07b20f4c03703d10f4601c83d0879b00e41e643cf80720f3a058c033016102ce01980b2815b00cc05640af806602ba05ac033016904de0228136826b011409a4139808a04e2099c045026504a601a8128819b010c06640d180860342067c043019d035602180d481a7010c0694203808e080a102c047040908060238200825700d409543d380720f4a103c047040d049e01a812687db01241f643ef80920fba1f5c04907d51d1e38f874683ab22a40ea47b791521eda433c8a910d51df645a877c90b722d443847bb916a1eea3b3c8870ecd1f2e44387ca8f0b221c3c24791910e1e42420c8871081209644388248ecb22443b2481b912221f240bc89110351f4e44887d28f4f22443d3479b91221e6a3bdc8170ef51fde40b87f68fbb205c3ee482f90ce20ba3dfc8670f7d1ee643387b890b3222490c48559132225a3f9c8990fe5202e44c886c89a3202c26848479016216240fc80b103d211640588549053202c4224819901620a23f5c85b10fd1f5642d87ea8f9f216c3ea47cd90b61f323b1c8a30ec51f0e45188188f63228c3d8476191421d823e0c8a10f9d1a6644786988efb222c34c44d1908e13420eac7c103a91dee3e181d480d31df403447758ef601a23b9c77500d11da63b9806880231da400847678ece00423b2c76500211d8e3b18010a5df22fc8e051f98e3e47e21a8c72106a10d66390835886a71c841a943578e420d5a396c71d0e591cae38e872aa1f31c7487c45838ad6160a2c2c56b0b094b6602592d89d1318a4744523f809648fa957c573255d3ea63138fa8a4d7092493540bd81fe02f28edc57123b546560289194a39f09348e752ed8c7e471a872c05121c912ae02884aaa31308a48c4516f807a45ba8aec03d22b9457e04b915e8423013c108440380a2100a203c051080d1006028840087ff01441ff440580a210120fac03f03e94bae2a1912a818700ec06140bf807602fa1e1c575078504be01e812e81c3012c07040e5809603922ddc5730b75050e026814281c7012c07140dd8096037206fc04b01bd030601d80c0818b00ec06245958ae216522ccc5710b3116e62b985b88b6f15cc2db45b58ae616d22d9c5730b6507ce01f81f283f700fc0fd41f7807e07da0fcc03f03f10f8e02083e2a2371c7488d45978ae2165a2cdc5710b35128602584a0a15300fc85452a98c464aa2967c629259d476602791d8a30b01048c247618ec20042974c0f320414b9606e809f0142184a971c4030aea1a9a970c6a702424b6a96ec60f0d4d4b6e307860d014e472a83dd0bf0b3e41ea2d1c6390b45128607d84a125b3028406f52d784a60e6416352d58096013c16245fd8ae6083c2fe52d38d72177438852cb8c36079c13152c585ee0e6c8f652558daa19242b985d524a94ae62bb860f03ee0a3a93ec435096e125a8cfc6bb24f93a261758e88a24b0d2c8cf45938d7244942c952b18daa1aec38dc51d0e291c6638c869b0e35494e0b181cea49305640ab8714a36f1b5c9498335065a499c09d919f869202228a6cd8507d235ca868c6d70bce0d2438950a980e2007c0fb50719e163e4c0c29042a01340f47a68491207d3ea632484c10cf93b5635d85210e213a2632484c70cf9397632485e5098a19da404c809102e4b7271ec71d236d22ce122880187262002453d249114d200632087ff8e3a43423fac14d232d1dc63b887fe8fc715ac43487ef0b060c142de83370e251c9e35886170afb1c74393444b8ae617f2158c24d051d01ae2be806b13110a9e36892b680d715f402092a91336112c38e86170d621c9c45288b511661f8c03592cf054e15f44c28379071242d436b82b08fc701ac2be864b135a1b448ee42b18706478c4cf8573056115f603592cf00824aa401f857d13c2250c0f382a725b115f603592cf0afa0a9c1bc8ece8beb0e3c8f2457d889601ac96782a706f24b3c325804125521b5c8ee857d0bea29644e087db871242d22fac03f0bea41bc85a81e7071225023ecc7f50e9722243ed457d8d664b3c02092a907060ac42be86b3007e185c2fa91e520de079c4a845f5807e494c4ae457d94b24ae44a642b18c9617542da82b111090eb68378fa70602427a153c06b04a64b3c96b406b8896010495482a700d60eb44c486a10ae601dc03a899b12c226143f186170d620e144d692b7074e073480443ad80d60a9c225804125520eb435986a10e3a27844b389b10c2e) (ReplayFast.packedGroup 6 0x210e01a8039006e3e7a1eec217040d015e37085ba801f10dc31384c10ae615c49e683dd0982189c324867b001e070402b481b8c8209143ff40578c92130431383dd0cf6003c2b98313046e15c42bb843709664ed43a8841f22f6121c13c80570dca4eea02bc4c1086e19242598573276a107c2048ff6801f15cc1898437276e1124247800f00a212c43a88e331036121c43c9199083e1d7c278850910fa1b9472480450296015c20e84191dd9015e28c885310a21fac420805700be12f4750821b1dd9015e2e680571dd9206e24784370626003c25887511c6608dc2b88577089203fc13c8ce30dca210c8aa8e7d008e107410d85cd103620fc73b8057897a017402b8ef090873a047508ea51c4e088420c80ed0b9a12f43f5884299c715dc2b8823704f203fc21b84b10ea2014418993b70892123c3af91e710fa02240a28ce31d023a847528e27006e088420c80431de1338e34e8237086e12c43a8875f23ce03fc028918b09d611f49db8089028a15dc2b882790892123c0238ce31c6a3b7c7768e9501da00e420a821524ed338e0238437276e08dc02880ff0ea21d7c8f38089083a086c67151e7886e479a671c3130d3a1124247814502ba0584275847d19c600d473b8ef1a4ee03b47124e33846e15c42bb84491dd63a8c778821b083638cc07684bd107e1f4c40d85cd0dca1d7c43c82791d22074c10248798a8a1222007c313046e183c3528437276e123c259804b01f20ad49e0875107524c341b8837504ee45543af86e5224a102473e8e690436173443c88210f82081400781d307da3a321eec4c10c4e10dc324859d07ba12cc0e093cb0ae24f3433d831301f245549e8ce7d279f39a42cf8e74a79b1d44385823b0bd210ac9dd8482a797130421b864907ba12cc0e08627277a19ec11d870b0382184c04f82bd01ba4f2603e834ca77b03e415a900087bb130431383dd086e167427891990a7e120a7fbc1bf035e39e473b8e691ce639f47fb8e671c92389402380390af6052c07687750fd6173a71dcde90b7e377a397c72f0e061d7a1eec59d0c4e130432483dd1c7619ec11d8425277a17a29e3d3070e514f1636591e3236a221a9e1c121005d4ef62b884370ea21d7c35e83f5862e0c348b383f4a77715143af4e3b8ea238ea8ccc41f233149be42a88b89c770f7471d51e78a8a45ea13cc27903e938ee3af8237069a057435f854509d5338e71d8e1f1c7e390c02380ed007249da1fac05125c64664397848287bb01442ce84c10c4e10dc9db864907060cdc3ae875b0e161c0c33d82cd07ba338c89283f51ae6376493791e299c710dc31384c1010203fc17582e70206121c8cc855507524ee49d943dd8a8e167426086490c4e19ec1668051086e4edc1c1833707ba4ef4175912522f614c48f3861719c64eec9ab51e7a3ce1ac49dd872ca3cf374467186b323cd4ef6166859d0706223c29893bc87bb44cc1ee9198a7830ad407c82eca77f1ac48f353bda7761cac393861f18254eee45288b121da1dbc92083af1ae94ee61c08e6ea76f010401d8486a76b15d42aa84028f7b0e4412291530f7a0d52923d24724014ece17b9130a7631a7c1b853afa3721caa9d6c0cb1df54e1e17b9386a7571b5c83f53a9a3721ca290cd219058d4e9e07b80e2a74b1e643d253a3859a02a414853a18c9e184a9cfc0f501894e7632091c0a737063c7a653998fe60c1a9cbc38b272b032c7a6539385ee0cba9c8c22124454e3e3558728a6eb0bdc1ce937526ed4e3617b839d06d94e2e3c2879ca7130bc41a9538787324e161298372a703488c9c053838d8a1d1a9c0c8510a314dfe31983750e754df61078334907b20f4058537b8c3a1caa9bcc11b02854dde36e839d0ea94dd63058372a23f190488f53738c9e1b7c1fe85b2a6e3079c35a8582a6df0e5c3a3536d872e48ba8eec6dd0ca647729b5c2f904214da61248290a6cf092416353658492184a9b1c1e706094d861f2850ca6bf0e04815443f887e184a96ed2dd06e14d76359861f0e594d6e04a802ea6b31acc39653578d661ca2152c0cb0c860a923bec77d11494d563bb878ea6a7032c321927ca6a31aac972534f80fe020c0e3534d83be00ba926c17b02f20d9c926534b810207329a4c6c1083e0f8a9a3c3d509cd1fa63b6889c85bb1fa416e534582d20d4a142c2850c254d0e32a8612a6832154401533f8e8e4cf68918562a22f0e5488b533ba44a14fc0bd9172a67309341b55337914e158a93bd27709794cd61c78746a667185c358872ca663027c072532f8132220a996c61f0af94cae88a8746a653144c2b1532790be21743b590ed0e5a4c962f58742a647072482353218a1e1baa98fd1b90af94c76177907ea637076c0f9531981f60b1a98bc3bf07fd4a9629f92fb254a0f84218852502be13ba931c53325ca12dc93188aea62b15f4928835281af095406b82c6a627415c82984911eb14c461e6881f00d14c3e31586bd0e71216e35685808bc3216c44945938bc2164a1eec62d07ba44ca97bc62b25ed4c3604e80dca6171adc91d84310e294c2635d85210e294c1e3b58894a3af10d48eb53058d5a16fc376530382ba04ba980c09d01c94a9631692a4a5ff463c097505da0ba41643749028a5fb1dd43ea82daa5f714fc1f084e6a5f31d8c3c652f78d7a44ca905c62d24154bd604e923ea5e7)))) (q (q (ReplayFast.packedGroup 6 0x136426a85e92076410c85481fb03ee464c2ce841308be022412e81d1200e40fc07d93fc80ab0c747fe823527ce41049f084091ce2015481e840b2076163c1e886f90bd21b7c2924055a7ce41049f0840900aa1be4281852480ab0c747fe82351ce2015481d858f07a31a9c1e3c1db03ed015618e8ffd046a4f8401f916507923e4c0548e71082640fc07d8f4d011a01547f283c703ee07cc2c4825d07a241c481582710cb214ac30943d1811a4f9c82093e100ca018420480ad0f061dfc3cd928f024e04347dc8505028606340678525091e174c20243c7863a3ff473881db0d4d0156032806100b60154087817f024e1e743c280ad015e09741e381f303a21d9a1e4c31d1ffa00fc9f3904127c201842048e7107923f9404784db09ae40ec82184170816104c0c1845f208a40f481f80af046a01443c18089102e0f442d4812f046a00a48c7858d8b1a07da1e8d40b0af20f441db84c708010f269f0915c863b1f9c7c99409280640ec3c3825f063a1f9c7c99401045e401c0e993e72082018403384d72086117c05a87830efe1f240f583c927c2016c02a812f22ba042c3b0808f1fc9500e3f38f9327ce136c8205401807a4f9c82093e122ca40f420584db20751f9e05493e72082048c3f390712802134c81d54018f0e104c9ee903e8fcf1e1c18e825f27c21f9c9c59403207a102c81d8ff7009a012c7dc8f4d021a0234a00538b80ca0184004800d2715500e18e878727c2014412f87e71fee40ec2048089002a00649f3904100ca018403394030f3a049c0958007021a043c18080ad1f723f9480e87830a0a1f240a18403063207ac0d8859d200e0f2c9fed3fd1e99500e03080670f0a1f2c05a83cb03d51f9e0328067045e08ec803901d03a60c0409593ef03d11e1e18e825f01524f9c820806500c2019c20490452306105c81d83bf09b6134c7c990710f0e1e0c05680b5000e0024224812707c61e742bc87cb03d51e1e05493e72082105c81d84d309b641c47c9804127c2019403384090f361f4c093812b000e00341809403203a17048ba8205200d0c7612f831d208a460c20d8417207e40ec07d8f4d011a0efc9f390410812136ca0094031f2604342bc8fb907c614142619316863b097c0f080a927ce41040308409063a40ec2058413207a40fc07d8f4d011a1e1ca0694110f921f9c3c1829b015a401c83885ad09aa503ca055411a076104c81f840b207a07849f3904100ce10240f581d3200e16b4a0586c1281f19942cd540d863a40ec209903f01f63d34205903d04be4f9c82084090af20f2ca05859d0b5a401c0e993fc8fcf018403387c70fce0b623c3c31d2076104c81f80fb1e9a023412f80610f0e1f243c1940901591e1e03f831d2076104c81f80fb1e9a1e1c006840b207a097c9f3904100ce10240f585790796502c2ce85ad27fa401aa05c07f0bd2131c28e84048f0f0234205903d04be01840339409015a1e0c3c3877f0f921f54a06940b03d55036205903d00c2016c02a806707921d84a05c1d103a6401c2d68211052e0b62a04d3e720824f8426b9043030645747f2431d84be0c74003808d1e9a03ec81f940781524f9c820806500c2136c2698f9320e2410c093845b0f3a1e1405a431d84be02a49f3904100ca018473884db09a61364a008f9320e204340568fb90f061e6c0958301203a0c4618e83110d4d501619186a6a80702a49f3904100c2019c26d84d3280241c400680ad03d61f343c3540181524f9c820806500c2136c2698f9320e24e2e056938b024d4ffe087817f024d4ff603080670536023410180b10f021f429fdc30127e94f869f0904127cf106481f841d27cd4fe6838847727ef025c05f53f580ca019c0f6812b27df1f343cf53e182b23ee428f93ef207e104c81d840d207a466420d90450b5a401c9f0864f0b3a10241fc84d90b52057c7c9810d00de01dc041806500ce39c42e883e309a610dc31386a72086122430981df013200bc08f8fe503ee06047fe812703a61e5c3e08204a7e7023406780af27e31e043c653efa7c24f742519182a7db03049f5c62f0c2609cc2ca53e99f260194030844908ee3c2c838808d024e4e2c05753e59afe35742998d8ca7c3147c9f0903f27ca40ec20b93e7a7ba41129f2c51f27c240fc204931727ba460a9f1c07d09994f86204840d082640f498b903aa7bf0bec01753dd8cde411a9edc08d01a14f66671878ea7af14943849046a7ab1024247840d083240f482083bf27a713f41ff53cd811e02b40b587af8f5e1dfa9e5c09501ea037a3a2d0ed228e1d129dec6a50d420cc29ddc72124ee4ed642c880511761d1293bc68b0d2a48a68e091e7a22a0d428bdc23103ed45ce11981f4a2cf040c8aa4ff7808248a2713c5eb23811cbe950858087eb1a3c1a8400f801e189c26086491c4e19ec1fa81c127790fd626086490c4e389c33d800f086e12cc1fa87030dee3fdc0288237086e184c156872f061a459c97143f5898219243138e270cf6003c1fa8ff7862e0c4c95743f5846e10dc30982ad07ea1cbe040841f05da09bc24343f5886e1d443af8613055a3fdc39783f49fef01443a88437276e223c24485070aaa026435f83a922e61a9a713c23b0e161d443af86bf1c4e3bc42754f9f81d64042778c15d069938d604880ce9c6703b47a34e278e164eea671c7a70265) (ReplayFast.packedGroup 6 0xe3ca3294410ae615c455f910d157951ce5598aaf0d022ae48798ac515821b1419e875f0d7e507453d838f0e8e1b8c89088b90ae615c442a8abf260a2af2a0ec6810a962ae289cc7910f6943ce340854915711a0689c8a7b0d02154456246818d0244e453d86cd15761d0c45b876b21e651cc56150f3a83a1894a2086cd15761a043a188b910aa2acc55790f315821adc2a08738a20f1894883547382ee51caa28d31f0e8550763668681227229ec3a188b9116e1dac55d8855288205dca28941d158551463ae9450a8e75104a0ed2e5283951465598abb0d9a5104560851328a21bba879c51321e51a0689c8a7b0aa22b1431f854f156d19fe34085ff0cfd225e2b68896a8c31d649bb5139a272063427894730ab62b14366947d158651d445290ed28c21d1aa3ed13928f718948d254758882192455d818d28824b9455a862703924cb473f9179152944e6559818d09e251cc2ad84410c922b143668abb119a233c1c781c90e8e22dc45e876b0eda51d489c8ab50c4e49349125139a882233446792e5158618943ae924d158244e4994547588821924a208e7128ea2ad49728ac30c4a1d74309917915820964061851326523c2c22d8566a8eb39c422086492882189c26091c30c262a549968ac30eba150c560852f0906144c1b1904109b21cfaa39cabb031a510446688cf0c8e153455b94710eb21d6c3a88ac3158207242899263156a10ec313947328ea14fc297817b2602472c309836328f33edc8159477832a3d2aa39c43b156613c4a39814328eb05e49125473810601f40ab81591cf2410481191c307560bb480954718c8e4ddaa37c3e920a551b636e9120a8d7472c8905469a02240fc1d59020a3fb47f439654678eda1592a32c6d72241518e21a8492a8c30e3c559545f8c621514875545d8d764ecaa2dc8b910aa1baaa19d0ed24814476360911c8bc3186c19e81e72865168637585e10b4151662a090eaa8af041c1765455a38217dc1a85453867a3c82a28c33d155d513e11a81faa89b10ac1f1544b87d24bb445d88370925511e3ab91a4a8835104a238abd0d6a2abaa23d447158618ac8d294470eba2b0aa24c24106a1511e3598aaea88b090454a5441a8822b02a21c3e1255151063578aaea87f1b84353543d887650ee22283e2a8730f541e1543782ce43faa1ac38f102a4702a19c5830dda50c64338894a85f058c933542da1da4702a15c5370e5550a62b8907ea84f1acc2be542582ee4892a11c43b0905508617793aaa83f0f84277541da44a2ad2a0dc5e700d60222a0cc183031e4fcaa06c06500ce0d14a068128a82f0a841005415860207a2a09c40307fe461c9d0411d823a1a9aa08c09501ea220c05f93cb01ba503e21b865527a91e5640c8794a8071944161448da8061da2242c10d025112062468603090911c624084710c2550363fe879ea817102c1dc812720760f3240ec7cd103950262cf8202a80f18bc2ca54038f461f040998201031a16a614b80dc8a0716a42818402a80318143088488a7fb20643d653fb87720f329fcc7750faa0b629fac3cd103e1e229f5c0830a494fa603e8524a7cf109420253e18d3613aa40bc163102e4f7604081cea7af17fc3048488a7ab18d49b2518388e613aa81dc81f0f41205e0b185248fcf02140e7478ba28e20341d8478781221e2a3b3c0fd24a51c163708651041e16d2261c46d08f6184a199c21f006e01140a4922286570ccc351832a87a3053c08684f5026d0c7629286bb0da61a9a084c4d90d4d0156030806527c24f9c8208055201e042408380f901fe40fc7a68f0b081a104c046903d20764f5426d84d31f2641c482184c308b602bc3c1877f0f364a3c09380cf021604340c681431f71042602a900f021240ec20b8413208a19cc81f410980aa403c9f08041021240fc206841b207a411411c916482130154807867323061c142248055201e102402093e100a202241188ffd0456401c0e98237203a0424785904507a24f9c820806500c2019c26d8f93063a0c049fa812b0b821e5c3ce87c10f0a080c0578297011602347a684a701c11c1602a900f081201049f08051011208c47fe822b200e074c11b901d077e0f449f3904107c6136c2bc8f93063a4fea1e8d3e709a6410218ecf9320864fe40c08fe480ab015481e840d063a40fa02ad3e720820154785810927c2102427e93d687934bfc277431d80aa3c2c9ee8109881239c482291830836105c81f903b020211dc1df83e30d821334252849d27d6031202ac3c9063a3ff401f82cd27c2102402a8029003a042c1e88235011204247a680fb207e104c81d858f280e09740fa4109803a102401f93e1046a0224085802b01524f9c82080c702121c1481e840b2076134c2c793e907c51c169f3904127c2102426187048ec3047c3534705846a00a401584030a4a174c0fb43d1881241148c1841b082e40fc81d84c309464c5a02ac3c9063a3ff49f3904100aa411420b903b09a60f441149045082e40ec8c184090986466498b864f0dc216d2295c10d024d0f468c19045082e40ec1df841b207e014401f93e1081239c404483d107c616442619199262e193c24e861303b200bc12781f289874f9c27e904087a303ec7a68f9327ce410420484c327d24c5c08685051f71015618e8ffd007e4f9c82093e1081208d402a87050d82)) (q (ReplayFast.packedGroup 6 0x181c34e94d329ae39f437494db292e139c39987791de5525e3078633230a11dca4b8e6ca9b739f437486e50d3a53648c2854509d63bc473654d98dca1a7427384ed0e663bc477954d7a99a39e2a6ac4772309534e31994c30c1e15c42b9869d0cde53242f48239298a5234041828f09da534605f8023025d533e0ab9238a99b18cc67b94c305ea1b942b885730d3a090c92981cf010a020c0ad85e91de6532e39984eaa4731a842b985750a1a128c2004cf785ea1b942b885730c6633dc12194b51ed2494c0e780850106056c2f48f830e663bce77c8d559de61ba47604cf79cfe33dc17a86330e661b942b8857304ba39dca6594c122fe39d40248d550ce253242f48e6b1cce020c109823b045e03cc01b85251cda39a428081d31c92052491c8775067a1f340f44d55a9961b94303860d1cfa53347368d55230a122413e867a9aab39dc73d860d0ae215cc2418e7308aa332419e8d550b7e355aa66c60702ca0d3411b867a999315c42b98ccb0b7e3322a65ce771cf61b9430685710aee0214043843108520d340fb8e7d090639cc7368e670af611546aa833d199133de73f87331cf633dc73c42f58a820bd209fc6a10d4a04faa64c5710aee08d40fb54c785d619f2a62d48d2309530e03a807f0202041c45a47eb8fd61dd2a60c5730aea13f420154bf820219f2a5ec29b27f152ee3c080ac91a323444698088a81b01fc04181cf1cfd3df6239899d884e0f8a3bcc2e9047619e217ac99d06ea1a7431987390eba1d64a5d87791efa1de473d940d010648f48ae8e39030a380c14182f305e95036174808300fe181c306860f047608cc33d828f0a5e1a7404b915d017e11dc27747798c1a15cc5a18ad715d62bf43bc8b3c9efb1a747be834d1de205942754f7d8ae215dc0fb94bb05ea4a0c2b8857703ee0bcc01e8b7f1ef94a0e35086a525053df673d949f116a39e433a8cf78aba39da5bfc60d134b14bc4d0c03d1ef90bd6307857304ba26844d189a719ee32f46568cfb134a1b2c31c83892382399c73688b7117a22fc10f91130f6e1efc3b783b3247a0b340b38f85051e44d41a98b7f01520bd40cc8197030e5034075814727f152ee0e48243297352d47b481cf01060554a5bc6a10d4a15cc2bb832f06620e8c10854b580ea01dc0e754b3808200f427754b189de52be09781170a5d52b645b911306a552ae23b84e6a95304bc08a8330a94f0e4c4048888a94b073c73e54a38c1a439aa50c1a5065d527e73d8e030306061472f94811c71090e121816100ea073aa4ed38903020c1a2d8c60d0ae215cc69b8ceb1bb616c48f1549982ca0224a4bc237292d04fe09f8330a92f08cc147549386261c4aa1ac10109994a06350869d085e4a027c2c1751f0950163659434a61308cc0fb4f8582e2472a3bdc6b50af60c12179ce6d1cce0c0471c42439ed249e20ffc2e30cf1078e12181ff03c60bcc3bd4f838d3a13aa7bec117012e472a7bdc1cf02b613aa7b4c07f020603f445a4f6180fe073a529c633234926764ce86330a821a743ae8738933b0dd434e863319de2cbc6bd8d3b133a1ce45298de91ec215440e485291cbd3d860b48f3f8aa22f42529c5731bc2181c36583890c72470445d88b710ee444c9c4888902d232445e882e30a96153c33c8dcb1b7a16f444b499d8ae6378430687330eb237a43bcc6cb071218e48e085b1916e444c87393888a171af439f4323808a0c8c79f44e58ef2145a194c5ff0c0a0b1a191c0471ec238dc0248f7d064616c4a0280491efa011c7b083230b5a3e142d88e370d3e1b0418c91931ed23d742728f83021213747bd94931e6d0c8e0238f6100923df40268e3706520c8c18c8f69133a141428592b11f061b048c993091eba13947c2499d9ed2011c7b080491efa46647bd8a530d761b048c98f5d26123e14272857b1f06267426e9496a61308bca4c4a5380923df48cc8f69008e3d849718087084610949848f8314a6464ca47949b8c5e44ca529cf851ef63d742cc8a52a93310942f444e58d821aec52986e91ef62694272949786023cdaa4ac115025d294e374857b14a5524e180857b1339142e28586a6a9233cdc1808f68a91f075c0f9548d8d7e4a1aa45c0ff110541ce1509072a9130bdc370832ea90f07dc8c982350b6952162cd82352265520e912853f00321a7c99d83d509de52060af915ca8ff03fc0838486a8eb1bdc38186a6a83b189c886c4cb21e703f4244466d8cda19843094abf8206494a54ac62528b11a06557910d21e62b143408ab92882507456086d528ea2af4a3f8a9503ce186ca408ac30c4a1adca2b8abf248222ec87692a70fc6160c17785bd0e22434480b81fb1d2d515e225888528fa08aca2b54818c36079c36a9441223622b445588a5254e1fcc8768583248216f455f864524aa16cc55b84fd0c7e1c64a2883370d1e0c12a3fc6811572507456086d5221a43cc56294410c524dfc561861728fe2afc2b9864524aa1754a3e85b322f22adc25a83e5086618fc24992450af951fe886941d15824dfc56190f3158a490445b876b0e4d4dfe35b937ea8fb19142ea8676a8eb15c435c93b2a83b2acc8798ac50d022ae419e9475117e1dbca0e8a7b071e0ec2a3ac6c527061d0c1c7863f14f6155455b547389da11f4275510d8d022ae455994730eba1aec561910d0a9629ea886d0f3158a) (q (ReplayFast.packedGroup 6 0x7129ecd53502224f62003d28f0f46033c0038132859302049f442c18592182c16055af992a072c6f255ad88765652285c62b0a1556ae45f920088f711ec04b923d2a7d5666acc8482ab531b8c28655a783321efc45e55a5804e00acad1c17d0a5d568607e959f812e220aacec6ab28a1566e12780a6ab3318d44418480ab2f19142d95595834614baac9d0ed25d953d608694f48a57051c29555918a12050aac7c6230b295636374830119c9562e046958aa23b18b488e555b8542556a7b0c0831ec1562e07480ae84e709cc309558983a60802ac3c4c3017d56162168088ab0704b4aa3558188460222abfc0912a7155f60c99538aaf706a40e35579896206b49e55297824e4a5c28c557788ee02faabac18d039155ce3748518a9af0404a6b555b8b3e081a18ec42302c613f418e53f588ae4fd4aad429589960f8a145c28b0c0a0a5218ec31d080555c62788136aadf00a4ab6c58f03ed55ae09b93fd07dd55a69ec9506aacf058ca95555982fe5562ab2c4250805558e2188524aac307cca4d81f6aabf11f405f555d88ee1332aadc0f108ae02baaacc08f015d555e11d8088aaab058ca88c0f7039953d60a3951129e9554e04680e9019d55462ee86230cf10c9e19083270d4d0a9e3ad82a6aa9f108c1ff52c7812a03d405f4317862e4b1aaa6c93b12720222aa5c23b069955262168524aa8f005400e8088aa8b004c00d8088a6f306d49bc411d823a1ff2aa1c42d020a13329e9c42d09464f4a9c5c12f0d76463a3e4c06704be4e2c0f587c90f961e0c3ce80ad000e049aaa0c23b0bd154fe04c809b0c254de62809378aa7b163c1f1553b85420332a47c229291d54e624880ceaa6f063c14d80ccaa6b063c71a54f3806a53caa99c035029e1064a7955318772167c1f641b7836e4c32058c08d08ae02c2a63c629298d54be35f873ca6f305649bc552d81ea220aa95c03b01fa022241ec41301da115c046883d09791ed63da8785015d54a61c2888885731aac2be42af855e0ae43095527836a4de2a92c4f5026909a608783010249098613085f104d11ff60ac850102850d0e0e987cf0ffa1f340f4820105a20d0aa91c0470822167c3ba95218f9e08129c8c0370296011420e9390895b12b496c551f8e661d7aa8ec4b107fd546e2ad84410a5d546610a81d303d9545e11d82330b29545625892f2aa27147435d84ecaa234e94093550f899a5436313848a81c3027c15780e0aa17107c2589316a29f041c8a7550980721054911550781220332a82c1c12001540e5498a7f072629eaa80c28d052603fc05f54ffa30221fc19754fd813a472aa7dc69d078a13b2a7cc45701e202d2a7bc14729eb043409954d58d421a940d581a506695336a668edf08263bb2960d4d525823a52a79d2230f3a049aa78c0f5012a0372a77c03f00760a4aa76c08f015945ee2b8857722f54f7604293dca9d703cc0758e30a9d3151439f54e78a8a0f8aa72c6a50d420cb2a71c15b039d53860aa93bca9bf056ca6ec0fd039d535e23c80bea9ab088410d8e80a99b106c20b8ed8a4f7074c93d5103961616fc584413f8c661a7409f9102a997006c03680bea9831a7427654b9812a0382a58c2c505860e8c9e54ea5a9623adc10b8ea4a963089410d8e98a95f108ca6054a990b220141ab53c980fe4f22a4ec085010e0d32a4ac155281b069c0e24f6980ea3da29e2c1a1033a0cba6edc1352536145a67bc12f09d51f1607492228b63457403789a085eb054ca4a4243a51e033209fc5710ae61a7431982f50dca090c67b8ddb1cfa04fc2f48431085639fc39984e6827f33dc31982431bb639f435086a5010608bca54863305ea04fc1218cf71bb639f4a648e67045e39a40e98047047239ac736821f006e15cc2d8825d1c720bcc0a6941519721f143e383ab281a1f043378759040239dc67982d5278a10343b94ddba972072267bc243027e0bd434e86330b7a33dc73694b51ed2494c0e78ef302b6532a67bc5710ae616c42df8ceb067a35da2d8cced067a35e2121c13f05ea1b941ba86070ae215cc31983370486461473393091cfa33dc2d88d391bb633b46bc86ad0af639cca4e8677084e5312a4ec2f10ae61ccc3ac8e7b1bca0e241d88811101e1fcc889949c8b6318cc12182f50dca4c2473e813f06ea15c42df8e7f1a6e35dc39985b0a61315c42b9823b0bd202141a651858ae215dc9844cf78ae215cc59685bf165516c63ac8e3b071216c2664d1470fdd1de634e84e6827f18cc67b813f0cde469209fccf70ef210b4a6682f50dca183c34e863304ba535c39c8e7d027e05941a6822d046e08cc1098e691cd6399c14781d319921f443e381eb0af653547394cc98ae615d410282010b3e0a6c73a8e25094e100209fce7b085a1b9430691850a4a04fc14194dd0a6a3324a5782f29993183434e8cc908ee52c2a6ec5710ae6537456a85bf15a553767338e6d0ae20bcc19e84db15f2536e2bd8e72827f380ca4f91851cda10b430785710aea1a7412e86751cd60a3c07791931cd2011ca6d83e309de04fc09754db9c06089c216860d0ae615d4224848b0982136c2008e391cea0534208915aa30b10b434e808300ee057c277918508ee19d445a54d9a3264ef2a6bd4cd29a71ccc73f54978092011472a477999ee0bd43bc8087085e109ca6c4779a99a18cc67b82f50dca) (ReplayFast.packedGroup 6 0x58be0eb8210ac5b0eac8215119849a446224ac0c7092958662b69618ac571d840be537d87464df2b14c385048a0d52b13c56d0c762162b12c63b1101588e01683d72909588632a84410c25587e107832cac3b06840e2561b8d1e0c1a132c74b04c95866367888cac2f07f4ae156158c9a1b642da5613807e00ec145402b804e00ac0be5611886e12228b4c62722d1583e1c583b2ac1b02ac3108264ac170e2cb04cfe51f2605fc78556078c422162b02c23705d9580e0c29034ac034f24197447f88de11fc309538587424e12affd53f017d57f61ba9208abf703fc06255f98bfe1824241510b8732442aafbc5bd03c216521fdc05107f600baafac22d042157ce080959ea807083ca01537d8dc24df2af8c0a5012e1222af7c291258e4d9aaf6c13d005d57aea9692f301f64f5a91fc2c3247e0b2aaf4c02701bd579e0b2832aa3b7476c10854858b3652140f955e584a60e7c1b955e3812e030aaf0c6290cf94a36322867b251a4abaae5c20f2b960cd4196802b02ae050aaefc20f0dc21c1419685bd066e1bb204fd30101ca027c1b855dd822a050aaedc43b0c4e4932aecc727114a451c87686b10c2e4c541aa868f0bee4702aebc6170d62160a713c6c50d56203c406876b21da389c2be51c38876470aa54c2450c7a52a2aeac62505b61a6c39d54a98e4252a2ae9c2d1047e4b2aae8c6190ad6079c11f88810fae443aae7c64b04920b8c31482c323260a32abbc8a50bee55daae6c2490c52184aae5c1cb0e0a572621283fea3e718a422091f2ab4f190406595a723813c560558f14ab8f1f7445855c5a63e4702ad6d42724a222229a2c2f1268956961789448a8371794a0d50fd8e3e43f21a1c21f06850c76a57831ca52f053c94b55238436548a2f0c6b50bc143a629a90e8a5c701449714fcf883a3f3a9ecc18f27b1556e10d955aaafb03b4abe559d8d8a5672a9bc0912a6d512e0d781c8a83303a4a0c52778c7e512a2f9c5f324ed21e63188878a54b1b0495248b58c0222d27d7c41d1f5d16460a6859088eb109c23a527f809a49faabfc5432b5909a60a6826888f711e423d556d81da55faa9cc0ed2a7154c620b9530aa4b052ca9240b181da02c2a9ec4452b4950560d181c683c715ac0f153f381d24fca9fdc40f27f5502610d9408a60b087ca0a456f8d8e4c120eac56f03a9545611a956c8b1b08d42c654c3885654f27b4c6011ed14f6e30094c2a5f706e4a8a48978c76225a8efc0e927b509e611882789f3f03b47cf4e3381e638ca443c6c125f5168e36585a28ff3051c3fc487f8d96221a3f2c22b10fd0b6e32391de848703ac16d82430fc92ac63408ab0aa5b0254a9640e181f20382191c043064552e607a94b8a62f107c98b5195883e46528c4c03f2311570e32a80db059543f62b690fd23c544661ce9118a8a71abca2948fb870a23ea9b4c2e326d1570692c88b10e5155de8a38350aadf0e7415354618c8e5182aacc75d26fd504e36e8754a7db17ac2f89228a4db0aa42fd849a9fb308dc936481d820203122ccc6c10b310f4e20b857b017e220c224825d07a620747ec53d38842128c202534d822204da986c6df0b71453e022814b0eed3f6610d857b03d7074c0f54fd38d7216522d5c22f0b561bcc2f4405b81f612a40dc92f280b3000c02c805b0a324a6c09a4fd18caa12ca7e7c2271f9305443bb4fc78c5219ea7d7c1510dd2146a7c4c0ff2b3d3c0607c930c8b230c04095406580ca3f3c20a8fd50b22058c7db45918b22073c7db4e51820a073a3e4c10108f24fda2c8c0651f9e104cae18fd283b71e74094406580ca3f442088fd9081a076c7e945878bfe182c14644758082040423b808900420f8a234c10524a50196032846908e9140e11c914e894b02940518612893b1b04ac7446980ca076e3378fda81330404abb406583b60efc0288041081239447e9841908363f547ec850301320f8c084858708d2047c0328f01012e00bc0ef9501018501967e984191faa0efc204841b1fb202642698fd709b63e241f1857903b63f1c028804100ca01840c287c91f9208e49448fb688d33f4c20c8fd509a63f5c26d8f8900ca01847d78181021e049c3ce878508d23c0422d955888d33f4c20c8fd508363f6404c83bf0812140c728810907c60be42c3805100820bec017953f0b4e13f48cc4099877e10247e984191faa106c7ec85030082394424e847f02120bec028846901324d3224ecfd308323f5426994011fa610647ea83bf08123944313846989fa504a0edc3bf00a201042048e51093a11a47e9841908363f547ec953d0b1e08d4281810909a6076cab793d7280207d421e86350c2511a625284c108d112961df84092a7a11d625295c088d357142049317232a1b7c1df84751ca211a41f0859123264aba2c8c2350b4e184c0ec81f688eb11d42c883e2894b0efc9e9449d877e102472895c71fa6040423b83e32a7a1b042c884cd094a1274a9f93ecab8f0efc02880410812394420c841b1faa3f64a9e858f046a140cab7810903b607d405c802eab8b102426695c3820a3edaae0cfd5083a3f62adfc107099956f625480fb09994f8632484370c4e184a664c2f12a5233241835349a7c213ac27493490a1956ee0bc802ea4ff055493f55b9867a1c9c9839304ab6f0abcadac0f9200156ce21a8462ab63108420053e982b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e046a357778eb25a1a4e3cd09138a3464a46854b1a5e271c289875d1a85314e36b8716938f271468c85450d7e271cb5c8d46938f271468c948d1126152c69786cd0eba350c87a8caa938b35144e28d190c3a3514bbb872b2f0622924e2cd452eee342469c85511a8e27144e38ae90876489429f95951f0a06ec448904306fa0e348b58c52af0715446a3854b1a5e43b4bc0d2ed2ee15dfe3ad9686aeef5ddc69c577d8ed64ccabbdc6c50e855de6091830aaeef14dc57457758d821652bb9c76b0e555dc62a78d24aedf19ec33f86250ebd5db61c78aeea4f7085493d40cd811a0332bb5c27d1f115da635b8738aecf10a4020804b01f23f62bb2c375240d5d8e0ad915caec3189cbafc75f0cf15a2eb458726aebb10dc2608482aeb715c49529017110d5d6606195e304b20dc2babc0232eab01f409757538a26498ab7bd35d03ce5bdc45557518982192490e534384a64d0a233c5fb08cd5d3eaeb92a126655d3609184eeaddb192c12482e32dd95c2e325824905c65c2c14856edadda0b12ba5c10d29e54c1e9838726ad8f186cb6356238c5a588aabec0912af954de0759536a9070084a4148798c1a21e2b41c6232d055c4636697108b4b1b2c2d2567d8c4e59f2b27c60f2c9d4dc630d9370abab1d64aea448d808e1232437c61b26e2079c43757498c4e19e2ba3c5d125715d1630d85bf26e250c42b74c99991232641f48c7eae87059c1a95741885a1332a22c245288959ce36c9672acd318acb3445978ba2165ab9fc4b72b655cf61228350ae77180c8755739a5421cb2b9bc2e31f8d5cd62de84b51f8d5cce1df83e2ae631b04a4d572f85c619eab96c79b0a5507fe314864b03fd5cae32484b2a8c712dca3156838c8a5a0a990c6c125720f842de932109cd59463049650887f192421f4ddb8296376ab94c1d72a2958e630e9638ae4f15ac30c9720ae4b0f8c277572382ce4892b90c7210c82091442c571fadee200ab8ec8550bf15c6e21484eeabdf0924af757198d5a18642c1571784920a32b8ad1950a190b0e124864b05c60b0ab89d53f11455c4631f91c0ae0b1904b82570f84920b12b86c6030c1219e2b85d2c705895c26135827b0c255c1e22380beae0b18fc63f45b78c8a16dab81c24d05d95c060dd92eaadff4fb4ae246558caa4d9236fc6450dbe17442d956fd8c5219e2b7dc35124a21cb2b7cc6030a5d5bde3f98304adeb2fcc88d8ca8ade7013402581c2ade3010401d848aa7334e6445542db8d360b6ab77c02902f95bb6963828eadd74f2c02d8488add310bc26656d5848a5b52b73c4412b991fbe3f78306adcb1c841209607886a581a43ac87525955b8e1788308a9d318c4a7456e185e21b14914c3930c820914914532b872a4cac89456df894a05f2b6ec169072a52b48e056db8c220b1ab6cc0c7059521a68a38868a3371a6c19842a5854a466c9b756d7ab9a3082b6ac643086a2202b69c60b052144ce3119132ada318a414756cfa1da451ca2a56cd8c7e1d0ab65d11306ad5b263148290ac4b15b4b1256c78b7e4dc22d2c6390b492006120861f10015b1612283569ee30e440658f708efb0bc43be9426ad870e44ad654a98ada52a29efc2f927bd43fe1c490fead8305a4b1456bf8c520e9412482e324d615342a893cb05215af686490cf0dd2427aa77c611088a111ca77802e8137030caf1809b0a5d5aee40e95fb0cf95ae631287590e71226619e86c511315ade31093bb8c7e10d49dd56b585a23252aeec1532bb95ace1c6939ca1fb18e487e56b18186578c12c91c8ad5f189439f56ad8746573ab55c2490c520b8caf756a982ee5792b53c649098219ea34cc71f0d3144ee21d817722755926b1f81772c915a961d195de9c7738ec6f2564d89825934b0856998c825a62b51c5710d7a4482b50c2f70732483494991caad3f2cc49998b2aa2d7192c8b5569d85de0d422fcc8030bf11a662f98699111a49642fcc8b928a917ce2fc85f2ad370e3462756998c7e31e2ae0d5c111114ea6320838d27524702906c64b24195a5e30f95c4ab9b192cae6569587120e1464a569382f605e48e556918ca645aab47c88919251ef60b487bcad1b0cf4664568ba3ea0ec2b44c3a728255a1e36e83a7256d591eb238372ad0b0d8c30956838ba219eab40c385070e2daab3fc38706a9584631384c12c2159f62608437090d368e30e8da2acf705a47f15679913e1dbc1d8533985ee0e741ba9338acef06a40e4567582c60732b39c64d0b654d96319813f26c959c61d3832cacdf0e1419e966d8f1654a2b35c6bd0c56166ab34c041007e166ab33c44701855996036802eacc73c248188457205959861c28b72acbb09249b3923f279659728e9d23f0416474ab2fc2530c960b8c96a92cf07324e1c161817b02f2082c8e591d32b9959760eb828eacb710ec2445659a38a118a132c61f265a0b4411f82651159595e1d19402acab1744382512f8c4619ec8978594aca716fc6d756518b7a19ea3fbc7f71161593e35082f7073647240b9929302de472ab26d52d0965592e8e49649a3de591e1268380ac8b17e434a8350ac8716f4b21436f87020dbab21c3370e2d59060bf8f10a8d705e4a35563f82ee4722b1ec6d30b6558ee34f86a30e2d58e621a8858a3af187432191d6ac6f16f43825635809e01442dd563382ce4e1ab18c38b0549) (ReplayFast.packedGroup 6 0x4eb445e88072a52324412482e314a61d646f48389268a478c5e896571bc1294e6bd94051bce294c9d6544985e25152a02cb2f19de062469d8d7b115e1c9c6ee8571275a201ca9497b1192245ac6d253ad917a22bc60f944919de501488d93aca893307c40381891a7622f4a248c91070a5cf4b14868f2d6637a4b438bd128c305a45975449900e062469d88bd23ba37a41c494490d1e470431f8dbd165e44a4a16c54f17a150160c48d3b07124ce29d6cde7272b1d646f4535f87120fd294fc5bb0b6a0f04ae4525782ce5b12904c2f111121accb8f51bb846a07d2152c2fd04ae0dca0c4c18926be4e1a0c4c2a50736062460f8d7b19220b4494f91bb2792581493c900ea377495c6f38cef165e32449048de90c82062460f8d7b05a208fc152935f253e290451f82f7239246ec12c82571b961b34b5988bb0e964674ae9960d054637746d281fd0d7a588caf6832aa4af32449048de90312307c6bd929f226d48262a882a4a26f190489b91f5101a1a0ca1642a59af62f440c48c1f03924d7c9c38c9105a24a7c15285731ce237841ce863d280a37a2152d3951af62f445978189183e07249af938719220b4411f82f7253e51841b9839d1bd2190415291691b4a58343eb92090fbe4eb40639256a41335ec3118625241237729d6d169165e0624309966727590a9632286491bc236f436582a4a75b062460f861322d211046d28dbd01564eb2a30cd7b17a22cbc0e48189183e3244168935f253e1814305825906ba403c7f2948b2b6a582c7a682f5031e51829cacd7b17a22cbc0c48c1f03924d7c9c38c9105a20bdc1b88e6f1fc64034302860b04b2522cada87251e965edc0c782f51f6d4d7e0c48c1f148228fc0bb817b02f22f448e58b2f26be0d9c1af8d7b03920e64bde8c90a6bf4d7c6f48a3f148205e40bd91cb02ee2f4494f8189039240acbda83631bce1894bdf843b0a8645a49f0920d2bd636f49ca8c90af7f05dc59781c9253e062460f8da52bc602ac785546183923ee29afc177253e0624a3081c926bd5ef6168900d1f123c047848f4b0156032c6d293e11b795ee636e86a6adff1afc9d9560f87b213ba98fd31f267347e49008747248236f432086cd1bc232448fd8dcaa53f4a7c64882f71af64ce46f4838f2d522f4299cd339031251841c053a38c7646c299cd6ff253f35ec1c58bd1071a46f62a88de8a2331b34a284189965e44646ee91bd1bce0dd428585310c5e15c41268d7b23564ce417b910b17a237a41b88c9102ce5ee445b88bf0f6e1dbc0c493a32c1d46f66bd979517a244646ee862f0ae2290451f91bd071e0e2c6f49127192146f6bca81c9253e5ed46f491bd0e9e411a8dec24d05ee0dcc88c8ddd0a5a46f2bddc6c10ec15ed639187410ebe411a94fc723073a0e646f4875f19225e545e88d7b165e072488c8ddd0ae233bc8f997b91b7a22dc065876b1eb25ec49ab80e329724a7c6d2853127ae531abd8c5390c3a4d62bcac24d2c7d446688c83752f2a1d7c3238629049a290451f839d05ee0dcc296817902f6472c8bc5795a2320dd412697952c7e2f42bcacd7b031a07249049795073a411abcac38b2f6148266f38de90e4e229487692432f0a372c2a38dbca23344646f4920922163244bda8de70e4e22948769794af735e148f98dbcaf6f06340e48f90af6b18cca2c57b3812e00ba9dfc617277d5bfe8858c90ab574964ad5468d8d2e1a34343957787124fb69f696ff2aee15f2bd8d1dd19215ebe1c38d7aaf5b4944b9e526d8c86032c936521d8c8e48728fec6170a6612dc8fe57ab8b7e225abd4c87124a21c9a2d0c6c907d218ec2d051f5a65a47d489b51cd8d924732bd3c42508014da63149368adab1c84b6a57a582d20d5aadfc6772b7e19e2bd1c61109055e863af9750af3f423c2bd9064a4cb14dc93288a7266521fe2df887eaf3b0e24ae245a18b7e1682692c645255e5d840fe8d24af3705dc895579984ce03bc1315797843e575ab52c6a90d3e5a92bcac64126da48041c68ba4af270e3491757918d9a2c92bc7d1b924015e361c88354af130e4c9005771872a0d521fad2010e8e17dc1fa561f8bd219faaecc8bb26d9519e1688260a76b519c40353af8e3e18fc21a93b4a67f0e246bd51d7871257628d9c53923ad351eb1492510571351632591689a731a7c34d961e9a5f199c3094d25859a46ca68cc62724193426313862918091fae35d87148b271ae432386d10b2517363f585cc99570e3c99f4b918846100a574d7890a7e34646928ae90a8e34ba574cae90a9a351a574cd392ee22e446558d452f1214fc68c861d15d214dc68493af24855e2669c8ae919563514bb881c906f62242692cd251a7212dc6558d4515d25e24932578b813a05f2bc4c61d15d214dc6a1d77310bd32ae31291a51a12350c65555518daa1c5a6a1d77117221d643ae8d471a860cf4bc352d3878a139a92ed2fd0446089437645938c461774aa892d30b2619dc92e8712a3fb1ac48fe5787871e43bc9c15785871e47e2bc0c61d0a721caaaabc42f2aad5dc62318d38938f0cf435786ec88c75dc44e384630a6a2ba24e2c51321e9118e2a58d2f138e15446a392ed117a1db44e286bf2f0222ec8e28435096e157c287851309ce350c1e284630c2a5e0e3ae91a4af0315044e249c7938e43b468c89c50a9634bc35f85452d72)) (q (ReplayFast.packedGroup 6 0x483c1168077069a00f4020951293874e6439649bda7be44c241ac88b106a225a4dbc5e50bce02224c3c89715d11a1e3ae948c88c71a1c4e78463137201bc039850f0a8e11042a6852513a616e44df8051009e012c4db85330c9212cc25a855f08962174a198ae88d0f118c4dc801d003611042a785412b4516e63248051009610dc915446388c626fc28789870b72273c6de86870d0614746f489bd1386157c430885d109243b427c92ed07d2372a4e1c9bf0a66270a2dcc463130e1ae44df8051009e143c315851d137a37a46f385310e721c2437a8757257216e44e989b715d244de21a92769bcf379c2af4de9896e270a6f3c85d21da4bb4a2389d29b7b261c23189bf0a1e498c4e1d443136d261e23189bf0a1e272c4e18dbd139e1aac93189b7257216f46f386eb112a1dac46b853726ae261a6f3c6c50d8e372e4e9864d15d136f62a0930e9387272c4e186af130d270e03780730a4a272c23189bf0a1e270c4e79263136e4ae42de854913a635ee362945b1bc1270e4e1875913a5270e23189cb137e143c3628de1117222f442a876d0dd616f495c89b7220214d446b446380a2013c28789c31af6118c4e78dbd0eb219bc3ae89d30b6e272c57486ad0d8a37842df945a9b7b118c4e7848f00e601b46bd948d0999118e4e186b100a2013c2878dcb13a6118c6de89cb0d8a378445c88550dd616f42df930d15d136f64e1804f089636f45744463891e01cc4e189bf00de013c292855b089636f42314dcb80da01bc028864d15d2372c3ad851d137a0fa42a881cd20a5372e03780731b4b15242924d7b938626fc2878d7b139e1ac46e589cb1b4a22ac452885521da37844e9864d15d21b1c8be4de18c7e5dea6d2cda51385372e4e18d7b139e013c2258ae91b7a1d6c35889bf0a1e498c4db921d0c4e16f46e58873112e14744de4dcb8c2e1ac4433876b0b024ccc1e28531284536f64df89d3248222dc3b58da5a66614dc46b4d7b9af6274c6d286b70a825ae26d2c7590c9a123c03880730bd2523431286472b7d35ee287863f28f61d744e586c50e8622e44d9885521ea261a326c64d0db258d269dd05109224152692c651041e4a7c9b24cef8baa58f2648c38d226d307e35b946488c31b8c17c86a688a711842298858965f0e5cad34a53817e0314314953e94830144ac04a3f8c221814b78482f8c661cfa3b8c1fd2db11a5645b911311721fcc45d874b254e186c12082f12b4a1ad40f3937104c60c14bcc83090712161420b82250fe9177ea9487712ba516ae32087fe892b18cc1ba824d27621cfa249c45509250f261af832e86a70e2434a41b3865a06cc19841899af60f2424a8de70a86372c6f481891a7644ac677816705e20d4c92c88bf26710f260c48d3b19de0bc41e4835124b222fc6e593391bd10f2667784951bce307c09f86251b4a372c6f48b2f14a620bc0c48d3b148228fc11e85f10bee17ec1228c910c964d9417196211b7a1afc8d285410bbe5bb414781fd2e26020403e81010cf616f41e496831bc2478c8da85a2879350ec2d583c88bbf150435f864b26ca111c22282e30bbe464c16182c51a4a5dbc0e084a09a4b08d4a6181f709de139c014815f025d177e2a08625234a1afc09f81ef03e200bc692867b0bbe545427784e7025a046480b85249a4b078417884b50cde55841e295b308ca060c0c28353100649643f988bf06121a0c8e04c1f9b4a372c6f484951bce062469d8c1f048218849dd8dbd272a3494a165395892a51ec6f34f3f8842100a6eec75923b9372e24a8de717a31d64a3d4495831234ec79f8c1f0c3e372c6488495275a2f4224ac5510929372e24a8551092a47740c48d3b165e3cfc60f82410c3e2f449ca88771bba372a9cac805115a5e948dec6890af937763a884949b9712542a48dcb031234ec5978bd102d23cfc60f82410e421d342a68dbd272a50146f0856d0c76225cb0385bd1b4a4ae46ee97a91af746f46bd5405892a15245e886531e7e307c30f81891a76090459785b50b7610941ff953d0a621cac45291472f4a0bbcae5539583fa46c41078de0a3631b3c9d14f3f892a2cbc0c48d3b272a50146d285390e5622b44528877228e3cfc648855117a205a4bd7835506a615241d285f70d1e0b0c6e5854d03fa083c6de91b11bc13cfe79f8494a80b1254a028f3f192150166bd91bd092a5a442a881c9074a39c279fcf3f272a062469d93adad8633ba9cac61d1b4a185c6ee84950a924a928eac8bb25d946f60c48d3b070e0e248de8bd09c7b48f42978441088a111c2ad93df2f711a56ad291152e211a4e2b5861723aa1c9a342ce3d06ad17b634986850d161a542f6533f848a5e3298fc5730ae217a2692cd2524b222fc9ca81891a760e5499c4d25831234ec6bd838728c221c224accef031234ec24a85f10bd637a46bd83890d1a185c6ee861d1b4a1c8c17886b30d320d4436186cb100a37848ce96550ba2349464844959bd2062469d933f092920e69539370892b37a424a86391bc2190464896551bba1ac498f44959bd21c8c0c48d3b0ffe08f42fd82450482324460f862905c64eb44528de921da47043668dcb23c637843258a5310721d7c33e84b50396083c8fd83e5058a12546de53ada84e33ba8f3c3890fff1ffc9d6868923cd4eb68e086830ffd294e6778d7b031234ec59794051bce) (q (ReplayFast.packedGroup 6 0x97c7084c2f8b7a173e30086072ebd003e2de86070c02003c33c85cf0ebd1dee61785bf1859173e2e785bd0c02181c00786790cf624a4386877b0e4e270e4f789eb052a35fc66091850c2e0cdc3078601115a47144e18bff27b60a3c89280a9098a13246b493e5228635724e1c8ab0fe61ac434e81e713851dee2de86010c0e003c33c870d1252173c33d83370d3a44fc8c1877b007a13b28c1c04105291dee2e7833712521dec89fc6a10d4a4a4c1c1968a8ef71dec2de86010c0e003c8c285cf0cf6449408291808ef716f43008607001e19e438685cf0cf624a42138d410ef64cca6a0c69d0a62139a3bdc6070c0216f4007867b084e02048c285cf0ef645548c049c3aef213b23bdc8ad238a181c30085bd001e19ec26484c5084e19e438691850d3a24a42e786b10c2e12d419b964f0ef644fc6a08cd11386347a89fc69d19be34ac4e1c4ed05e2048c4e14d418c2e183c300973f228615ec054828f06f23a1a3bdc8ab0fe622b48e2861719e634fc6e08da905e21decad945cf8b7a1804303800f0cf219ec494857114b229742e7870d1b02350414ac5710aea109c14a91249a8315c467a86b3066e183c352869d09da139c091853122de1ca445588b10fe61dbc18382f11a820dcc753c3830761173e2de86010c0e5d7c007c00f227e3a9c2b985cf0b7a180430386771d9e041c11b85710aea1a74a7f8ef11d2e15ec7708041084e0f8c7ec91829d4f16f43008607227e19dc0078237059a24a42b885730aee37b46c08def0d564a64774859f1d4e08440ff8c2b265a22c43b79202a53315c452e8a59020e08dc35086a50ae61a7421092711fb2533c971513f801e1d7a3d9c57114b20b3417382eb192e30ac99688b10ede0ebc1c2838b1a82593c5ec47659b0e16fc6c545cf94ce16fc539400f859a0cdc49486010d3a07ac0078041007a01ac1dec70d09d907ae35086a50ae227bc52e81e3a5260e0c049d2c30e4d003e1a591850b7a1b9411b82cd066e24a42b89433010210249d6825d05c64764960800f1b0233d464b85cf11f621ec6a087c72c9e455473381eb1cd1003e11b89290b7a46141a58df128664eb417191d9066e185c358800f059a4a642be400f8c2e02043868337198235fc635800f1a1e024ca13400f8ae6003c6c340938ae6361c45881e3115e1db4452914711561fcc456863d13d227b435886170e3a1a942b4869d05e25b0c122888906ae0c1c5d488590706024c087812323da35d4b0c83bd09da1d941ed87b30a9e35740b5913f1ad1003e386834b230a1a8430786a52c9e45540078e69066a0dcc2cf811b0286142473a53ad859a0cdc9d694a119822ffc0f383051a1e399cb27925ea9434a6439353ad8ae24eb2a19d12510fa0bac9dc53ad9b0233d461586b3265a4a66458876f076937de99695c72ba537c630386010cee4a040839124925316f435086070ae218042b9869d1be229dc53a8df50b7e37dc49486770cf243443899281020e4a62494c92919f94b5e35086a50ae615dc19787e527794606a6d8e66925315c46f885731bea16fc6fb85bd0c1e180496b8929066e46141a59181051a57b474351819b1a29d42b88df1059a39bc92f964f1a9a23ec1828c9f05c630c2494c69d0d421c5c8c0917b1252057c55f84d705ea04bc5a2949f2866008ca4551819b1a29d453b85711be21a84303860f0d4a180433d842d1cde058ca508105011207349d6964f193e35341c285df18623b148c0940d0661582e3078601051e0b8c17491d8801f15c42b985751cce39a42bd859f1ce639d420f9195001e0f8a96bc5711be215cc6fa85bf1bee29d41bd964f03922f8cb0591850e1a399c2bd8e7325ae0c54189835f1c9239a472f818f0b3e389473a84b123294b5e8c28a7506f6593c5f183811b1a183c3008e710716327c17192d6ac1715c41bd86a10d4a582c1af832f065a0bd48c982f2ac171a842de85711be215cc6fa85bf1bee1a7438b923d295e135c73a82f30b3e464c73456079d2a097c70d55ed9be2079c61855ebae721602ae5cee31dae115c70952d38a624b4a96bc28f0c0e1a741bd92d7270d56d6ada8cc09d6b1ccc75a55b583ce3a5275cce971d72097c70e55a7845e4762ad1c6a10d4a1a740d381a125c156062b985752f4d52860b180f70d421a940e681ab294154560828e7c9d830ddc8ae93869c8f15c42b98ef91d2e3b047238301267106ce35286a1065a0d7c04e81b3275a0ea2a19c6a10c1e1a9430085730aee50caa88c6a10d4a0ad4159832ca9ff15c42bb8277046207d2a7ed1d90392181c30783a3296e069416354618d421a94196833102aa069c303860f07525444162545ba6f214baa2ac325058d3da67b49154a88f079c74b52d7a2de4b5ca3992c6a86753fc9de542dab2a07223ecc1c5065a069c198430585e21ad412081e725961f641824edd9d2615ec76e5423885213aaa02c1031cf94eee09f837aa763046ca7e52198c0e183c90c91d8a75b181c3078209058948ae2b8922aa73310bc98f53958a7e489421d86270906122c265959ea67333ec67a85bf19f14c365a18b3b0b7e2d02962c64b25ad4a7e7f781831e2544c68988f9aa4571b049d9520f8a1a0f942d2517d820658122d2d241236a1692898c1851e2537a630f82b886db591c1b64de7805a08342004dcb8702442a6dec39b258a) (ReplayFast.packedGroup 6 0x173ca60c0ff04fa5dacb02938706f94b260078ecc9c8f050472392c58e1e5302723c1410476391a1e4c3c9258a4b22723c5710ae61a7472385e8a943383476384571d954f9621585e8a5930504007860f0c02461498492c906f23b32962c3c90282003c2b88601230a0d241a592c527ca09741bc8ecd1d0e179494c927103ce26ba9f2c3c9028218043079185001e4b149648141001e18044af837925323b32962c60f0c024f9414792c4a7cb040c17583791cdd4b161bc8ecd0e163b3a52dd2cf12b90f260a0800f0d421a941e48399270e4a4c8b78a5b24f2050400785710c0215cc34e8e7d04764a64a5085e8a5330d2c385941a94b7181c2b886010ae6020417392c501ee03ec73e867d0e1655021e4c141001e15c42b983c904ba296c04092992a821c2c1c08e6f0c0e18048be81050cf94a6630386011cfa45f4082867a94b709741c08a5aa357380c735825f1ccd296e30791ab22aa39ba49dc5770aea01d4b3243c982820f2452d91851275296e0b086a10c1e1a9411b925f23b20e6c8e4819d833a0cd249dc60f0c020a3c4ae964f03910f260a0800f0c1e15c430085771cfa39bc11d838126120f240fb828e879305041a5800f1cfa08ec303860d0c020bac339867100d626dc8b2964f0096260c259893b1c4a032c51441418c1e18040a08a5b253239bc1e493cf851e0e021e4ca5b1cde0f249e7814114b639bc1e4800f1cfa1a84352837b270e569c9f28330a94310ac72343c980764a0c35086a50aee15d404b802f06f6046c1e453cf94b639bc01d837b14b64a64007860f0d4a15c41b99387294233d467e8383188a4f3c3938e6b02620c944528e690f760a6c0cd54a1ac9e2e0aa30c6c72b7150ce1178210a7cb0bd417953cf8d421a942b98577065e4ef41cc8211045e39f2405c80b1156446a94cc00f25324b5c52d81410d421a941c0827d2c160cb41bd835f05ea0bcc7948ada9d773aec71c53b988624c7a961c22b23b14a1620694f294b715cc2bb928525ae040c0aa8a5b0456084417192c306fa4e1c9d6c19d03894b0e942800f25333b343388ece94b74a1496b81550d421a9452d832c94af1a843528a5706614a1694286a10d4a4a641978a5782aa0724a5a81cf2c9e020403f8a56a5330c940e48f61296d4a1635092758d4a49261968331034e072290cc08100fe4c7a901c21f04463a0a0a0c14122f653242e74e47886213b20a0c6a10d3a0504a64871694af4a0ca308325243105060a092830c0e180452b867b25ae0564290823094af00fc94186a10c0e15c430085770d3a17942f391bb0e12531c33e80891253492496b41418b8a49d40a045c58d421a7438b866f0e2905060078e7d0cde39fa007c6a10ae61a742de8929001e050438b850f0b8a295c25a8e472406379439388af0eda159a93ac03f085a4a0c35086a5020a058c04482290fb1480e34e85bd0d421c5c21692750d421a942b8857703ea462403f9202a4eb10b435086a50ae215dc0fb919327b6480e041832d066230bca0693ce83671a843528331250615dc2ba81b3023600ba723c6a10b7a003c34e81410e2e295c38986752506183430786011c8e11a49dc828f13423f4626b852e9c8f391c35085bd001e1a740a0871708d2295a723c6a10d3a16f400781410b8a1c5c72384d323013ba6741857b1d59391e73786a10b7a003c34e81410e2e295c21687130cea183c2b886010aea0e041478bf11aab11dc1f14bf18d3a13ba52bc9290b8a0504350869d0b7a003c38b92830c0e183435285710c0215d433d92d702b2295c61782311aaa010426d83e309a6122405480ff01120ba4172822b065a296c7338e4705e62fc2723c6b103ce33041328c44846315c42bb803f046249d40fa4d558c0e18042de867b250618342b985771aaa08ac10882e305ce54440448fd1135a4edc523895d144a079c50484b71d1d355696b86a10d4a0cb452d9180985f15cc2ba85050805296e081940c94af1a842de800f0d3a050429087168eeb3a042bd8e9c8b8b0504350869d0b7a003c38b85211252003c2b881410d421a742de8ddf0b8a360438b86070d4a18043ba867b059a4b5c0ac8a57185621b4458876f1c8e15c42b98577045649c4173821094af0ba417592708b8b15c42e247758ae2050400789290eea1acc67a47cd8c3a1ece299872a8eeb1a842de869d0e2e15c46ef84b50ae2143c2b3885f0ed6171439441418b7a05042e745c58a6e2cea0a0c00f0ae205046f785bd0b8a1d7c77945c58ae205046f785730b7a003c6c092d71bda171c2e289290d421a940ac8c2f0f6649c417382eb23b24a143ba47b38c0e1804216875f0ced1dd62b985711bda325c31e8d81059a1aac52d8a5718560bb430f932d047e039c3d988ad06820cf43a5919d0eea098c41687cd2a3130be2b886ab0d421a9417482e5045630ac64b832d070647d20a0c00f12521a8435285730c2e30bc16681411be61d9415c88b10ede35541158e47865a0e0c1d94d558ae605046f985bd001e480c617928325ae3ba430386010ebe19dc7238d55020e054cac24ee9a9fe1d7c76741418b7e003c61792d70ebe05045f0929902aa39fa0a0c5bd0c02181c33b85bf0ae615c42ba81411bae3b3ca7f8e970af63b8421383e32332130477483e91b894a660c6925f1cfd480e53285bf14dd460eb298db0a27f)))) (q (q (ReplayFast.packedGroup 6 0xc161de85770ae2003c09f813b0d3a1d7486881f50c021a84303860d069611d43b286772502041c93895452a8e0bb48c883052d4226b43bdc1e71ccd0c161a5800f0eba18043038677250215c434e90d1020e49c423a8337059a1dec6f889d1060a26b23bdc9af060a274a3b2c13b077a0d2c34e800f0c021d7439d813f0eca3b048be8e7e8ecb003c09d875d0bca53149624569aa8a220a23ac69d001e1d74868813f0d4225744af8df10bca4a7473f43bd801e04ec3ae86010c0e19f41de81051cfd0ef609d800f0eba0ef20f5c4310365078e2b98c2d1812306460783e92b9504ee09d81eb067e39f40f181eb067e4c2473f800f1cde1ccc73d866f1cee39b423a8189067a33ca23ac6a10d4a157473c843108e9147e11d9398836708e498f413b827606cc33a81eb077b0cfc73f41b3801e04fc09d85bd03d6181c3008677067e0ef40d987331cdd06ce73b85730ae24c3430686011cf6157473c851f0a6a12240d9451f9cf6183430095fb1f12120c72f818109b638e21dec5710ae638ea0d9c5710ae6460c6d5413b8ae6003c09d81b3027e1dec0f585710aee0cfc0fc91aa8367180400781eb0c0e16f433d813b027e031423b81b3067f49e40e781550392020ca5b41b38ae215dc0fc91808277003c2de86010c0e19ec0f581e3027e06cc09d833f08f2031219fc1e303d606cc09d800f027e0ef20d9c571001e16f430086070cf229640f5813f0d421a942bb81f52312020c119832d066250347378733036648f209dc5710c0e18042de867b001e19e46ef833f0982370c2b984c90aea10046f78ded14b215a428f8eaf0b3e0fa474c8dd1027645d4754833d267104ee350813a8a3f003c09f8571185615cc6f68a5d14b21a84168825f192e384c2cf83e90a3e381a2b4c00f027e15c461585731bda297452c86a11d063a34168859f07d2325c740851f9ba20824044813b8276147c286433f8ae215d46d5899d067e3814745845f1d0e1ccc749433f827e15c46158573067e38343998e190a6a4c3219fc25f1d5a3aac22f8eb483d7078c007813f0c0e15c430085730aee020403f81f50bd207ac19f867b0202132c0828569235630aa2b4c5710aea02041f18577027e01fc0fa85730ef6460c77485691c0a02ac98645698af644fa19fc0810ae615c403f85e90aee003c09f81f50c0e183430080ff020e19dc19f845328fe460c2b48edd0e66160c2bd8ec68b073a3c70284571d1515a62b4857b08aa3a3a2b4ce1108b63b62229c60d0ae218042ba94e709120f8a19fc0810ae615c403f85e90c02181c083867705ce476407c80ff02060b34007813f0ad237b46158c97047e18f46fc8e031c4a39a41508e6f07661ccc43c88131cf6114c6d54295867a23ea0f5c0810ae615c403f85e9280a02042b9857100fe17a430386012a2a19ea0f1c00f027e15c42bb8d8b0ae636043b281e303d646ec6c386c70d5a2ffc4f489ed052a160c9848cc103ce4dc4ba28e8f1d063a44953833f01e6106444d925d1cce0a5cad38a568b07078c2b88d8b0ae636043b281eb0d421a94218954108eb4c7c041822f0a4a14041984295801e04fc2b885771b1615cc6c0876503c607ac8dd8bff0cde511c66041eb8ae6361c36385711b021ab4007813f17fe186c30386010cf63adc33c81eb052a143c375889b254e160c12f8ecd1c361ccc1ded59f24790a56007813f17fe07ac2b88577052a3a540fa808329490a5609f8bff03d61a7412f8ecd1c361ccca5580c483d715c42bb807f020207d4b0341e38ae615c46c08765028250140a085730ae236043b28e7d039e49e40aa92d6828315c42b982390bd219c404291911cfd003e2b885730d3a05041de823b03d6078c6c685711b02185c4f589ef077a050400786070c020d2c4db870f0e1633042e7867d052a4f6c4e1847517fd173e16682eb05ce2ffc63581e726e208fc95944759a824d721e4c1bd01c50ef61de81e30282003c2b88d8117fe4614ada43bd83c627ac1e4964f0282003c1de43c9801e0dec76643bd9ed239f20f1c1e30ebe0ef40078ef8877b078c984814083d717a49f284311de213b20f1c1e314ee0f240a086070c0207ac385929901fe52fa0f5c14106960d241e4800f0c0e15c4300869d03d63b34a60867b0cf211d41de41eb82820d2c1a483c9001e181c3008ecd26065304011867b03d60404aa341eb8102132405f41e38792050400781e30b9e38ac0f58ecb1c8e53047664ecb884e10b46a08ef51d93535c011930283d70d240ae86070ae2180434e94db03d619ec33c84750e1a139a0f5c03b066e0b3407f81eb224938ae0a083c903c6173c1a4815d007615c42ba869d0bca1c3ca6d84e708ea0f8c72380ff298226dc8b2804b0b7228a47658ec9092238aaa6dc15d2606008caa394d701fe391a2e7c5cf259308ec77845cf8c0e180477882372ebd078e1e481410c0e15c42ba85cf29b64f94964951907c6078c11b9760aa33181c30084270cf609f41ed95fa83c705042e794db27ca0f2401d83370d42181c35285710aea1a741f194732ec2059416680ff1fb2078c93853e58ae215cc11d93e4a9b7173c1e481410ae215d434e8349069611d472394c1259210ac38794cfa8e60f8a723c6070c0219ec385867c8b9f0f240a086070c021a7472392c90b9e53041de86788b9f391c96483c90282) (q (ReplayFast.packedGroup 6 0x394c08681ed1c220acc09281b101e64b5c75642b380c63af42b8857706023a2c7638231850607e20f6c0051ca6043410d8ed900c63af40a6857101e206c4092830129b23a2a0d8c10d008a3b640318ebd029a00d42b985750f2e1e743d192230812103476b95710805001610d8ed900c63af40a680350ae601341e882310ff61e7415980051c5a010c3b987c703623a2c1808269024a3984085800d03d207b41ee8e1104be3ab456a83451bda37e21eec5770aea00ecbd941b184363b6415983d1000a38b4031917b1d5a010c75e814d006a15c42bb919303f23a7412e94bc800b086c76c82b304621e741e8804d00c63af40a680350ae215dc0d88ead000a3a2c01f93b11cc2464ca6481f91d8e3a7476f825d0506391c708878106390016118879d03623ab410d8ed905660f4402680631d7a053401a830104d204947308005001a4ec43b9803b0f8e384412f81e88363018c75e917b1d1609a473081b12a223c02159c0631d7a039c07980ed01e23ab47168e111ce61f6404a81a51d3a0acc06e4231843608c41ee43e784560acc8ec43dd84363b641e880631d7a053401a86070c02488c024804700863b5c74e8e2d07ba021c21291d9056619ea1eec03504363b641e880631d7a053491180431c5a012476b85730aea12c420043d1881210642068df11db50c7604780ef0159086e7398105067d018e7398063040b041493c419d856a06da031ce7324f20c74756821b040a018c11887810d421a9407e80f71c2238b41e8808d015a05fc730819d03910816091820500ea01b407e80f72b460722102c16104363a7418e8ead042e08c40238205006a58740e28e61034e06ac7298e2d028e4d54a9b43d18ae215dc12e825f22e63a2a18ec7651ce508c676c80f301da03c47568e2d1c223504763421b840a3b6411691d9043603cc0768ead056638b2102c4090409086e11883191ca6051c11691d906263b4471d80350c0e183c91187a91caa086a118c22d23b20a5c1898ed10632394c2b8857704621ea43c8831d1d5a0acc7168195019a034c708848f092209e476b8e8b2b02088476f431d8ae208748c98e8a84630c4c76883191ca608b48ec86070c1e3954a7b8ead058e064410e82251ce639847458edf01ee4bec01f8ed722ee0f4476d40638c0e183c3d28063045a0c641898e5523b2394c768821ba9ee3a3416381911ce6398407b9414840f08ec3879398840b15c42b98ed90832533476d870f2a81018e74e83dd062a3b443e886a50ae215cc2ba820500c6053c7398edb063a06a43fe8ed70046081c76f870f08625502103d55b0b3e38b410380f70b51081618a8ed10fa200d4118821b07ce3b7c10281d3230a3a2a102d417040a0804716859f052e06f407184b11dad0f9e11883151da2055c02387d10476461474581d3282e08047168297053206f406e8ead00260254aa28e11081238ac3b9421b842e086c7568ded1dbd08c60ab804d01020f9c10a82171d1608c475643e781ce020418a8ed1008e1f442b885730ee6173c76f9541230a1c3c7458edb03a61064a0b8ed901f638b21eece9d008e1f443d280350d421a942b9869d1ca6051c08694f7026e13c47408ead042e3a34741808101ce386497187731c5a3b5c14d83e707b93a360a3810d026e13c435086a50ae61a74042816525c63b6c1e88ed69c331a8435285730d3a020407380fb25c638643b94e83831a07347394e81831a459c7394e55846e0c4c8ec831905663b447298e2d032a53da723c04704361dca71dc047008a3a7418c8e528fb307f471d8103066e1a8435287d89c770cdca704e2b81e203a476c8e2d0096140a70cced9081a3b5a6fcc5bf1dbd173e20485cf082237c66178ed69bdb19c47704dd186f607140d583729a83025405e4c2d8d6a1acc6144c19a7760dda5ffc81523c52976303860f28aa569a52bc9e126e2250a4f6c22f273127a6303860f0096013c165417382e6013c303860f073e49cc0b9c6a502e5274e07b93e8938739240c78e24925300f42bb8575013a045c01748fb84825bea43cce4d1cb6167c72a48698ef63b8a409c5710aea3df23bdceed0b3e3a823b2c1612321173e20b841d1db5160e76b857b1d1905ce0b995e488eb3be4770857b1d2d0c168c08e7c82e705bc0b991ca83c706ac8aa413b8e1608ec350869d253a391a007c00f0d42181c300813b0eba078c4f789eb060a19e46f8923a860b003c09f81e317fe27ac4f785710aee04ec34e875d21a207d430386010bca0c1433e8475224a040475c44758c0e1804007813b0eba0c1433e85e5027e078c5ff89eb0ae236042bb869d21a207d423a927f0ef6330223ac1e3001e1a842de813f17fe15c46c086a5065e4ef41c195a70732343c66083bda6e221a4ad24305827617942de857103c63604007813f17fe186c4f589ef0d3a1d743508cc10b9e26dc892892883c715dc2b8800f027e04ec34e875d21a207d430086a10c0e18341de830525064b5c98587130e2a056461794c50ce611d44db947f01fe03e417384b3001e1d74350930b298a1a7438a8c2f0aee15c409f90d103ea15cc0f18ded1b8636acae583e9256237420f1c6a10d3a1c4c2de857303c6160c67c8cd119be572c1f492b119d1078e95881e28b0715fc0f3858318e911d630685710c0200ec52c895d135a4edc0f385831411) (ReplayFast.packedGroup 6 0x2443c680d500ba033c3c7879b0f4e37e46ff804d25b621f408a8e0b029a37f206acd55020a010406a82972586381c2cf82a11c1e5254700878d018e1a8435285730d3a06bc495925f02b64b823f3c1a31d0103566aa80c7008238043c6809101aa1e3c3cd87a71bf237fc02692db021604540938dfc8f1b04140c9818f1c1e52546ff40d387ca034c07480eb0fce35543398e0881a715c42ba842b07c611241f2878d0f061e3cac587e7102604146aa86731c1239640698e73831a39c272cc2970536569c70347e78ae215d421583e3018e181c30687e68f1b15c42ba842b07c611241f280c70c0e18343c6818d27e639643f3c4b31c2a11f471d88e52a5608e411787e71d620a6c7504e599aaa19bc70e4df98a5604446fe95251ce51e361f280c71cb237e43c6808d0fce3a0640981051ce11e3606383e51bf239642b8857508560f8c22486a10ae603443c68781015e1f9c082866f22aa0734041919f0bd139ce26d8e169ce338ec0e347e78ae215d421583e30c0e183430784b31c2a11f44728e3b156e1f9ca954df9885601046fc4e598856010414b95a71cb23a8414d8df91d61396614b95a71aaa19cc72c80331c0e0a6c7044e599cb2041414b95a700863a647388e9b04463954b3a8ea29ce304148aa4e59820a010c14d86731cb245547544e5984323954b3a8eb29cab103c7e4477f8ae215d473b84271aaa0f8c70184490066023407480af0f061dfc94780d1052e3954ad38e69053619cc7354e558f36010c73e8411107639e426d8e390a56392472a8e6d029a089c3bb4e55863239a415083151ce120ee20887d300863f3c73691851cce08848a78e49062a0c64738955b1cd112ee1f280bd018e181c30684b5096612ec41d80051cf6134c1f285710aea2c5472c8e550b7a10aca738e619c322c6a72cce7907ca1a84724850d09ea2c4272ac573162e15c458a86a10d3a39f49e885bf16320c6438b483b800a20ec729ce3f0c1a565471d91569c7f15c42ba8b0388fa20fe9ee83e2907702f425d924f000a0f943068607018e12d425988e500824b6c41d86a10d3a1a94b3b92e090770f9435084db022a143458884e11dde13d472c44bb87ca103405e8005107620fc25d493b8ae215d434e942307c520fe298860d07ca181c06384b5096600142b886010aea20fc24483e3160610a422d8e170aba2c4a41fc5310c1a12d4297860d07ca181c06384b311ca268441f80048977183430380c7096a12cc07685710aea397c25d8ded1c9223944d08e39127610a41f184490a561e7442084bc927714c47c144bb8a6203b425a860d0ae218042ba84891c060f8c046845b015e10a43c48e791052157425d483b8a62528a3f3c22f058902f6002860d017a1f9c49d8e3f0a5d1e1e07680c70ae646548cc848f0976142441d89c30f0d38fe6aa86070ae215d426984e108fa283c1f180811cde031413e8fc69277397c7018ebb0306138473d47e7817a00143f3923d09c20014063860d0c1e029c02086a10d4a1a7471f812125c224ec723c06f039d38fe0638041009a4b6c09e81c89c7715c42ba8085010601f40b18e3b07c51f9e05e800501fa15c42ba923d08fa1f9c1f14e3b8d3a0f6c275815b2a8e04ba716d2790e2d35562b88575084e355270cc6b10c2e57aa6f6c04d02360f720a9c5710aea109c40983e31cf611dc70c40bd82a600142b885750d3a02f4213881307c613ac23b8ded1c5738e473d8e19830a380a6f6c1a3285d02f692780bc907f068c2b885750d3a20fc1f18ded0c1a180426981631c3137e6350869d047206cc338929d00de497a41fc081010a505205ec1530086001430685710c0215d471c8e7701da37e421484d3295e4de41f1917f1cea392422484892be212440a38e6f017a39ac715883f097938ae01a85710aee1ddc109821d03ee399a6fcc1530d3a37b629484ea941f15c42ba869d0856533a0a9c0c7000a010435086070c1a15c430085750d3a136c08b84e102a637e473c8e7b1cee283c8e589a12be2380c1f1845b0856107c73e84b31cea45bc2488e6d0e2e1ba46c84a0f9cee39e406386070c1a01340288ded1c9212cc5078e749bf3138430685710c0215d40ad81a31bf20f8c70cd157091137e60ad81a32695054e26d85710ae615d421383e308ee37e48ca85710aee384473c8e031cea03a4207916f1cda05448ae808302a607dc7248e670b8a13d4199931f10a255cc73e4e1182b6068c9334df98ae215d421384c107c502b69f880ac9bdb1a8402680510a193506025935a8f8f56540e34005800a38fc739815b29ba35040028e3f1ce61f1c76384d702b6464430786010a8237b46f8d185279d37b6350860f0c021a7438b94c9279d350673989298c1a50b2121c29d04851f1e3e38e728ff7057caa447c78f8e001471f86070ae218042b9815b0ff63b1c30695952a3e3b823fdc1c723fe4d3c08181050fb317a433d47c79ce6173e2a881c88b5304548e543d18ae215cc8814345835a072219fc47910390ace0ad8e508437012c49441b18ae615d479f4005800a39ca031c50f09d900160028e1101fa0cfa002c1b1000a05fc7308e7300c606840e4406380c606c4002821b02fe398473994e50d421a94a7e93c5269d086e73981ed82060cfa0d8c0631d7a088c10f8ead22f63a2a002c21b1db2018c75e814d000a))) (q (ReplayFast.packedGroup 6 0x39ec22d81831615049673e8e77083638e40928e0301e203540ab814d029e39b4bb38e7882af02d473383e71cd2074c0238e7d044200dc02087730f32055c9ff8e5e82af0f9c73480f9009615dc2ba809d276200bc724810b0919049671c86070c0204940a6814f1cda39e4bb3867a824b012c2ba857700820254017810b01ea38e473b8e7d016a399c11086a50d3a06940798e6b07ce39a40e981b7052e0ad40de93b11cbe4afc2088157024a1e5c3ce87c10f9650240f48e7504ba107c6179473273d055e1798e6f046e055c13e834d0eba0de2208c1812abe39ea0dec3e70d421a9419a41b787ce012c2ba85770082025401780f50d421a9406e81bd024206dc19a41a5a58e39f405a8e67044200dc73b841b034a1dcc3cc804b0aea15dc0208095005e042c71c847d1f0604a4179976701a906962b885750d3a01240228e751c92107c61794ce816b39f405a917b01a902d68c285710aee02d412e81f8816b39b41138573094e39d420880490ae215d421383e30892355470180b509b638e48bd8153029a39ac077915a816b15c42ba842707c6204c34e84eb04364892059c0bd034a39fa004c4db1c7215c42ba83e30892380c02084530f3a1e143e580b5016603bc0048e6b260a5d9c73644539c72012c30786010ae614ac2c88e491cda30bc0ac949922ea4f4455342078476462a095cd55084e19cc0d98e031cd603bc2b8857507c6112426d82071c7239b40a9814d016a1e0c3cd812b29920bca0d9c5710aee09748dd91aa834b001402086a10d3a069422980d1085606ca3bdc4bb07c5114e0028453034a1a7440984eb1aaa38dc10d8ef71c3a060c73244bb8c1a1804886419f8aee15d40258095033d114e0028453034b058c72881a4894f129c8ca41a589a6136c49d80410c1a18040d28488833f067c01741a581fa058c2bb85751c6e012c04a802f038e067e35281a5033e0482229c00508a61dec34e84bb0ae215d421583e300821a8434e80d30e2a04ec2dc88e48ef703443bd80048977204c15984ea88a7114c25d877b820a204c34e8f7a8977114c4098163020a18343e34453891e010430686a50c0215dc2ba845309b6134c49d84891c6e012c9e58095034a067c9e1445380821a8434e93dd01a206ce069871502c204ec03681ce81a7181c30081b30cf9034630386010ced02f600280bd01a2034c002860d0ae218042ba84530976056c27093dd07c6537424444bb897607222e3c6a10d4a1a7403680fd25c112ee35281a3035e1a840d480c700821a7425d929325c112ee34e84bb1c7e13aa25dc4d30c1a18042b8857508520f8c3b3848888a700141598813020a080634e925309d5034e2b9848f232a1a842b885751cea124473b8427102635541f18e03089200cc074958b0f061e6c42780d309b639e420782011c92143427a914f02962c8c10985190b8e1b9498f8e7c84031f4c70180e90066010c063883b1cfa19cc52e8e6b1cd20a6c10b82011caa074c73691851ccd034e306869d1c7213ac295945b1c91034605e800501a2034c73a84530ae215d420f83e3089215cc8cc80510d3a39dca5785091cf2392420c84bb08fa51cc73d89a10aba1e1c72f44bb889218343008e030912562c27087832e5a38e2229c5710aea114c73a40d3800a15c42ba80d3084e204c0828d5507c6112425d8e131ce64fca25dc5710aea114e21383e30ae613048ca40d3818e001402086a10d4a15cc34e84bb08a601448cc80d3295e1424507877a88a7031c303860d0ae212cc58a860d0c0e031c25985710aea001425d842b07c61dfc229853f1c75114e002842b0ae223942ba83e30b7a18347fb952b283a114c2988e608eff031c303860f047208bc7578e9f058a0a6c55b44bb8c0e180425d815b0b87464433d44bb9ca6031c3bf8e411dce15c42ba883f1c2600d425d841b0c1a181c06384b301da010c2b886010ae61124244958b09a62c5c58a87831dca170c0a787768eff010435086a50ae215cc2ba869d00a2107c8cc83e3295e1424a39877ba49e4b8225dc5710ae615d434e8ee3083e46641f194af0a12112472b80d31c8651cc2958e150f3a1e14ac540d38c1a15cc8ca91990aaa15c42ba841f07c6180427090f31ce1034605e80c7000a010435086070c1a15c430085730d3a0f9425d877f01a603442598eed0ef6136c58b8b1511ca16fc58c87170cf64f7443e477b81a6034430683e50c0e031c259860f0ae6390c3c98ed30ef61f9c4348ea105960a8463d47e78632395c0ca94f48ef73b4c72180351dda104430683e50c0e031c25980431d7e089c0a6877b1d6253ac14e83ab25f91dee75f8e431dda010435085710ae61a748bd8e8f0602336466b89930ef616fc1158cdb0e2e10a494447938c1a181c06384b30ae615dc06a87e510d22c5a06ac6070c0219ea068c5710aea1a742138813020a0f8c22480d127e6063406a967509d503560ad80d10ae215d421383e308924fcc0c6926681a3355408280431c36104406a8e0901d60894068879302aa4eb23c9cd551bfe38446fe878d828e5d2a068c0eb084e35540208e0101a237fc0c795350f1e1e6c3d38df881a33804048822501d610440828043018e013493f815525b6042c08a8dfd29e6053470591750466381c702829b03a60344a0487cf0f2503566aa8e1b084e031c02087e71c02) (q (ReplayFast.packedGroup 6 0x34e20d3c6bd2cd10696027804b0c221824165419f883e5cca0b7c16f05fe57920cec03300861f12064d30527de09a2030c05d18d60e1c62c405d872a0e3c623405380c21b04573805d01922bbc0298adc81932b9435d8aeb0192144c2a48ae281932b7435f8aed0d762bac563833d0d822b9c35486170afa22ac42a856f15d222b441b919d0c8e1a6c87a86f10d9216f457196730b6a155c382937307ca07f453f8ab115c20e2c93640618d762baa02ec6bf15d9014e56386c5067a1aa4adc872715d222ac452885521da1bb4b5985bd0e0a2ac2006c06100a63924006803b01ce1a8434e9279039e072492980850106056c98f8125033e1c54338805c80c3014c00680e7000a15c42bb8e5b00c2395c07680f31c42393c04a83e704f239341e98e4a80c3014c724800d01ce00141e2869d033a11e40648060833b014c72480e724a60bca064c1632a86153c0e34061856613b202fc1a50009014e02f805301ce00141e2869d24a613b202fc20100a50176a758e2901da3ac2029c00d01ce1a843528061001a067472f811100a6008c0d340539cbe003401d80e70ae215dc02e8e2501d6024473582790ce6399c02f805300a206c421081b70685017e2bb803b0c0e15d4027802f1cde09f423d881c80a7001473a83b91cfa014c02f80391cd24f440e980110ec620643e895310192080a0cec00d000a0f142b885730aee067473b81bd07ba017402780511c4a03ac73582790ce60c149e88a4e837b0014006819d1cee1f2408b81a5878a2fc20cec0e701da03cc7128e6b033a06f2059c4a30349018673b80ed01e6389473583e70165017601d85770aea3502006c21b0822003407780e91c5239ac07381e90441003696b821b01d2039c00683e724f23892006d2d708fa19cc20883430362086c074805d00c2017c073800508a6123473c8e6927a239d41dc84f507de55ac413800d2a4112368aa867529aa38da229d2d7043603a407386a10d4a39242298e2086871a841a1850c88fb086c07780e901e2039c73b8e311d624b5c1f386a10d4a114e0f183348823086c20880f11cee03bc55f8eb08823039c929821b01de39ac33a8e7e85e700141e287788437086c7098e0305e652bc0d68dfb01da38540d88343884248e2179c21b1c2615cc2ba834303620bcc20343438436384ca578e030ae615d48ff840124720bce2588e1501da37ea110d4fb0009086e701821b068a37ea10dc21b1bfe380c07380ed01d638547048221039e19cc70d8dfd0d421a74042816102c648e48bd8e0b0e2e385cac68e04844303ac7048e0309ea2afc70b421b9c0608060ad80e7039d07a60ad81ad038d02ce19a8095056a02ca0dbcfd925ad06ce00283c50b06167c3ba41a78c1a535c29741a58ae615d4ad841a187720faa0abc05d0265054e00283c50c1a1a744d284ee825b151c292412b821e53ca092c5c5263d0456303860f0ae615dc116821122ea0c4c0839318821701342d440f58092011c74f40bd8426476496040b383820372004c6a10d4a15cc2bb8211057e0cba002c009068a001405e80090166045407a85710aea072458180bd000a00240858e1f1bf605fc0d18e22822b03d4409810b1c3e07240c6811502aa53d471041158c0e18042e140f5821603d4100410b8c1a138407a95951ce103d62b8857501021dea059c009000a15c42ba842b07c602cc27084bb29c502d60888dda816700140598009016a03d4338810b00821a84303860f0d4a283c08a82c72b4e0cb208ac1c9034e0684ad185c71c8d03d6215810b0aea15c41f1857309a61c2425d85e9045e39c40d794e4816b02cc002842b0ae215d41f180090082183430080f7016a03d408a84d302c612240cf81cc822b00140598009016a03d421585710aea0f8c34e853f09d503d607b804b085619c42b8857507c6183430786a50c02056c10d84e11fee1224a968235027e374414640b58cde02ca004c0b3017a001434e8e25001202d4338810b01ea204c09584ea82171c2c9f240f5800a02cc05e8e25016a38e47368009085616f434e80f5263e1c243ae8a0f09d606cc298810b2992399a085c60f0ae218040f08301051e2fbc70c8bec81eb39b47358e771c7205342ba857108560f8c02580410c1a18042bb822f046a39a473382f301ea39e42698489012a00bc085812906861e7a07ac0471cd603cc71c80350a1e106450781b324f502d62b88575001210ac1f1804b00821834300857709b6138473c80b51cee122420c80f5012a00bc0858115025a39247fb94c90296084c11782391cce39a4735803703a603cc24640b58cde00260928675084e03ec6aa8813016a399c34e91ab02ae38e427581530011055e409860d043614ba092c0d5024a39dc02580410aee15d40ab80f11c060254017811525ae049402585750aee010473b815701e2380c04a802f022a392426d8e7909c239ec2ae83e701f21a842b982372316107c73a93d10a1a13d46e44157816a399c1f38e6903a603e409284db1cf2086c73e8e770836088401b804b008215dc2ba81571c060254017810b022a39240a5848c82af39a402384db1cf239f473b841b1cce088401b8157244621440d28e6d09c23ebc2ae8e7a834b39f47338e69006e055c0e982372316107ca918e7482af136c73c81511cda08dc8c5841f27a20f6c72f857309c2) (ReplayFast.packedGroup 6 0x10436286cd12f6544c4b7479f80c61e7c1c9838912cd1e7e031879f12ca09344b3838f2c7e241a3cfc38d072e26c4126963f121d1e4e03181c512d226343c9838d13a91e4e23e89fb0c2e1acc03189690c8256b44da87272b8a229436690ed0efe27d23c6c64519dd16ae12285aa8f0f11f44cd45978c46165a3c2d0ed00c64b9c917477f9b7a19049b6890f071a48023bdc3931111165e01f80410b2d1de6313862912891dd68a390ed072a0fd2392c62700d51a56518854b126506f631281bc894f094c1cc9402889f00f401d80df8e4a3e42031c3dd089e018c06f92cf12b1037e12e838080c7113c06f804100c600f4a898a31094e22dc88988bb10ee26a446186bb0dca00c401f910b139a0bc4967895904821a5452a83510b32166c2e98383072a16f43028a611266225c2d196171441129e03180df248217f4530444f8ef2129c3bc80630d76010401e8775089e4cca3bac0df114a43b49208775259e25423bcc0630d76010401e951301be00ec30f87750ef24904516899f0d9a4bb488d8743143222b445785f7255259f4953874b0eda29344ff910903ce099c22b886514751de60208063116e1dac88d87272552266a3bac5fd00c51d8e0fe844a8ca701049548a54894f018c02092a9094d171e022878c8b531b4c2ea871089771ac497244a7a59e2532233c4572149114e1c08f14825b0e24ad2406381be00f4020807900f6071425d857908ce1b1409680630b7a17a4967894507ba281c2e38de113e2114c27485312e9e079c4c6445380ee01ec2d44063838a04b425d84670d5a037c362803d00821c144ff85bf248222e42e38855140e1bac35f8062825b0f7409685bd0976119c2df84530ca601dc03a803b007e010403c807b094e4b3c3b1893f133e4dcc4688525132a02ac2898f2b0af63c5a3b1c4670ca64d4445290ed115a1d2c25d812d0b7e16f406f86c50e0a1d0c4a885f703ce443c47944a78976119c09685bf0b7a129a229c4bb08ce04b432985bf0b7a129c2df85bd01be4d4445290ed1bc2114a2c8cde123724d42096c65301be119c36284bb259e16440968de1128e0f7451085332e9e079c4c841b183ce5d3a096c0df08ce1b1425d92cf0b2249043a3838307ba04b429881b114c22544ba781e7133d06c603b803d008201e403d91fb0a4a06c427645918b8e0f742c889588ca712ec23386ad07ba290c329812d0a624af445692a70ec6265c9b892cf12951d8e25d84670b7a16fc3828a3a8ca728443b18a3b2c6e037c1ee8a430d8a194a3b1c0df07ba290c36285bf0ca737842e3c6ad007a010445c88b710aa1dac37593330a1e14c427445c3a202448c6f045a9a3f614922c8c8bb11724a9c42a86ad007a01049b886eb0a1e13b435f89a88b07094c9c382f723f6083c37095c31151119e0e28a0301be062423384b7143a12ec1ee92cf12a629a42999333115e1ee42a7892d11ee445c4e4963321d1119e0e284bb03120f74967895314d2280c2999333115a1d2c8e286191346079c47b910f0156119a25dc4bb08fa294225dc4bb08fa28da25dc47d0b22071406f807900f627ec96784bb129a17a42c185a914a9160e03b80750076160a2d4c6ab26a222ac452885521da47346f08a2b23f628522c8c5bd0977010401f8599146e29440e289fb00ee01d401d92cf129a12ec52a85838d7e52cc47781cf01563c4c3998f0889774d4445290ed01be49043828a4c894f1c14530448d8c7e5142229c7051431071601d80412cfa01d401d804100f614fc21d950f0901037e06f864b001e07142298a08838b037c23e81c514b111f601f80410d8211ee311859a88a714fc51f9168838b037c1ee8a7501be291c52d81c500ee01d401d872308a612dc512854f11fe071c055875f1e2504b603b803d008201ec09684e888a7291c93288fe87a715ac94842ff83ce3c520e2c0df148e1aec0e28a75007a010427684ef0a1e14c429f85631412217c30e9772838b1aec0e240df81be114c17f8559125a00f402083d309d214c406f82ff0ab2247427686a90d821afc48589251266185c39688ab10aa154c48d85130d9243d448742ff87ba11ec22980df007a010417f84e90aa213b4298853f122e247435488c512264af445691c524664b3c481447b81be154449944538d76037c01e80410aa213b4277891d0a1e14c42a0853f1266244c30e8279a66e1caa06fc03d0082037c13c86bb08f909e60098015031a037c0be854900ee00f4020807b0a4a09e427440df874a11ec22980df0ca600f401f8041091a1aec368875511b214dc276850f0e12158c2cc885f2efa2782246c47b08a6037c03b803d008201ec2a48525244a13b4360854d13aa23644ec89e1096e499223ec52909dd11ee06f89dc88a7037c4f283dd8d7e07162a094b281bf063403b8075038a0f740c6826901be0e942a0807900ee0d349678379082227244c2833d203510461c3902a87bb00f402084e907a709a417fc07700f6369206fc65300ee01d401e80150026010403d8253074209e427482ff0ffa14942a980df09de0b1c34f9231065d0bfe01e80410d3613ba13cc077007a010403d85490a5214949c2869f09d909a63ad91dc84373f949cd8fb884073e64b208fea8403187c47d40ad811a03a405680cc83d315ac44087d7259506f63ae9768836f21d49b841b1869a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c4c083790e4e257445588a50c5221548a386ed2a521b244e88a330076152c16689390716024a009c07900ee07141a6844f0026005c23e89e0802f005c2de8579006226c4a3886710cc600ec4a1880b14ad00ee01d803f0561005e00b81431361005e36e864700ee005400b89e30b66156401ec39d05ee5644197401780c6005c03c859d042200f20a1c01913c200c630b806312ce56b40318967072215444874019807e01042cc4013807e010400c8599038a01e403b834d089e004c00c8031002e018c108897b14a2185c01e89c9070a56b201ec6dd073a4aaa018c06312f6191c03d85730b2e1b642d98a510e4e22b4452874b228e574ca948953139218a48bc839d05ee12ac284832e80330714031807900ee0d34227801312f600ec01f85bd08fa29442bf872712a6229431491472a52272412694710ce20a3a009c6b300f201ec19e80190af2185c39388ad115622c495387f310aa1dbc01e85bd0bd21bb49b895d70b021bc434781e5082a0c1c0a781430cde0ec41da855100c601dc03a8031002603740e68f4925d2010c14e93f882871c9c458876f1d4e498201ec33d00321c9c45588550ade01dc03a803d039a4ab201ec33d00ee01ec2ac8a3b0aae149451694b50a26408a00cc03f008200f42cc803d067a018c03b8017003201e403d8a37028615641088a4d0aae100c2928a2b0a2641dc853414380c625d403b8075039a24941c5901d0762203c8899529073a270201ec07700ea01e403d803d08fa28e201ec33d0286018c01e847d12e9050e01d80410c4e188c331866513f642842338f1c807b1acc2de806300ee005400b803f008201e403d87c10a4a00f42cb859b04221f1c34d869f02860cc201ec03d008228ac27491cd0a624f1a3e3c063002e00fc020807900f608442f4859b0d361a7cb3847c18d660cf42ab806300ee01d401d8013008203740e687250b2e24941c5901f20523c1c8fa8f490cde032c41e90208e4b01e403d847d0bd1113e1ee844f08fa2952227c1c507ba29a44f2833d0d5e01e403b834d00c625f41bc8959089e1c944e68779870a59b22acc6d90c8e006403d85b30aae15641ff472587ba018c4be89e506f22564314803b007e0104126828f28e219c4a5a9026889f18a41ee806312fa01dc01d803f089e2734126828f23223fe2227c2f12e3e54a21bcc063007e097416881e72576417a0e2c3dd034e018c02092a9038a29d44be8a5513ca1d6c153806b0c5225642ef839d1399071602092a907ba018c1bc844f038a1d6c153806b0c4e1de44fd89690bbe0e744da41c5834e0714504444f87ba069c4f589d50eb61c921bcc61d0d76010495483dd034e018c36b8379130225d43ad82a700d651c41c1862912ca24f417895a503ce451c3f1437980824aa41ee807700ea005400987c10eb65a1c03594710c520de40e6817d089e236446a88ef0bbe23223e0c7c7008200f4a8992a9034e01dc03a807900f649c45198a65034e27ac00786b3148e1f04299895d0e5222b44528837228e222ca948a2523e627423e3c6bb0d66069c03185730f8a26044f58a470a661ca445291472a5251944e847c58896175436b875b29260a9a3e0c6b3034e37dc4f547938e7218cc1bb478585ee0cd234ac6b526c50f2e399902483d305fc7f841a7879607a44f281a703d2278434a87931312079c3c2803f00ee01d40e78ffa8f2707a44c481a703d2278434a81e7296a4b323bfc2f1245107a63bf838d0d2a07a436296b30ca70b4440a41e98efe0e3434a82d10f2607a41e589a90d9607a434a825d00c61894329875d28ae267a329c9a303d31a5412e806325761dfc168838d047e19041e5871f007e22643e086cb0ca6069c31287c514a2297c30d85df03ce15cc32281e913924184831843306ba184a3e2c625034e097403192bb007e1d74a2b906503ce2932329ca6914c2194c22595d303fa1f5c3ef882c8f831dfc34a879f85a20e343c9c8152d651cee31286b70e751a563bf864107960f744ac862913ca0e3434a89a92b56222234ac77f071a0f2c01d803f139a093414782cd07662034876939d26da1b3434a47858e661cc4a59473b8eba1cea3bfc06307960f744be45ab872616aa229c24d23910f2e23e877f0f26018c1e58961127a25d40f38063127a1c8c01d803f08a623321e5c77f0f8e0f2c3c98785129a190430e8727114a43b43cf911912911e7e01e80412a2636f44a989030d8a4dba3c2c7c70f26187401e80410f0a1e7c36286cd14a2544c515479f8c8251423c2c23f0c821e4c38f807700ea01e403d87270d2622b495387850156114488488d08f0b1c9c456874b0f2608fc320871f0d2610d430e826703ce264488c854713290f2e3c9861d079622cc4a089c10ad6190430e871f047e15f440088ad130a4a9c3a5885903ce4424228826687971e4c30e871f00c600c44608961127a25d44b287c12236079c2b5824105e222b4455888d254e1d2c3f988550d1a44249b882632f323c8418483cb044e053492e91968eff1e4c30e879f0f8a1f1c40d87c70f8a19043cf87930c3a15f4ae288a50d8a1b34365877f137628bc51682f70ae64eaa3bfd0ed0efe1e144d847c78d621acc3c347c58f3e1e4c30e806312c21acc23e89750e4e4794452897921da451c2b987c1238218fc4b5944923e625923e0c063007a) (ReplayFast.packedGroup 6 0x7e00f8a4b1452008453b806f00da071c48085370add008600f80210cca2832010c01f1452292c25b85970a6a240200fc01f0ab2008403985d7039a095c48a83e30b6e156c27c85530a1e170c49745b7922a14d44634257803e07344938665126e185c358843b0bae0144027862709060f142ad8553125e378445d92a70b0216f42df85b7125507362ac85d700a21a3c0e6843b0a5e095c2ad856f0aba1a5c248904f1cea1a4a34bc04b1c4a3d4c349c43b00da007400d959902fa13649d9456f809615ba0e6c1cd0bae01cc00f802107c627f4349855a8adf15bc7aa469380a2013c2a984f9140a143c3568d7b0b7a16fc2db8a008d1f01bc036804d038e3ef4039801f00421a4c1f1868f0ab2175c0ca91f9117a1db42b3850f09f2156a349c43b0a5e007c33285d70d1e032c2ac806d003a006cacc817d078a001468c88cf12ee49944bf468f803e008402580731f02156c3478f7907c619942a9875e8d1f01b400d83c50d1e10ecacc468f8ab2175c2ad81cd0d1e22f43b68051009a1b8c8d3468faf0a275a0e6c5590bae007c010807308920f8c25b8597089201bc03694cb0d1e117c0e690488d1f01bc03681cd1e1d165e02585968baf007c2ac802100e6246450b85d7144619941f189f300de01b40e388e5299614d4788905508ae412a332c06d003a006c21d86310a5e596ca2f976b22be05f48e788828baf199445b876b266614dc472401f8ab2007c2eb891913261acc33288b70ed64b942cc89f28ccb01449b692411436072c4b645d7803e175c2ac86650a6e166447146658bae007c2ad86650b32263a332c0510b321b7c500861ba48222dc3b593568baf156400f804b0a6612dc2cbcf7f0adf01bc0368051039a34ea00fc56f003e166c497401f8ade007c28585d68a0701440268502803f15bc2cb801f0baf29ac2cdc5530ab5007e2ac930f003e175c2cd875d134d007e31586bd261e01bc036801d0036007c0388375110607cc0e6812f2cb616542758709140a23e44aa84b701563c3a2ebc051009a118c4e585030ab5166e987839523f222dc88993450eba23e22cbca23143e1d74987456f80de00742b789191446264c35e8cf70dca01bc039850f0a4a1b1491589b90eea224c87a89da8adf1b146f088b910aa15bc49b890d0d7a165c28790f51221165e037801d19ed15be6f088b910aa1b14028804d0ade26ac2ad95a90a1e43d44f3456f8ab2156c6f088b910aa01bc00e8021009a16642cb856f0b35165e6f088bd0eda01bc00e8021009a165c287859b825e4d222ccc43b241515be35e85710ade0bbc80b4597931e15fe25b85668adf143c31f86c5003e01c435790f51af616f48df81f32eca2374b6e84628ab3284c2ad855303121b14b6688b910aa1564287899921ea277a2acc051009a56a22a9c051009a1474281c6d50a1913e6028804d09ce11f634d850c84af01bc03681cc83a7004c12b95ba8193074c06444678ab606e491243eb8026555a005c791104a033c00583ea88a30ee420583ce889f00cc074876887bb0264a6b84e8877b207405f82812a7d0de68cc84050846139a158d12106f50996195936b065d08e6a0093d709020a3c2c78fc683cb434c7b9849121a9071637b87030ec106de35d84ea834f004cb4986a68287050c6f585351689050e2998539166504ae12082f103ce1ad430d88ad11562294953874b0fe6451c88482632f32099c790830906ae105c111817f029a04aa09ac6b5048206dc43783ab077901ee10795c31a4901e682383ab205101de20a83cc80eb18d412780b9051d01ae04e81b902f9018e0a581348083004c0448fd904721c4a01fc013020e140c7ec8712807b188c2ee8fd280770cbc3f283308063189c32284c90bae19da00cc74b115a1caa00bcf470542400a00ac611090d004e00b83dd002626a438e806312c226240d389ad008200544d192a90eb617544cd806b133e1ac431386290cce18f44c6893f047e0b44132869308a2423a00ac01307ba26a400a86170f0d005600c82cd002626240318961002a26141c283dd135247dc15c4019802a0f7400c837b2c250066009898900c6258400a8985070a0f744d486ab23ea24fa00ac3dd002626a43558017002a069c4d6806312c2262400c88ad1156467442a94710ce2198c4cb803b239a24fc4ca823f05a2155c2a9890b2c62264200cc01307ba26a43938786802f004c1ee89a90032266c98383dd002626a44c48017134600644cd86b1002a069c4d6806312c201dc03a8997239a26542ab890b039a0e2c8b19044802f0f74009801500c625844c481a7135a1d6c0358629257624fc1689098802b069c00989ad00c625844c483dd007e01042de8019133600544d1875b00d618a495d893f05a25e7a00ac3dd002626a42de80191336069c4d6806312c2262403b80790dca16fc1a6899f0db25854b39855903fa0f94485838b0e4e005c45688ab114a1b9c374919d106e21248a38015130a5cf434b84f9132a4dcc9368990802b01dc00a803c802f004c4c4806312c20e2c00c899b07ba5a2c4d4401387ba069c031807700ea01e403d81c5069a004c4c08a7514de27ac19e80170b7a006493883790e4e25744528629228e54a44e8824d00760b34049838b2c7e553200bc1a714de005c52c85970e4a006200bc3dd034e29d44f5833d0d66)) (q (ReplayFast.packedGroup 6 0x30a2348c78b271118f608e875b184d047608e947117e9047660d91dd17ce1b745fe92b7074e2d5c08e8c270a92304c31e91132d822a9231ec6c9112a254230ac3b1067a2fb2226c76b1281047608e8c250d761f1208ed47117ea2304614968716ae0a9c1c1864723ba2f9c36e872b023a422c35d90d127820bb45f68f6f01fe1a5cb6180cb0a6218746069611180904764608c2916ae2f9c4a7844d0d76434408e444d859a3b3c5f3831317da41f4b61829b0c2a3dbc33e80fb2a0904761668ecf048a18f438a8713207210c408e85bd2ace058c7ed8f270112041407b90c50cfa3dbc30a8725031e0a6c226869129511caea3888c106f90d56122839306a917be8fc91e3270630346129255184d07962f781e50a96304a2f7cc290aa230ac2f785310a7e301460d861d12a61cac60988af0eda44f42a38c0c8bdf15446158c290bde10ec60289430a96306c4a98c128bdf30a4297816702ee43fc5fa41e58a82079430186310a5e56546028c1b02ee15440dd8bf5154a30ac1c48535208507962a086bf03ca5ae461541e59836153c60692ed117a1db445b9113117618fc2a085ef17ea0e24552895912aa223c5f381e5226a14d40b3894892b317ec21990e706a917bebcd85ef154a14d4602488f8a9e303497688bb0c7e0e242f9972112aa2f9a2f7d79b227a30120f2c94b16ae17ac2f7854f181a150430a85f10d7e22dc88988bb106e25545f3838d03ca15cc37091210d4e5a745fa41e589e23094445927707d2301425a849b244a031c0dd888f03c925562a78c0d28b2150435f8877106e1b341d18955184a4e8c445927707d207f460284b509364894b2d80c71f120b024aac5730dc244841bb495392962d5c4aa88b70ed6254c395495592962d5c366894f24824bb4b598c25181a04f45f349538d9a17ac30e88cd180a50945fa494b8d9a0e3c3a388b910aa252c6138951938a2fb24a6d45f1809252e1c786cd0e8e22f445f876f0dae1db41d8833712961adc0de875d0a62452c38a494b871e1b343a388b70ed630a45f68c2d128125269128c04928f0bc41a849459a8615924a1c5391549139611284e4927b24f45ab854b18264bb42a78c0c92831ca449fc537154924f60c6936d24822f9c04e8c24927743d49a09388927344849c3852909f104d61788134813b19441298399041e4e1c2c1923f013a0b2a499c24123cd0f4e17883d2925f0f943c6492d8712315a493c5d1226504f6107813c924b5c6c275491d8712470488a938892371b8c370919892330f8c36084ea922354fcac348ff81ee4bea0b5c111031e05aa2acc253270e0e640d28558834f1b2c0d388ff0a962e8a47fc1a70d9a1b2c6b741a78d8a1b3436588ff034e152c42c8911183e3752488c1a72f2a1b2c36681a70a9624443418c1512324e1c8fa8c84923305dc0d3c6cb12362f740d3938716da19044888683151a2464bc7872892371b2c0d386cd178e1b1447f82f70d861adc96e86b7276648f40e494d2923314dc5e741a78d9a1b2c49586c511fe0bdc36181a6922f4e1c64249138d6e2164a32491185ee1b3436589110a9635bc1c696a91909244636182f707064a4c36286cd0d9623fc5d1838d16da4e1c0d3c6bb034d243e09184ea9217089cbcb46a38c5e3f4a327c1af24bd0fe635187cb25721be4443413d8c9e015c1fc80db07460b2c12a825110de00bc09e937c920f0e4c9ce45d38da6174c35c871292071adc2ea888528fa58d491d8711085a059401f45db8da6176c76a48ff97b6152c6e94229845258ba47dc6450c4a184a060d53f01811d261d987491111006630e85390032443a47bc12f005207ca479d07b2195230e35988c291df3cbc78c859f1e652366368871491ab025c0be48cd8712470445b91130ed61ca4464c68921c5161630b85852665231644b91b525d9230e01b80352dc5230631297828b0b4a842c248b5a6a249149a94585806e00e4358858491674d54067415781de085c94a831c822b063c088928f0f46055ca83401380260452085c013021505ce00981728277004c09d48a9802626da440c013148121f600989bc90eb004c71e45938026164a21fc013087d21be00993de90d3004c8a44865802651aa42cc0132c9d0fee00983fa909f004caed484980263e1241fc013267520f6009924c9077004c45a482d80264b82413c0132249206e00991b6902b004c89348138026474221ec0130879202e00991ca9003004c8ba402f802600ba044c01301111f9e6a88c6d05a230023f1d087210a12447b147df86be0dea3ebd1b1236a5c422fbc5f10bee5e3c39647d3802610b492d47d1829204ca356c6e11a49168635685a08f971b04bad47c78d665bda3e0c6292dd91b7e314970a885f192436f41d38146074a02ec39700b9049621781248f0f1acc79041e381ee078a0aac1552af511862bb84608343102c0d045838732160a10ac2152b11033607480cc8e4b188c684471982ba057c38c46f1804a5972374c4a522d91b9e0dc96ea8dbf10dcb2646b58e3a58e234bc6b32b811a4e30194ee8d1f1b349954665ac5a40522ebd1212c5516de3b5911305e2509c2f883508b2f1b041f0911d03c25d34184456f8d9a55da2acc01302f6182422091d289f3004cb49923c84af05a499f41cd8a6e23d2010c51d036d007e00f86490096014400f84410965) (q (ReplayFast.packedGroup 6 0x1ea251fcdeb1a7a33c4a538de294770bd44ff4a378a56286e3cb862f8f4618ba4c4c86f065d1cbe30b872e920718944814485828e121247dc11f143518be0a38988850f1b7414345e38ae623ea0f8c5e303e101ee370807a807f10b401f42398c5e08e2432c17b10c9018600f887c80bb018402e83910716343a517d53f145d28ce1c3976c80f301e480c4a319e16097c7fe416b812205aa517ca17110528b6b6d852e9457014401783bf09dd2866360941e85c30e341c48c4885bf0b8416f808889f73e4450c903488871b343a1844309f528967c489ca8f171e2c29742038406289478181851f1928960c181811dfd07c60f886a28feb00d43fa4a23a31a0cba510d29f20b5266607680f31ecd1e4e3c986bf06f51e4e3c9837a81df03bc4cc4a1f885a12024ddc94f0c2507be4dc81ef13752876a7a8fa085fb0bf40174a1b812e0d840be4a1983023f8a50bc63504ea184a4e1c9c31cbd25964b28fee937b18d44de84d3090d05fe0bf8f26942b3d5c7f6818f1f85284635b873c856b0ad4851404181fe010208cc12f02322762507cfef1f8a06448234a0989ba16ba503c07300de1492502c27d2bf5280e304852e94033f7c7a3818f1f6527fe898905a93fb0dbc1be444f9e9640b481b8417089d27ee7e081951ea90056302801493eb1804306848293e70eac80649f18c0218342454967887a259c1e149eb82ea21ba090c6a5024115ee865857b20d9279656e8ab315921a5c57f498d808a263213fc27f22c1278e358931493c3021c9f549df82ca52742924943a95e250a4eec299053a3d124ecd15d06da0dea4ebc6010c1e0a4a4eac6c10ae216ba4e8d2252e0e14ba140c26f0502184a4e6d599017d17fe2ff96d293973c24b018f9093931d84252855102f927062118404850b09c41424789825e1b748c745af82be4bfa2cac00527a2389473b8e750f12380a23fc27508fe16521e0d6152ce60f042d749bd8c6a12224ddc6c12c1e00ba4dcc6c1280d26deb2c88ac850f0e749c94273850e09ca4dac7092ac526c68a68d66934f269c7c849ab8c5652121e3d561078e26aa163c30f0d4e183c163498d809226324cfc99f1f0e05247c74305860a46ac08e42c7858e47624d6c6052f45202e36e8264842f088c10b900482430484405499383223f8a4bad48f2e62464a10dc21b12ea3d040ca8fac932326444c94595878a0014141828904ea1654a1d8612932303cc4c849ab8aee1a9a1e0c3c107fd113e227928f23bd26a610f82271ffd269602289a4934f406c1808ffa934b010c79c49a388264fd24cfc14d028e3ed24cdc04f011126667a380e91e09265e4cb80f101da3bea4cbcf0f01d23d424cacfef1eb2063c7e249939f3e38cc7b2472f8e4e1ac439746518ca258d24c8c0eb1ea1263e23b94c2883f014420f8088931b010c79e461584be1852077c0eb01de3bea4c4c10d026d261604594ba9303189cbae497f8ff24e942954505884614144bec1590a4925ee01c93108f2b1d443af4783892255b43ca81a08eef03c43b48777251e1e0caa984b7015d25e637f875e88a340ec22849779e963f8c0c78fb692eb086c0c981911e7125be15e9330835706ac9d3496d82964f624b5c96b12da3cd422a8f2c92db115c22d90de92d74374798845f21c125a67b38491212107a60f48f1a92cf0f5401745998a7e16621e1c3c3005d259682d81811f350d46120861f237a0d424b0c5ef1bc1164e3ad859292071b4c481495d8d6647824acc161020a0faa4aac5710c5e184a4a9c2410ffd25463289364929f07640f9494d883202d24a5c69f09cd25260a781511f1d250e306860709650fb6248957d0f2a0fb2000c045000e033c0008768928303dc0d6951d096257a240cc101084e557220dc41b09791e2620583b9092202c41f688190f111df638e877c8adf0bc4359856e8e930e143a4493f8d8a4cd249ec3952689070e29481c29273148c290915d2e492046042812f12491cae2a096f9234918f6026804f065518562bd811c889b097c79141e5a03a3ff41808f92823b306c0f28c290c2a047445b876b26ae2fb208ec44d17ea047449e8c2a8c2b18f40f2c44d17ea079455286150a6a1cac602835f244918562268bf5129e150427c86bf03ca0e0c08e8c2b152a0d6c1af86a7244a14bc3618c0508821d1c60685ef917a1db489e444d9022306c5fe85ef184e2304614893f089917be0f28383023a30ac60d8bfd1296304c2f788bf0ede1852464c5bd0e4b1b144e341e583ca2d5c3928bf5023a30ac1ca8377039240aa408cb5703cb07945fe47258e4a204461386af17d920464a7881105ee4eac2a084f8902304746158c290e4a2ff436b86a9129e232449c838d17cd1c9617b872510222ff2392c725184e1b5c17b894f128230a42a084f920fd25063928c2711931c8c17b83811d8a4eaa408c11d18560e3c1c68b572d522f9a392c11d18562ff44648be7270e1c941c7817716ad1c964648be717fa2fb419e811d18561b1417b83b11022203442a90ed2bbe1c92464cbfd17da0cf408e8c2b0d8a223e1c690ef2d65113608e8c2b0712254c609888f116e444c3b588c90899223e08e85ef18551e2e2228447005d1cae29a894c8e4b478c612411d823a306a31ec93f1851047631e811d0e4a1524609932910be1dac3ac938f18511c9608e893f0eb2) (ReplayFast.packedGroup 6 0x157480946f38dfe1bcc353491b82024fda48cc6d704c923de107832a90a34104821855d207d20f64a782c49027540c1ca839715611ffe30f8a428d1f1d0c920863f0c8231ea2ebc5130b4115eea26899d0cf50166179922d00b10f4e39083d289ef304c81a425f84be3fea279cd77110e354a249c1bb2449113e29a8d9e885f30b482d405980b244b409a4407963e2c4c59586cd0c7e06fe30b9450818334544438d3680b3016481a40998c3e24ca02cc0c100b2101c04c81bf17e634fc69e8ae50a72324468a8c4f272a489412883d510d106fe04c8407018201640df842f1b9e050c6d4854f244a4e540dd817102ea06d498b83d5005e094464a8385215e3f3427a90aa84a309446a2442f8712153c87f8167026a14bc35d84e7244a10cc98b878d085e187c120895321fa18fc6dd442f980614e455141bf9b9a37ac0df854f1b7d06fe61083890c7e5c4445d88b72226591443896e502ce48946d34099880e01642a780991a5a34fc69e8d2325da22dc3b587271a6e2b9429c88871a29026620380c100b21c840df80991b9e050c6d4916b244a221c64a8167037606d46ef83852c523b0c8578fcd0d62185c40184f309ee351c4469421031102660df80c121fe059c04c8134837f101c2a780c100b237346f58dbf071218fcb8888bb116e20dc889842f206640ac0df8fb709ea40bc98b902d244a14bc6d38433092510be0b381bb037258a49358c92880f101c0608059085e34b469f8b8d0d9a0e3c537442f880e030402c844f085e2d545ea8bc507124844265c8b706a3444c3b58350885f01640608407089e156c32484410996050c6d484112a36189c2608483085e57c41d482ad0cfa19ec48d89790bad132e87f81672a3512a61898c52889f37346f58c2117a61a3c5984407818201642ad885108822ff4ae6852f047a059c203844f1a7e2e341c7902a889f1104297816721fe2f5402e902a880f373469e8deb17a6324c3668a472cfd030602c8d7d0182309c22790c71afe34146b5854f1ac212a41c98c61099617f46bc83e9217e4c5c203840521764aa401680870bca35dc0fa857a899735fc68290c70a9e12a41c98c610c960e0c314916b05c657ba254cd611ad642c4b8881bf116e3f5c3b584f5266642fc6bb93172551113e6138d7d1afe34145cf839521620ea442885fd17f635e430f82410c721ffa060c059018234145fd8d7d0c3e35fc6b586cd089e153c6b0863f15ee14e46a98887182a35da227cd7d1afe2e7c1ca94372a35030602c8d051afe35f46b586cd15ee14e46a9916b244a31840b38393120e445452c4059a06a0304409817902ee0164296855b0c92113c609903900b6130433a86692bc64d0c41e902b201a3d2c14e83ab0d02406c98189ca889f30bc9ca83d503a645a20e2c4cb09920222060d03900b21d7c060854f038a113c895852f036e12a460944c5810a4f8a254c4450d76139c4ce8427007a133403f807d11ed113e6098675037605d40dc852d20562c0c80683ab20361c0c37b86a703be096c18782c0838b03043af8c130cba30bc6159169244a21a40ef93aa81831d7c02c855b091e11043248c130cea19bc3348b030982131425184a92a3654f460980c1094a5b7c01481170236071412d8919131a267c14b8f092016113a02cc059102647cc0bb855a80b3016481a48518ab65b9c1d440ef85c60e8caf74059990a153c09a86e50d76139c98b8059013314bc223844510de4eaa02cc18d207206d40dc8175131a40cc7db902f0aba052c20784f52062016428c86750cde0264428900d01de40dc1129222990b04d40db86291909335e1888c52990b156ca8d8649188f045cb6f4c2f985e14dc29a8d5a985f2bc42998afe985b41642ae905698571aec9a34c2984961222613c75f2199030608080c0984b510c6bb4c1b83c200f260ac6b128a1304e819855d206104d63af9038825704ac09a4c0d95162a3c2df8a8c980b34a425b8d1c960719745814bfd8c5247a25fac60317e3182433e407580ea259a5f7d33d1bc12fb613a943508da184a5f3cc61197235fcb708d0497b7130c33e4bc79b5202ac6114b6d8c8a2db24d6c30104be2fa2441c6652049122e32e95f884b3189c3088259135a122c265888296db105cb0f44898912197430940d38c0e1804069867696af0e8c1954b178d8a0e24178971d21e92c56ad2911527051e1617b8785065d2006b478cf08f0b05949e4949d10021e12581c6690c252a9631c863f2d32072c6dd4a6f8e8e22dc889876b14de29d42db835117d529d667895a5184129beb7a8d3c94d734f43978d3694d310c4216867a943f10b4ade4417886210b433f440b8852287a173c005082e102c77342e585ca0b9c0444a65a4aa2ba2530c2e905d602223bac38f0eea481252fc53726ad251630e8533096e251252ecd5315ee35846308cb917f635dc21a95d094b70e241c68b62946328c48074a5990e20d545fd916b18c1295e1e292a894ab192c06c936694a3189cb534a4d896e491a523d115120d28fe51f8c929487185c08e4839804a5bba345c8ad025620e215bc63f0c420904ad293af24b21a2c97740c99c1638046fe8e050192381a157d2d9055d0ab615682b70c250cb634f832c8ff31e9c3fc43ed881a0fb20f4c1e91f410fbe1dc840b07dd29067a78fbb031e3f9a005c7f90016)))) (q (q (ReplayFast.packedGroup 6 0x94cb81406b82ee01ac54a840680d705dca4081bb00d613e42a08d3b056241c42e982e306ed01ae0dd837701ae13e431291a502e2281c42485410a9e1afc391818905920ac44ef9481102213bc2c78449081611dc035916b1322174c5f3888328d214ec42b884100aa12fa2c7c62527ee5d0483885d30c960924ae6976f051e163ca1e45d3935a297227cc177080d102e02f96110816114e616862902e205d421d8c2912cd101e20382b11f55101e06b875e8653188c899847b0cae26ea0f7c4f903dd099e4d68a2d065107be2e98a2081af154406b81ef102d08fe42c912c81af1be40f780d704ce101c5988aa30c3e4884229836f047e0e7c55d46f981ae099c2038b311546187c572824108a7148406b8b330e3e2c7c0f7854f0a5e2c4c21984ab0f1a2cb4b1391d4880f035c5998b3109a64aa459586b10a9e101a133c0d7166207bc133845315c9099e06b81ef0a9e48945898b070c3a099c2c3c6b315a1099e06b8b33163e1b3431f979d15ed035e46080d7001e07bc15882670b0e080c29085230a9e4894297938b0c06182437c45878b0e099c0f7894e8b0f099c06b800f149607bc1588a03040614842918a610b0e14bc4da938a9407148429180d71496298413381ef056218a4290854f244a161c297943517e1099e06b81ef0562135c501826701be0df435d800f28c9099e06b8deb1406134c29886bb001e02a4954826728ca34fa133cddf266622b43a58c230c3e090413381e719e5280e35d80d7001e519406b8deb1a7e134c00781ef244a36a42a7852725523704ae68d091bbd035e0f79225147e280c06b81ef056229144a78a20948b1aec37a96b1040621642d74a3f9406035c0f7922509ae1aec15896b11e52519251cce890c9218a46928d3928365bf2501c0d703de114a4d6c3292d2a5a6a4c6cae9191e1dfc67648718d9a1b2c6e440d783de035c40bc75d0e55035e0f782b101ae205c4a7837d1039205e7d585878a5e182491e86bb0a42148c38486f52716080c27d847f09dd035e0f792250a9e0ac429884d309ae4aa42c3837d01be0314afd80c3004e553c3c688170c960e8c06b4817ad32280c51f9201116e2634bb9458785623eac2a781ef244a134c95484d70a621aec290852305621c2437a85872e82205c17482e314c228e45228973137e185c2d548179f8e18dc3258645147e205c45290ed24024904194969515d1161e95482eb00fe18a41bd83c701be161ca1a867a8fc7080c39980de8d6b14e466341ef83de2bdc29481bd135917b61ba882e86ab0e24a56920083df07bc0078a4b03720ac4294854f02ee06f46e08355184635fc1be85ed272a136c1ea9317144a272c43495f304a25ad43f145ed82862f1caf18f2486ab07bc0bb8d3f0a5206f46f5854f1b8206e40dd816724d632546bf82452c520e14321880524b222c41aa94430e4e377a1aacdeb028636a42f686b483df23040bb854f06aa34f46968d230d9a18fc0f78bf30c3e51443598ca883df05dc69686cd137e05d40b88529037206ec9358c4f1a0a5acc45b876b0e4e34dc2ee92a909b607ba1aac52d0a9e059c63090ff071237345228dbf2e22212445b911306aa21c4b6b8c9298c3153c0b38c611ac235ac6be8bfb0c3e0904366863f25da514445b86892d9531860bb854f037206ec0b3926b1ac235ac6308329148f291cb884979a22a25e269dd76b01fe517c9fb4d3981fe34944548a612ea257ea692c5b929951be637a86f92b7d34262b586b123663252617d39d148f44541aa49b58df25c324d6cb311666059c0bb90ff15c9205e4c6933326b233aa158c81705621c3c3868abf08d219fa48ccbf5136a30ba158c1af05610ca66828d7f07263182158c46924a60b2403f8767157e0ac40d181ad0352058c2a8854f135a26d42ea89190652486a4d6d225148630bc523923524d214bc26b84d3255207ec4d68a0314bb32546bf8a2d870a34fa501c71f2d3229741c68389189d254e2a089529313373c6e08de50b42377a2e9c9fb0a5d0ac62348abf035a262416085d324a601fc16494fd09aa150436b82b09313174c2a88abf0346058c4c49253136a3d84399951f0dea03f438084d314864aa41e396d113f926260d4925300fe0b2436b92df0baa24622e9c5d3035a068c55f8a031459174e0d1923d0ba6262492982c90dea28224c4cabf03462fd429745d3834606a42e9925305921bd42978447088a26222e9c1a30352494c040807f059214bc35d84ef287a174c48c49fb8c06182421d95fe931318f44c447b5812203b44fd816b096e1ed24d6d0831e3e426c8a08fa3135a41a267bc223044a4272677cfe9208206447df4ce38ae25eea642c69d0d421c5a63dc08f01223bf2121c0910326090a617c6030c1219ea41ed48f107930b698b91872a1930562ea94329827052c0a78f8a94df0e541c78cfe855b0ab41d44a59a3e206dc3af4a478bfe3f1a521c6050c1619ea4f9d02b13e6406a070c5270a9e038430949fb81d205ac89c9534933f025c1ee481d903a40d24cec9fb2085263630b8da2903b3c240c18fe2877b1b246e74143828636a2003c6b305e21a12001c1070779000600380010ed21e3c0018ce289870404261881c889b41ac2269088877b0ef414084c3a65e130a4bcc393235d254eb9d852e929f489404d49338c62596a37fd0152022) (q (ReplayFast.packedGroup 6 0x1dfc643453ba26a30d227ccd030efe317a279c37728bd134e29f8d5c897f49046cd447f81865d5c062447ba04a3f840c18f06880700b4201445d8d9e1b246f944598c76105e1f4883710ee126c3b891b087bf16f44c343bd8d5a355a1cfc6ad1be50d26366877e866b1b343678d86861746c457443079bc246e49c742b18726291a152d147070a5914b6a41bf9b8e48a463f406b8aa201aa0b7c90f060d01ae0b781ff02de189403580c186ee5162035c0c115a22ccc5728b1f0d9a05bc3bf8abb0c4a01ac09f95cd22d6110409e81890a821afca2c84e7037e13aa133c393185d05be133964b02dd099e0bb816e82e721248b5416f81822cc45688b33163e2b942b78af682bf0bdc1b6414382e605bc1cf815f24190306060814303ff05dc0ff41438182050c1c0921e82bf0a940af4209abea0cd20ffc541034b48848e4415f888e11140d2802e82875e54060413d81b606f2095c5bd1189030609580c11a7e153c35f806b0a82139c1e28d05000a13ac0918d231a5a1b340de81891bc222ec45c88770fe6215465486af067a271c183830b0b7a0bbc0f086a7237e1b8469b97ab15d104ae09e800f1b9e292c06086250256062435f806b0a9e15048d28a591afe37040af92250926050c06c816722de06d41958c950dc207f4b148de5251646c20afc625234a150452c94590d7e139c1bb81231afe18940af8cf3192a1abcb4640db8c4a192c1d182e324d657bc52a80db0e665784b7481fe827b030409581890c4a0ef435f806b0a9e150427391a528b229641e28377024600140df916b244a04f40b39135187906fe98b8aa5078a001409183bd0e42057c2e9813d238217cc6708cc7187a335445d88b7048a48a421a90fb05de44d4b9386a702ce33ac370852f07be263430488c50fae44dc2de81fd08b2117423f88ee82bf0f14002864b07460b8cae682c314aa111c22281a5041608242bd802f07be560a09ec6af05e22f9c2e9833d2d9e1fba095c8c101810366912853f268e27ac35340c1818204ac69e8ca91a0a0dec06c81890ebe0cf484f93c924f240e206cc3a30c9626fc69f806b0d7617f45748639027a00f42ee92a918a60f7c1a58349104e0b9406c8a55107904f665486b31a7e34b436681bf1a6d03060958c4f1a7e34b43668d3d00d632a413386b30c82571430e8617018104ae0958dcd027a0e8c6f586cd02be35f41bd875f0fb5057e678864b0bfa35f41bd8de3071218e48f1891d116e059c8898a75244a5aaa09ecdeb19260e4c366939d116e444c400412b827a0e0c0af806b074632540958189077a11ec67941438a7e4894128934710d104f60af8cf3028606240af8dcf027a379436784171bbe188c36082b111561fcc42a8d7f28a657dc4e342b185620622254c1fd2361105ea308d7e856343e49528da88287057c035812b9afe1aec679837b0d660ac4095803d0bba510c0f08c5302860cdc39487f70f0d04ae6798a491bbe5ab4393812b18450ac664a85d30d2e56b40a186172886377a09ec06b02be105c0c486ab077a1b842ce8a4b09523254ad7813d09e6595438293170d3e377c2de858f0c2e0ac444a44a982be33cc17884a91bbe174436089272b2e153c98b44a9848a15ac30b868502ce153c9128dc1236636a223dc6ab0b6e56b434b88950c2e14c40a193211bbd105e22585d5082d057e254847b10e20e0c37c83a310e20e0c27c815f05e2134c30e8617198e510c67544a988f601ac1c183a3095206241de84be89531aec22585d5095113ce3559655041e577c16188950ed61ad223dc47b0a7606241de865100d61be41c4872d0c3a185c279472d8a7606241de847b0ca21be41c486ab0afa229487692411af11be60c486ab27da134c178861d0c2e331c9528cea8ca31aac03586e12caa072c1078651058604f498b86b5115621542c746b58e4e15f430f811c8b1f1c142de96a50dda13b419b82f511ed14ee23d85fd10e20dec0af853b071235e42c7861d0c2e30946a9458f8c72514229dcec528424fb20afc6b302be33b465c94430c721ad446644d3a7da5714178863919d911ee23d853b03121aac43884d28a7711ec43886d70ba60dec762931d09f348a49f686b3187911ee035818d08f606241de86ab09a712fc1c98c8309a6187430b8c6f254a3232269c57d114a43b4976854f18f112fe0c486ab27da0bc461e85ab0efe48a430e861705de331c3e58cea88f7112c2ea837b0ba642bc859841d0dca1b842b986bb0e2e0d2c18c938b18263f347d1851b253653da20bc6e10ae61aec9d5840b861e1c5a158c6b110ce1dac2c092d30e5907be359877c82bf1acc3588cea81af294c314827d145e2fb45fa406b8aa2035c0c4850f077a01ac599854f16262bdc6f088b910aa43d4568406b80d6035c158815f12a604d20afc06b01ae489416489e1056207bc502841708160dd425f82ed02be05bc097441780d6035c91281ef140a0b342a78189077a0b24158850f08161cac2a084bf0ce248f426d92f714120ddc17185d317ce1b844c48bff1319102e3af90d709ae28820f7c06b01ae4894164854f2e82281c4f082b1081612fc27c875f03de105c86b84d509a6034c062828308f6294a27cc2b101ae0b2403592250a9e5d04205837b097f1cac2a089d10fc511ee23d8b6c8817057c26b89190a5d0ef636283bc880f) (ReplayFast.packedGroup 6 0x310c61c86bf244a517c952851302e230fc40885a108a63104130c645142d061e325843b26ca13ca095c1ff0255050e0bb81428257061c06d812b118209842a7846b88d60cf436284d3111e14d44b08c7684c31b342a7853b0a6a17bc1308c7d0efe349a29dc6cd05c21d1c45c8855138a364468d8c710c7e110a23dc38d07123132095c625018204ac06d813d027e57342208445088e1afc2a0846b067a134c29a852d08f5134e6898d8f071243bc6f0446b9b3a14d46ce8d3108d636d2095c62501821b3406d813f2b9a11040958513138a2c5c449889d21da1db497693290a6a3442095c5410d7e0b8c325824925aa04fcae68447088a110406d813d025614d41d182c30417082c434847b85c6192c12492d5074621bc93582c30d4e4b1c0d6831b0cca11ea095c2e31b220e8c35685c3025636b2245c53512c111ae1c4863f1499061e89d84f3030e14ec2358687027e153c2a183bd09a61cc4245453b827e061c29881bd08d6153c1de86bf28be122e9128171102205d40b384930876036c27c8453142e18dc24583d510de1a9c361858f123a0cf44478c4c830f061c27944d38a8655fc81a418788d6150c06d81bd28be1afc09f854f087652342499225254a56540b381711022061c229806f140e45748f841878d9a02a450b82830c6e1d0c45b84d30f6e0e34447818706023ff2269c6cd0c6e2474269851318a9114e229922489f301c4037834d0c79134e36686370c8a24745748c5518961684628446b827e45aa11fc23f19990ef62a082df8f2654ba14fc53504c327143f4932882e748940ba81710dae4eac06c82f90b5e28ac4b340db80d60b7cbbb817305be153c6af8d7509a635c4367875d1ade036c9bf83bd17f21b2c38f863f196e10d425b92330c4202ac415883121da20ccb1287dd2382125c11e829f0706031c62f92690c960b341658261291e079c01e8d6c81b71b3c6b786cb0e761d740de8cb70c4a340c1bb877f18be192c17193650cfa11ac06d44d389a6509416f84d302e635d42a78d5f1bc222ec8e28d51246657f45fc44d382e635d42a78d5f1bc222dc88988bb106e4714362863f196e0b7c68184f905e20e8c2698bf9246609046a8835702ce4baa269c13f22d649ac2698d5088870bc41bc43bda91a35420b9c61b0d1e01ac2e982df077a330465e85130b4a32cca128ca11982262ca2f922506ee059c0b9853a877b01ac2e982df0a9e1a1435f85412d5e0ddc3c9813f077a362c28986c90d5e110c6ae8535096e157c431886110be20dc42a911311161bac6c385bd0c8a1ab437085b307ca1942221c9ef1b1610ec91292a502e2360440885a10df2361a1dec2df06ee04fc2a087930d7e01ac2e9854f0c7e1b343a188b722260ef491292a522d605c440884430e421dfc68585d71a0d1c8663385d718c5110e9128167027e45ac21d8541088626cc57486f98c8a285c22944438efe0bc41ab8c65047a178a1dec6cd08861be429a8cff0efe0ef237cc6cd0c7e1d0c45e876d0e421cb43bf8d0b0df233fa396c6cd0c7e1d0c45e876d18b61be463347218d5a1b3431f8743117a1db46ab8d830df3144c88044438d9a18fc3a188b910aa22ec43b883707d246c444581fd1ab233fc28986af0efe110c3778c5b02620cdc5ab46cf8eba1914481468f91820b7a1dec3bd18b51a160ff82de827b1cec09e83768ba7174c30dd77705bd174e16f85d30d7e1504395873d02ee1e4a2e9c54f1ad21b3403589db196a0b7c35f85412d5e174c29a8d4f244a5e6c4248d0106ee1dfc8b58c5c8ba701ac2a7861b1aca0b7c65a86bf0a825abc2e98377034b05dc0d245d38d5e35a436683751a021dfc62e864b05c61ab42e986ce8c371d7416fc55105be32dc16f8cbf05be153c035861b0a6e330465a92ed116e1dac9998cbb0c77510c952461b8a9e01ac16f8537198232d465985ef8bde4bb22e1c64b24d60924161862914aa3f1c963828f099a109c4ba45a58a6a170a269c0c724f90de61c995ab2e790d2625b9136866b306c6e142df8a9e01ac16f875f06920de4b24837b066a1b3c45b876b14be36244d885132182270486443799ae614dc30d434985be153c035964906f60cd41a48d5f1ae635c429b830686930de46b38d8906924bb435788b908cf215438285bd23990de636685370d664d5c45588a510aa43b497687431aca19048e6963718b90cd66b48d8b1aea363435785130a6e498c2698c2685bf153c03583350c760dec34283790a6214d429b8d5b1b1a279c6c289b10d7610ec2498467244a1694aca817103fa016440882c10a46520416f8a2486f30dec30d868f0d9e22ec45b883710ee1dac9ab8d671b0a1aec462888b23620de46ad46cfa4824bb46b1468f8c3635a46c68d8726ae22b441b88771116225c8d886bb1aba0de62de81fd0a7e0de447946858bfa0cd231dd1a1066b153c03586cf0c76186c19a964906924d5c452868521da1a3c6b483e91b0d186e6ba8d730c3635ba367c5310a6a14dc6ad8d732f360d2231dc54f00d659243678d7518be340c1c9863a8d9f0d249ab892f0d090d266c68c6906923432342c8ad114a20dc87691470d0a19466358d0f0ca20bc492b46858d9a4bb43a1864118b919466b48c6b0c86518c9128d5c8c7735cc6818c5f0a6e1a5a2e9c513117222f442a876d239a5cd42af458f9a62))) (q (ReplayFast.packedGroup 6 0x3be695952919010066000806b025614dc9ab88af0eda15941bd84b5265222b43a5864b003225145058d1f1b621aec0778c090c3e09043458dab0bba44ba00cc0db000201ac095853726ae0dec6ca8143144e34ac0778c0f048200643458334827b04ac06d800100d604f46d9853502e2153c6e384b70aca218c8e292332f2a30c20b8c37b02e2153c6e341719a9a36cc29a84b70aca218c42f91c5106e444c919888b2a5230c46fa8c9f041e1b7a09ec43b0256000453b800f284a14fc1bd9595207201643af870102e504ae06d800100d604f40b8854f0256061c6738cc5128a334a0c3c54f030e14dc0df85ef060e08fa0dfc6cd19864dec45288af21da1db492096b32652336461c85fd082d061e667818719b905c606d8001025604f4035817119ce33144a284f282e305c40df8ca3128a153c65241bf8a6e1b341c488cd242217ac45b876b285505c666785350bde153c66e413d8002592409580db000201ac1bd81a506f610ec2988537195e0e242499595205504ae00081710702487c06d800100d605c409581bf0a6e4d5c452914721da1acc9af81e51a2625142a7813c83cb153c06d800100d605c409581bf0a6e1acc36693a926ae229487692ed115621544e2914726be49045748c4b0bfa349a0dfc1bf1b3e34cc60b8389056e153c6db41bf8d9a06fc0f282f107121dfcb678747101a217445b83b30762158c2b29113025a03cc19d83390832255c4ad93f883cb34742f7854f1a5106fe29a854f1a3a301c1a98d92825700040b88381243e00040b883810256069621d853f2b2a40d2095c00102561d7c06d800100d614dc29881710702069406d800100d614dc29881710a9e10ec1c08493272a565498b902b205e1e341c68c98834b10ec1d181a52b2a40ac1c489cf0d7605ca0d2c5750aee48f44f48868825700040b883812072493c8f7812a82e35e5406d800106f601ac0b881e50a9e0694298875f1d9e149cae681bf08d5079600081710ebe04aa0b8c54f02e2036c000837b00d6069429880ef037e07949ab86b3114a04f48769147128a4d7c68941e59a663224b828442837f1b340df93570d6615bc45293a92b26312a0dfc6cd2e0a1d0c45e876d0aca3014178877f037e17bc63940ef8c5203ba0d2c1a503ca40d40d781ad216249ac23d41e58a6e113a0d2c6cd034a40d40d781ad216249ac1c6838905c2315c4a28c4a834b18a429b85351a3a1dfc63980ef8c9603ba0c3c5350bdd05c606d800100d610ec1bd84930a7e510caca95cf112240ac1c6892c827b36dc6909357071222942fb9147128d04ae000837b207210ec29f9594800301ac2a081a5000103660368e4680030364000800f0c4a036c0958ce9196226bc6688535118233ec2a786bf0a82516466f837702e24ca4622886310be0e1412288372226222cb4e943f19f104ae06c8001001e189406d88c1027a34d451a8da11bae14d419e86bf0a8251641bb812b02e3192c1d1936505861114223820a827b230406c800101b605c42a7813d030e0cf428986c90d5e1bbc44a91132a520a7c63a41879b62371464e8535096e4ed4a94417191820364312854f28b205c41bb413d9a9604f468f417181b600040a181710a6a12dc2b2886310c220dc42a888b21ee0e7a0b8c2491b62144c36490f511360e8c03d8877058612a46d741439b8a365409ec6c9053d04ae3bc8c8a81b300042a181bd01b233a467d945f0a260ddc2a78cdf0a8606f467d89af19d210ec00786bf244a0ef4952817119ea20442d0845304c233e206cc543037a000400780db28be0ddc8b580d91a6a375cb378c8a81b3003c2a181bd28be0ddc8b5854f08760364095833d0a261b244e2889b112a227444f88770fe21db43b783b5027a191450b8933096a159a09ec13d070a0a641858d2a827b1abc62c8c8119360bc42cb97ab192d04ae6a58385193903660078543037a517c1bb916b087604ac36186c908ba29cc32286bf0926489406c82852b2a277ca4081e4825704ac09e833d2cf2271209ec43b031a352c5368a712a521d242499225254a200c8a382d305aa56540da8def101a01547dc83d30762052426792230f521f42095cc59193a48942898167127500060958001027a036c31281430a9e244c0c38cc519ca122c669418782ee1b340c384170a76144c1c68bef1871061e2988535092a30dc3cf8be8827b44ec000c12b000204f406d84d3030e329c6628c3b048a14d4320874510ba44f4279418789a618943668747117222f445f88550eda1dbc460853b07660b340c3453b8d9a1d1c45e876d2652153c20b41878d9a14c429a8ca3186e333489a92290a26059c34485670a5e473425a9650827b0004095813d030e3314672853512c213ce2a78cd2830f036c09e81870a9e105c289932917de217c42e8ca5222643b49af4417999a17bc66d418781b604f432586250a6a328c666854f28b20e249c18cc306ee22ec31f813f2b9a09241d1807b0866105c6654001830e04ac0008ca709e630ea000c0db09a600041bb957f2e0240aa269c38d071230ca000c54f291a1b342a181bd087618940c684d3071a223cb5988bd117e1db43b783b305aa0b4c29d85130682159c25a965b090652e498b8493244a56540da89a500aa3ee47a69009000114ee65684f3ae4644d2269c54f027e150c0de843b12c6) (q (ReplayFast.packedGroup 6 0xbdc9d9873506d900ee00081c9034a00a41ad835d1442435c26b82f505c209cc17f855b05b6149c1c0861305d2191477893b30dc611f4105803a85ff00040e481a514420b84014835d242909ce00081c9034a288417090d700520d741ad82990ab61b8c13942e18e6e47aa16dc1a50e550a663248613093e19f2139c4e30d4d09c67f08f49031e3ed20d2c001039206942948202834b14a40d2420984120cba0d2c1a5245a00040e481a5139645bc17a8029050e04d20d2c02906be069413882db2d7109c60008029034a189429696850c92156c8d2823f8e624eca0d2c029070218a40d286470a5a5a120d2c00103921d7c4ff915d010645bc51d83810c5200a41af91f30a5a156c90681a48407527c17941a5a91209920a7c14f0a6a14dc5da414f975e14e45e940298002072401483771cde06940a780292a5a0ddc1388001039211744a792251e9604d419f80c5018657ec0218f9f0a9240c403f93c9004a403416481e503e61254819823f083240e43ca902b13e60b820a7c14f034b09c4014837712a5053e01483770002072413880df103a0bd429390390f2a1d7c2a6874d030e489427184e10d4e4bfc04184c506524c6c0a74187a056264c7db414facc63fec5bc8b4f03ce2ec2077c0250036008c127843e80c31084267402980c209c400081c912a600a42a481348053018400081c91cde01841388953244a00040e4802901de0bd40a7854d06a6061c10187950e9e1d3431480db25fe463c269806f00fa051426281a5043657fc8188997103a40cc298852709c2566c309824b005e0f0c1db830b0656249ca43833b0916406c20c902d2cc626a498842438c52191caff8101298d080e03082de830f0b242b2414f8002072409a40ef80c209c44a992250002072427984fb026a50442938f4b20721e543a7902b14a60a0413993c9201a27cc24a82431fc500a6138922500c200040e486c101de138c297881d0c061844223846b005207dca8040ef80c209c44a992250002072427984fb2822149c26a84df1e96053c8198043026a40e43ca874f0c5240ac529828104e603bc07393c9201a08fc0c389f3092a0b82030c37b05fe1ccc138852f088e1104000953d0e6204fc3ac855b040601841bd873323e20bd4398852f0882489414c420380020dec17f873304e214bc22087590ab6111c912953d0e6204fc0e483390406532c43e435382ba1e2217fc37b0e5609c613883770a5248b41a9827106ee000429688390a5207243ca875f0e9a1d3c1e5811722ba45bca40845302fa020c17980a3094a07cc2c28b0322d2188c27b89f305fd0f2e13883770002072427988d52b3e046c08f960086a709c41bb82df800248da138c0010a5a14a40e48271022e45bca40845305e60b7c000817d01465b242c283ca85bf0004138811702fa028c294948105e64574041916f05ea14b41bd87930c665b7c3a795cd17fa178c1d484c284e309c4294920705be00040e4827109e614b429487950ebe15242a6874d0e9e4f2c9358001039240ac31488d5023e046c04b805f19c60a041a984e907ba0f1433d84f70b7a29acb4084ef9afa1cbc6bb435393be0cba16fc001039240e4138c37b027e0004296802b05be1d64398827111aa025c13a801d17fa0d4a138c0010a5a0dec09f82df2b9a1d641d487310c6620e4294802b0a5a0f8c27784eb124a4de413843e38cbe09fa138c4f92b9a09c425483e32d06476c1959517234509c6581866f0cba093c13889b90af621f42c7ca510ab50b7e1bd852905bd161632f866b2dbd0f2e051866d085e0f2c32d86670949159626b89d1103914ee86690c90aba4312279c0df0a52272a077c22101dd0a66371829889a70394bab80e2899f11e4a1a44c384ca156a254c6272cb50d4e43e855a830b41447ca81851e190c1e82b8353060d097e35f825f23e11256111821d20cd122e4918585126100a601280292eaa02fa23dc57308824e82235c07f0106534222ed22508fd114e08b88d48617202c0418a2282e3008c981830a828705c40a1444f89c64bfa06bc4530202108422780d688a719fc33e8425089f191420044439bce0cea20bd0cd1e4e06147d343d39fea3e9c0c090cc87975af40c443b5a12642447b3908f0f063fc21cfc60525a10d4e207841521b50d0ea46847e85ff354c65c8bfb05fe35da0cfc50d033e139a19dc5ad28650ce627f85ae866b040448841bf8cba130a0c3c187037d0a66262834325fd00062a5800082e30a640b8429ba0f2420c14d8f6a84cb1b8c132430b844254fa183c413081a4362170c29d25f90b5630689fa85a709d41448612856f1c148ca429f9fca06047c942618c6618c4af1425f80be405a0f2c94903c908fe01a80371f39082e01680290802021409741e5a04605347cb41bf882a42da0d2c04500863cea0a7cf91029e40ca0c3c419082642e20b9cf0904be40320b8c29d1ebd050e8398f62827b056c97f412ba89e08d431689ba81df54fc1ee40198796406a000c551000201ac095801919fa14dc09e837b034a0004035812b003203ba09ec00100d604ac00c942501df33f4668854f128a337a00cc0012c920004035812b0032376429b837b0a9e36e44a281a51b41036e32596aa80330004b24854f01b600041bd806b027a14dc9ab88a5228e04ac0d2801901de251468f952918e9) (ReplayFast.packedGroup 6 0x141e2860d0c02121c2b894a11d0e2c2456581e71539087618982c683cb0cac901821d1d09012602480431c5d04d60028413082a3baa062c38d072e2a0204ac8591831008e04a802308d2031204ac023018a2afc3038601012a1c2433d40958046031455f82fe80470314170802280830a3c18240239cde017c14485730aea031428e8b91008210b400280390f92535c23c833f099e0404502801b0046022c04a813f0a46123c45480891cd6389451c82e70426153c02180eb0e1a1ff40a489c3116501060628041053208ec020c001018a079428e805f0a520c2c7378041027e04d2020ce6f018a0c2c020835b0ab6250ca78836b2a590c2e0688041818a0104170c23b0533135ca4f423b818a18342d88fd0808301040f2c2891c550106062805f0a4614fc062870908621a8430386010d3a532c020867c818b03140d3c0010391031614c80c481bb001401c830b2701031606280dd05c21a7435087151cde1ccc64286710bce0ca206ec2f3018a1a7435087150442079473780a90a621a7435080c50e2a321411081230c1e1a942b9857505ea0dec1b983830ea2003c2f280dd116e1d1c11d850d080212c44e181a68477480432087470d9a490448b40dd8f6e062a062c221000a0f14306860f0d4a15c43008573066e05748c280c505e608ec73782f50e660dec1c0800126062764147802307061d44166800f0cea0b8c175848701ba270c0d38747116e22fc3b5876f075e2e7c5cc8ba709762e8211dc0c5044208ec0f2c13f0e66079211dc0c50e1639bc0b8c6070c020e040b8827d29ae3f1a062c221018a39bc170854103531a8434e871104764c0c00e815d0c020ca41c0867306ba506a062c2f304420574350869d0e220d0c0d480c4868711e408094cb07d506a609f8342818b06a491282ff01fe183c8c286070c0203140b895008353181c300817107020d7491280be81731a84352869d039206a405c436b8c0e1804b97435d8c0e531a1adc60f0d4a1d441a9c37306f50cae9018ea885bf0584303860105bd0ca641d8380864739e4185c14b1c910c1e02380451c990bfe30386010cf90b867018e7b0306397a16fd25f0cf90986130873e8217046c46a40b9839203640d6882c814f042c306860f05d60b8c29482df0792029a05bc10b016e02e416f82e10ebe15442a495dc85c3181c30086792dd219f216fc54f0a8e577214cc52905e5016e303860100b50a262948f28850f09f419f423f8c0e180411f867884e701cc038931e84cb27b49de41499cda0524724423f8a3e19f210bcbd5171a0e245cf420b82b21414aa484b2838b189439c41a5a3ba096a0afc65b1a5d035e0e2839e80c3182c3028c4680b71404139403b8a9601aa014c029007601842b986010ae21a94307860700b60dc406b8f892b3e57cc040807f0fb1035e030860f0d4a00a402d836b027e1e54170405b80b6035c3998061007604fc91e8005078a578caf989f481af00ec030805b027e180434e8607250e5aea02dc38100c21a9401480d702be1d441b6852900c200ec01486a506da37b400283c50d4218342b98577012e0a1c10493c924d6016c4e6415f80c200a406b860726ed035e00081c90ebe39fa030c0d700c2069401d802902be0bdc975975883cb517c23f415f8052069491380d7805201841ba81a50076057c1a180d682bf0dd409ac733129d035e0308541000207240d2896480c306940148061271a00040e4813500c300ec1c0806102be0694014852705a61d3c9ba406180c2069491240618ebe00ec1c0828900520934000815f034a0b6c105800100520e04126803b05120b6c278815f0a4e0b4c3228bfd241a50441918283039228141ad93b32456138c26a84df2032210c0308325062a142410b81e501ae264418387691042413498981a120a5035e267865908120c8c82e8f5920b203ac9c040618dc60a24286806101ae19fc01683f32a820cec198415f834a44ac01d8029034a08fc3ca815e847f0004a0880010392259417a8995029e416a0d2c529034a48b40d28625007600a41b1976b06ea578c11f86470eb22f6a11fc03b005206941ba959f00fe02041b195e32be65dac000862505b60bfc23785e3047e4c3cb0f41a58a5200ec01482650ebe191c14c959f00fa4f240d28286853318a4296917884cb0b7c1c08299005209943af864723850996185802905320d8c01d838105125dac1af80010392025c5ed86470c8a0b6c132801f0cfe0bfc21783c508560ca41eb858b10f90ca62de954100f213ba132c03b00520004a08835f2ed60d8c934838105120a645ed86450c8e0b6c132830b0651099617a915d22de020c1324329933e00ea185c02905320d8c01d976b00020d7c1c0828926f20c2c3af874d0f090c2e5ed864705b613fc3c2429980764fdc03e93c900fe020448d838105125dac014835f06c20d8c00082990ebe06943a6832e85330a6433e82430cfe156c322922b0bd10bfe2968482834b1524a93403b805200040d2803b0d4a183c1b9837103920e74170875f0e66080a170c001249500ee0d2802900760b843ac875102bd0b8601d9471005100ee01d82e10ebe06944a942e185be00ee0d28029000200ec3af87330e624ecca8d42dba42a156a139ca6912f900ee0d280290002072401d8a2104e60694014872b23e60e02139c55b0417))))) (q (q (q (ReplayFast.packedGroup 6 0x143744119800a184a083c0050d4d03fe002945c81f30014a3640f58c965cda06eca8f2f0a2c6206ad65f1b95034e37684e50ddd0346311867a814f1d1c9b69383014d025604a874681930bd42698994817b001489640b9800a057497f40b7800a03e415740b3800a335a057c6c52f21029e3668c86812b1b143668bc8811701ec519839515b901ee540838914fd017e002832680b700149d94049800a5192020c38d07262b7201fc64106f100e6b088c2c8047093412c400987460022009c0430eed003e116821c801b00cc0ab4009849201ea002c005001224a2002c009002600141e285710ae615dc0068071009e01441398e7b27a239f451e8a4f230207d409f81cd14c500360048005078a003401189f0801b0024020800d00be004c002800f1c06117c0148038804700240a9400d801a39f2007c00916fd0036009800f0012017c01187fb001a151cb7440239cfa003c01f8235002600140208e7708aa07ac004860f0c02008c8d5828f04062a72020c0091cf500fe00993b880730f440098b0c8047002491e8005078a27d4303809b27ee03fc0068fc6801f0bcc004c00f001201b493c9282801f150473f801300121a843528795252500360099218801300240f68e6f001207b400480130052003c00680230072135ca7f8675002600141e285711de611d459b4039801e181c300804100260024006800f0d42183c35285730aee14a4068879513fa09f417180a704110036294800d001200fc143810700261a84303860d0d4a1a741108545143e5d044168501041500361c08529001e0024a7f801300520b8c05e803f050e582c174825d01660b9c0248005007208843e9814502b205940068121019226143b9403f801e181c300803f00831ccc33b403f8026003c303860f0c0200fc29486770f2a27f201fc00f001253fc00986070c1e180412e827d0a520884a5786772c161d7c2a8854d012a1652007c00900260502004c009001e010409f85710aee016c19f81f9007d016e00780d48083181c30087330cf1003e004800f0c025162007c0130d42181c35286010e6619f411f89ed249239fa004c0090d42003c0ad8041020a499c0aa927900b5010602080d480b706bc5114041801e004c07a403f8c1e180414883051d55003e7378009001e39fc009860f0f2a00fc020852913f9010673f80130f2a00243078601058e2684147403f800a0f1435085710d3a0f1c0418118801f39fc00485290026183c3ca89fd00264b24a6486a10c1e1a94300828f016e0cba004c22100121d9c05c40099cde002439980130442181c3008a6900b619e4069823f04c9002600482210c0e1804534800f08d219ea007c01301b900267378529044204ec0b894af05ce004c014800500721a8430386a50c021a74007867b00b600fc0068149292e0484416808b143e002422487730f0202bc701400f802600a4110850f0a62181c307860107020a3c534867b096a133c09a854d0082003a0b8c01302e2181c30081650ebe29a46d241718c0e180433c413b80260884218931f045e15cc2b8805b2a824ef209ac60f0c020a3c2a384ce8173493c05c41258b9e1d7a07ad3dd01bb3d8498f4095a1460ad417189fc8013084c0048ea4804708dc77840138046036400940238026037404a85c5004502560098205004703d40098abf012a03d400980230c1e15c430085770ece3d8414881f5047503d634e86a101ea1c54642867101ea1a840098f6129fa49d207ac0f500261c2c30386010eca19ea07ac6a10d3a1c4400993dd0275025604a801301bb0374494801281bb1d9c26b81c9109202e204ac0130d421a7404a81051c5a004c04a89591ec2049204ac0130d421a7404a80dd0eca1c5a06ec0950d421a7406e86710e2903760098765012b181c300867b0d3a1a8404a871500260bcc7b087330652537c11040958e16004c04a82de802739bc00985730aea037428e8b91004600141e28e7f0e1203d40b889f1026a39f45bf85710ae6013c47a81b311e105c600980dd0aea15c434e8939247904d62b88577046103d602f801381ba135c73f80dd002614c425a851d0e66143c01180410eb6003a020c571008215cc9208b35165a2c8c59f855f0d9a1ac49934041916e22f43b5876d0abe5a7a01fc283067d004e00980410d421a7401f871301ba1ccc1c085210a464a0c53040418c02181c33d803f81ba1c2473f401381ba1c3c2b9857501ea14745c882e7085a0c2c0b2801325821c3401186a10ae21a74020803f009a23d4478800d10f206cc2e38e4480830374386870f01ea04d41858005078a183c2b88601008104d63038479067e2814b7e40f581ba1c3c38680d0809301241f380f481bb05c42e2869d0d4205c438a8c850ce204d4144822102e23214a6481e50dca15cc2ba82f51cf2392402280dd09e213d4ab28e7482e30bcc11081711cde3b240d487330cea0b820d4cec90c0246940d44171844245bc17981710442008c73f870b1c0639bc09a918502ba001401c86a50ae615dc17a873313b20e04170800d06461f9412e92c1060e0a620b8c2f31cfe1c2c737873302e10c2e00283c50d4215c434e8233078d0c1600285711c1a3a1c30a8ecc85ff01cc03684cc85c3183c3008df0858f183c352835285331dcc3c0800529da53e473142899cee03cc735423b93ae) (ReplayFast.packedGroup 6 0x13d4848820f026610143d48791019d020601b8297001659dc7e581a31fe204440d68f67031a020484a814b09ea42442109093133255a2040c08124a500de0d7908d035a3d9c0d18ff103d2045484a803704221674370816b085a10a4211813882d7058c00584f12cee3f2c0c681810a4900de08a909502c6002c27896771f96068c7f88111035a3d9c022818d005a07440eb9065006e08345c8909102d6149436b81818352000450e416b812210b42149093211e55b41dc92f882734244849908f07720fb208ad6771f96052c0d18ff1035a3d9c088818d02661e943d8800102d5033e7b3848f094638d44cc9092802b109419d85ad0805002e0d18ff1035a3d9c04896771f9604440d7908d031a002c84a80630f521e4400a9093133255b4a9d9507019e424483a8297091e045409c8443002a19fa09cc42507ee4264114939120c904560d18ff1031a59dc7e581110016425403187a5002a424c4a681ad1ece1ea43c880911332033c25b848f2ada42443e183c727ba423c84a83ff076e01da00ac18d03463fc400581812129002eb3b8fcb03463fc408881af211a06b47b381e9031a143c0b183c3001612d40828089133641d416082a112e625c408a81390ace1e5c31e91ed0f56218419b82ef0002258c3e787f30a560854181400b831a068c0d683c31fe206bcb3b8fcb03d2424c005805109fa559c2558f1b067e423c22b81f1137a0054a4689fd21150cfe27e83c709b61e3c3fc8fa0801706b484989992cee3f2c0d18f67031a42441da83cb081a002c19f43c3885a10a421183b4830359dc7e5811100c61e943cc816727ba0acc0c083c2879706b44b441e99ec240620c0cff11f4206040f480ef212d0f260008126810f021c10983ff076e25ea1e3d50b262e3d9c4cc848f2a690f0e2958fa0873f128c98b433f89b63e82199c7990a5503bea6b833f099e18a407741db821a0ccc18081da8473447495c945f291a151414182770cde08e21bcc62504390a06586828106f23672140cd5907121b343a38281116d0de614088b71ab20e2490091e323f219046d68d9123f631c2140d113199a000449e8bb28367189c21b86491f5206cc140948a80830104577836b87260e14580435d894656c21adc34107610d4e9a089c683830704256409f813e3daa1a3c497106e57621a1c6d5020d0ce61c4816e852b1744957948f2b1d05be58b850f05e217e43f986af067a05ba0f8c3391b3a07c46d0829504d231b20f8cb05000235445828bad068e30041ad8c6d067236740e4834303e20d4c689435b871e194c9b643538a524e1a0f8d12924b207c42fe88bf097d0d1e6cb8bad03920ce46ce8b050c5202f4689911702d2367c0f8875d0c9609240028fee868706f45d68d970e822c146cf91171122344c2ad81eb07010ce658283358dca00a214ac2972ade344c0f8c34f03e231b436782951b363684365877f19890a56bbf8335175907c66898d9f03e236646368d510c2e0e14ad68cc483e3367c6368d131aa207c46ce8339052a331219ccd9f1a2607c46ce8d5118da1f9c19c85bd0ba2366c3638343067a33121a1c6ab070a59e43764339870a331419e920903c226e20f8cd5118da0e1412289f70dae1ae42ee83390fce18a40f8949b0d46164c0f08cc51b421dfc90485b70c821b2c19b87e11b36314c3c6928d0a464c5c263888086730e1412283391b420d0c3bd8cc4868719044029259233a22fc8f182a30ec6366a19cc9f70b25028699880a101c90cd6636854d1b1e1ef4582432f8daa0502195d1152ee10c9e559831b9576510418d8ac3064e229497287270e522ad455e853106530fe444389d514310c9e5588317158a43b4191d14726bd0c6e5578ab105e20c5c56288cf0d7e150418d8ab90dc611842a38107156e0bec31f878b02ce0d5218dcab105e20c5c56283891576233c36696cf0e8e224c45b90f722262b049c4823102ce0bec17c878a862f0c6c3408ab10aa229ec559838706f60c5c3a8831b0eb60494815431b8eb20c5eb438681039251ec7d5400f8636003a053c0af16521b245a1401793ba005a04ac0a701290c4e314813a862307b4250926a861708dc38a40a181420462121c64704865aea0aec40702b90b7611182dd068d0c1e07d92f2800b00148b840ef800a03ba0afc00502bd0c16002833485e700142274243800a090a16dc00505b50186002806085d300141f1412b800a04aa169c00505a50b9e0028338827b001409e41bf800a06fa170c00525fd0ab600282ac81c300140704251800a094216fc0051a89000e0028002858f00143794281800a0a02157c00516050a66002921685230014a3a428f800a307a144c0052dbd0a1e0028488850b0014504427f800a09fa13ec005050909ce00289c884cb00142d74259800a4d0a11fc0051a3108ee0029708846f00141884235800a294a118c005275508be00295b6845b001443e4221800a5bfa10ec0052419082e002916a841300142524205800a5a42101c005281d07e6002962083eb00148b441ed800a57320f5c00523e5079600291c2839b00149f041b3800a54fa0d4c005271505c6002876082cb001418b415d800a19b20acc0052241055e002941082ab00149ea4153800a11c2084c0050211052600290008283001483f413f800a205209dc00522f104d600288a28243)) (q (ReplayFast.packedGroup 6 0x2ac4af406f80de073c2dc8a2900ae013c525853700a214fc2a58a3520a200a41f4878d14cd01be0e785b91452015c0278a4b0a6e04bc037806d003a006c025807100e605f4aa6843b047e260c06585291ea904be02b800100ae00a405e804f0e460dec02b802905fa015c037801d025e037c039806d00e215a410b8d25039e156c281846305da5534495890d294e2422176c04b009a25da10dc3650281073e027872300ae073c06c80290eb63eaa0aec06b0175013e02b800100ae0364014821b0a520074296830305da01bc036804f003601c4039956f05ee1b5c00f881b285204bc3ef90a902ba0d9c45084f284370c0c176893700a21e3453180d9009e012c02682ff0436167c50a82f70dae0cc438589948437013c025804d04350c0e176893700ae036400e801b139e05f41bd967a85db15040de802900ad0bae000805685a30714a8d4271a28a1d0a133c6cb27d9086e7d88f45031e3f7210bc24905c6192c96a41cf8dba0e7417b9292838f16e448a40cf872a47e202bc06f00da073c10b80cf00ae1cec47e40cf91ba033c47c81c711ae0e641ce83271202086c465889911a5086e0e388d705ee085c02b88fd049a0dc4294806f009e0134038882f069a466a0e3c34f11f2033c00e801b043624041d388c702fa071a10dc8f9069e085c067805711fa007400d821b119e0e8c0be895284371b1410b805711fa099c0b38952842f033c10b821b11ae0e9c1d18901064e09c447c86c50efe234a138c0cf042e0e8c19383a71202086c46b806f00da014403880730f1a23d4365877f11a1086e1cd80ce842f033c00e801b22b2231c02b88fd0096013417f821711f209c41bb821b00ae23f431980cf00a20ea412481cb11ea07e447283e90aa6239a138c0cf00ae23f41ba839911962374036804b009a01c419382ed05a2280210dc7571329085e46381c78dca2374037806d00960134038807311a20d3419e8270819f033c0e384f8819f01bc0368529039e012c02680ce838f015c0de88fc819f086cb7988c680af015c037806d019e239c2a581c6819f015c037806d09e2071c2a780cf11c9015e02b88c70a9e23942a580cf91ce23b4175890105fa23d492088bb106e222c4719225284a059c46b90ff11b9015e028804f019e015c47a40cf85d62404476804b009a033c10d8383042e16e4471895d11a5085e1c188ed05d6240431c86cb031a085c29885270606235c46688dc86070bac4808531277e23c431188e5248222ec41b821d064e4d4c91288e2842f44ac0d440cf91da0bac4809241116e1dac45d8837233a18e40c6801d0036012c0be852d0a52007c25a830311ca06a411f832701960e5c10b80cf093217ec33782af05520d9c2cf8f74860707ac2dc88cb11c614cc43642ff80a2012c0268a4085fb014402780578c8a015a175c5510a92239c037806d039e193447a805100960134463854d11ca0fa47dd8f4f20a606543a8903c85af18fc04c42d58c3e0b4e2d583268543047c17e817c84df0d4ca94426d867a16dc40783b0848710dc31a8118845b14dc19342298c8e07d210bc63f01960d1a108c24905c64da49e59268841b27049f3871083d3201445d83f483cb00a456b41d194de35741c38d1e838b15042978445088e1afc2a392250a9208b40d4c2ff003d05be2a0816f0d7e07120b7c03b02dd0616362833882df1d74069c0290176034c2a097650d7e062457b8ad115ca0e1c5e88b330d8a05ba069c0290176150435f818911d223ac55186252d72516457b8b33071e4e0c36288b9117e21543b7837715a21abc19e89c721ea22641ad83af083a1a0416b825301a613c416d413baf5a15f205dcb9f01762d540c08bd515122484014875b0b262f34ab791dd171a2dac2ef8b7c81772a24014862903022f543ad80bb234a2f4a05dc18117aa1d6c0e486290c8e04ec12180bb05aa0b4c81c413b95121c8c0e88bc503022f543ad854d177607241068bcf07d224842c98bcd0c52191c0c286770b7a4f9c44b902f10e604ec3b584a903d24cca0c2ca890e4607445e2818117aa1b442a68bbb039208345e783e90c8e4f4c817813b030a0dec0f284c5035104ee31486470a4e04ec1bd420d8eb61534314878d0baa112c442947d04560bac210899b07821c64136826f09e507460c0854917a906060e881810c521d04108820d049a0b6a106c8c1041a2df2108cb7d01fe2304106cb8d05e22f4c3598741042e4fb43658bcf0bfa00fc5b541d196aa07445c6820d031208445e98229179a0a845b586ab265a22b4953809d179e5b1c5be42a196aa32445cf422996aa08445e981890c3e08a45b586412b3908a60e88b8d0c46156410e4211831207445c68b55173e08445b582158ab20de2108c89916f908360e880bd171907a629881bd029d07460c081d117a62d540f4948f08962f3c31c8099173d07a65be81d103022d545e9861f123e00f45e6868b284d0746460818180522a220b5c593254904e60358a88822b114409340cf81b23d62005d01900160722040c5a7095e4f9a005d019035a06bc7b3908d001641d416082a1006f0004193400b806e0a5c027800b09e259dc7e581a31fe204440d68f6703d2063404080cf212a058c29295671e3603343c787a70fa2420437e816a819f020401b800b09e259dc7e581a31fe204440d6818d0296) (q (ReplayFast.packedGroup 6 0x2c8a13ec38904825ada11cc34f159e08e4592875d077908e635f8541030a2bd2050c48f0c4a0a5c3ac86472eee01ec05081cf819607247ac41558d560cf4393872f11560f143f9885509d2271c091961a809708e456d875d16862c04599945f02aa0ddc577804b0c8a192c5a0930d064e1b1c137415596762d0c11083751652029c55690f70bc2226c2de930d0e96073a025cadb0eba2d0c5808b330d5e0cf435f945f0a8a17b4577804b165243dc44a91132a5201d610583268097189c371810708c20bec0aa804b064e0464174827d1992093c03a8123145508e611c8545058a182432e920a858b15142858377067e2ab435e8adb0eba2d0c58083e1135659ac97b892703ae07842de866f0ce22d0424086c7015254b44e382c511361a043a59466867f15141f0802286730b8c12496d084c75e643fa8308845b0eac131401d803a3d4a0e7d5d3039d03462ee80d0841b15242a6820d23ba08b43ac8d28845b4774106833f067212dc6ee8d330d92144c686822d195d0cfe3ad87591a910ce68ee820d1a7a0ce4035875701a50ce63ab855701a5083619c820d0a9234b219cc54923ba1d6c1068d3126a222bc3b68533227a1534690420da3ba1d6c19c89450a9a0834693433995ca09a4014420d8a9a083469143038d565d4a116d0f50fd2159a106d351115e1db42999328806f00dc3728029064d00de01b8c5516c60834116875d03920c0a116c33f1896083462c82fd18ae47e445b876b189e0ce46248c57288631441169332867f083462c8547189a0bf41068c590d9a313c3a388b70ed60cfc4608c56867f30cc52f832686734b943598c32841b5dfc15381c90ea215346258549189a1b4435d87c515d20834a37431b86362e941ca8d0a86370e3c1c48b92827f25e409f42eb869e0174b3082ea86070ea402e9046853f0a7c82142ff83ca2bf4a948aea85fb017452d82ea85db01cc08342eb80ba4a8c5d442e58eae2842150c1e128a509b63238312842f4c1c87b4215a39a49bc92041d38d661874ae241cf8e0a0c9a056d65f064d01ee03d8a91039e22948a390ed00622a4c0568a7f26be2a0209fc6412f1102b603d8a9100622a4c0e788a521da02b41939793150102b603d8a9100622a4c0e788a521da49040e9407b80622a4c53e80bb00f60c9c0568a851502031410391f914fe22e442a813f151e43dc1108a86827f00c403d8a9314fa0c9c1038a7f027e556453c413f80622a4c540807b064e29f41038a7f113204fa056c07b064e29f40188a93015a29fc103c2f1007d02b6056813f851e2a3a056c031152601ec193864101762a0406292011172215453e86c5138e43dc2de8a8726e600c45498a8d0d9601ec1938a7d150203148f188b910aa1b8c14796a3151e30344e3407b950201ec53c821514fe29f40188a9307120ddc58a873b151d01ee12480bb00622a4c1718a81042a29fc53e807b03d221dc41b91c50c964d94219825d05e20a5c14c820b150a2a0c31f84b723f249f41aa88b7018e02b40b391132e1e251c0fe820f0be22a3423291430b460f1409f85bd25ee303209fc6d70d6e14c408382fb05f204fa0e9c09d1519073e0e78a830c3a509c53e41cf950200c4549922502ce43fc53f80570e4e2a2ca2187ca824304bc1ea802280431b540104057a44a05eca41801a806315245438a8114fa2f44548803100ae29e488d88ab10aa02ec87b875b151d015e02b8121017a2a3a090c057049a073c4558855150229f405d90f70241073e5e88a9121f208a4541405795022f4402b831b06f65afa0aac04b02a9015e5e88a91006229fc3ad8a8f070a09b453e40318a9a15245438057151e1b2401885bd23ba51c41938a8114fe09bc53e40578d761b440e792250c8e189c95b805704e5073e54181cf0241008635d92b1017200820e7ca85039e2a3c01880bb0b7a20d42ea8a8c80632a145e88a9103a600c45418549150e073c54786bb0e2202ec28792630d62022454541cf97a22a4435581ce806300c4090c549150d00c60e98031151e0504912811f0c8e0a9c01cc627024100c627892b915162a1405d843b0a2614fc2d08a8d0c8e5d2490e80312ce6000c01c41d3950a1b4436d86d9151e2a1c54681d315064ae454585a10a2602ea0e9cbd115221b4454786ab0db62a1c0e7d7530175006e00d82a082d7006c0b540d78036035a0e3c01b12b1016600d805880eb006c03a41a980360b920c0c01b14c104fe00d878a825f006c0e940d98036081a05fc01b115102ae00d88748113006c2c94073803621ba038c01b0d2501be00d886880db006c43240578036213a028c01b107d013e00d8826809b006c09f404b803610f2017c01b005d007e00d8088803b15747a8401b81b2073c02780570052006c29b8539007627e42dc859a8037015c014812f0a5a14a4036804d0036012c00080510f1a073c00f892b038e12d436586390ab609c4287850280370134028805700521e34097852d00da059c00e801b147a00ec4fc86cb02fa06042dc823f14262cbc4b9404d8892015c000812f0a5214b4036804f0096014402b80290f1a073c00e801b02fa06a449581eb0d9618e48788904809704bc0e7801d0036012c026818d133a416c0be801f06ce0aba036c12f039e013c02b806d003a006c525853700de02fc50682eb02fa14a40d48f1103d6) (ReplayFast.packedGroup 6 0x512c85a407780ee40e47fa80b7016a43140318fa702c603bc047876702fd03be09c8fdb00c63e9c0868147008a06340c781911ede42d4a7881ab0c9e078c793817f0962002c84f80f12182088c94240b7852e40e405b81391fb6018c7d3810d028e03bc7b781c9031a068c7fa95070f1e1e6c1e440ef835a555205bc0b72071033601494f2816f02d486280e701da59d40d68f6e816b11a481c40b19fea018c7d380ef07a5023e0318fa7027253d47ed4063a0720554031903902723f6c03b8ff5011e039c08180f701fa002c7b78f27031e02dc864814b08320334247849121824c5c85e80b50f4a1ea43c08791033a02c41679506816b01dc7fa808f207203dc7b780b7219204e47ed814b0169033609c896d1fb502de03b8ff52072023c07b80fd18f63c9c7b784b500c604e47ed84db09ae42f44b590cd2832060c2478491134643041db954e816b04440c78132811f538c81c4077a49e40e2031d0392ec63fd403190c100ee04e47ed8111011e42f405a90c9082a13c481c821f1bb60acc29d40778a0e40e40ad82f280c73fd404790bd077204e47ed8111016a432420a814b09e240e410f80631bb602dc3d287a90f5a1f0c412884500ee0f3c0d08519089216fc24784b7219e431408296e8816b1374173408f89b602d479390c909e240e40f782a104b2023c7088ff4811f40e409c8fdb02b6044404780630f521e44933903902b606b40d78f6f216a03a4066953b053a41f484581030456266c20f8427218254e486242a1a07202ec27081a3219a3fd40c1804c83df04e47ed818d05423fd40c781ef1edd0a86bb1903884b3138429d421fa07204e47ed818d031e4fa407b8f6e83df274c81c40b5a19207bc12c821f09e240e40ad81391fb602d47fa81a322ad096681c84e102b614ec93385551031087e81c80fd031a4fa20f7d03901fa056c2048419083a103c063801f218a433c86085d906b9074e1cf90bc82bb05fc7fa40ef81de05fa0aac2b3218904e6b3b9038824b427c10f906f213e0864113907d2e52433a068c27b0b1246ea063c40f082a43041df90bc816f54949fe84f507dd02b6278815c813f1adc399830a809b2bdc09c81ef009a2b941c380ad1666027c55182d71626151c58f84cb2485027e09c80ad16662bdc0268ae5070e07bc04f832704920a6458991f9116e16dc56840ad813e0c9c13481ef009a2b942a48124809b01342a6809f064e013422082590c462cac57b813903de2ccc39388a50a8e43b49218b1e809b07bc04f832704a60b7c583861d0c962bdc09c818d162610d405680c7009a2ccc1c791f90c7e22ec45b88370ed65674393849703122cac25a8623016e0342026cb13015a027c193825305be2c1c09c818d15ee07240b781ef07420a9c0aa81d306de18a402641d3a5ea4bcc9e48529110502b604f832704a6192c09c818d03de02b41d08549054e49ac1658b1f03122a8c0fe8de9115a21dc8d8809d165902b609c8af703de2ccc1c791f9116e1dac0568aa30b0e4cb2056c0ad013f04e40c68af7039205bc0f7829707160a84572809f1666190416a81890ebe1aac3629697154607ac58980cb03a64c047bb835f2071074e0f7922515a2074c58342d585422b9417b86d705aa50a459542d583de2bdc56886b3013e2ccc32081390716185c39392b52b8a229459686cd21da1e3458f91f907fa2c4a04fc2a115ca0e7417b86470a9a2bdc0b782a115ca0db409c838b052e063458980cb0a5a027c189838085432b4416a824515ee07bc09c838b128e200c3f996c315ee07bc30b861d16562c1c04481890542447216acb33040e2b4209cc0bb0a9604e2169c1ed064d055629c85310a9a191c589843505a6143c0c4861d15a22bdc87c88ad115620dc42a86dd0aa20b540188b2d05d216f42e8815516550ba6b39870507ca0c9c32180cb09350b5638e86c728c2589c4e38b2b047a16f4360862322660f640838119088e01ca169c1890d56187416988950ed615f2169c53915a214e457b90f50d92152458f41bb83762142138c53304e21a0c93142c58a26159a137d71509cd08e611b850c841f0bd452c41ef82de2cc209dc18d070e0724815875120710496050813903122bdc1c386ab024a2a8c120932d114a451c4a38ad0824b2bdc35583870e4618a4092837b15a25afc178833d064e482409d81e10c2e5dd459541258d921c8c2de8af706f62b44b5f826f064d02be35d8272814302845938ae301322ca432380af164a1d6c04491dd2d122c84193807b0c2e5b0c56740af81322ca4057831723ba2c7c1d28af501422c9c3728ae30aa21534092807b16220e1c815894506fa08140f840af95ea2b8cb378ace8143026459480af064e02842a68b10815f02646ee8b2881332b8c11c8ae3164e2bd4346820f013207bc59286ab071202bc34c82f1159d07be10583270b56185ca218b208133083c3138b2715c62a8430f82d50c962bd404c82d70c722c4459184c103de1754225867b055607d20f7cae3071217cc34680af03de2b3a107cb2703e20b1459086b115c6083c550932d114a451c57a812d159d083e0f882d3064e0b1459086b10c3a2b8c57a838923ca1c9c59188ad0bfa1c1410792a7164a16f43e081e12e310b4e30e85ab15c50b1630e8ae305a62b8c1628af50712595459186cb03a62b3a162c6392caa)))) (q (q (ReplayFast.packedGroup 6 0x1aec368802b02e205f405182288047008c01680630dca021c39186ab009a151c567808b117222dc42a876b239a4d442de97a11595022e0118adb005a018c362938324821d0c56a8641064e153c03d83950b062b1a043cad900eb1504031802d0882008c56d86490c4a046411e8ac90a5e153c875816706c601ec563832b127d018e0f2807500c606f456c4063805a01d42a3844100462b6c297816700c6073431d898115a62b241ea91d7025e2b1a031c04d03ca00b42a38acf159614cc031407583ca00b4298854115b201342a38acf00c72b2435d802315b600b4366806315aa1b4c2ea844b0282153c03d8cab0a1e102a031c02315b61b3401686392482233445b8ac70ed607ac4368a96805b00b456c803311820792019c03315962b340118adb009a12dc6f088bd0eda018c1628ace80c7013456680331596008c56d863f1bc222ec41b946307ca00b456c854115921afc45e87bf0eda12dc2a5807b038a4d4c1c781670ace065c193850f0262072c371826e806700b456c8543006606f40f2403380462b6c0318ac700662b3c566802d15b201b6a2f806d00ea0dda036d22502ce0ac2031cacd00462b6c362802d15b2150c21d8379064e018c89d807a80c714bc0b38b2e8067008c56d86c5005a2b642a1843b159a152c895807b02ce00cc1bc8b2f064d00ce0118adb0dc600b456c85430a9654f489586bf00d900b6566808f159e02b42a5808700462b6c04581e51bc222ec43b805b244a48ac031817b02f22b4c016803307f60f9443f8ad4810f008c56d808b03ca1b8c29f92252a7a021c036408b80462b6c36a86bb0a7e147404540ad811e2b3c5668acb01620794056804d23fa2b4a058cacb00462b6c5668591009902b630e802315b618fc36a86bb25521774026851d0e2e0f1429982392e7e0f94415883328c5023e566802315b6013497688bb116e47143b5808f15960c0c30e853309765cfc0f28a5715a5023e04786b10d562b4ca2181e4811f13c404786170c762b4a047c02315b62b3431f91188057509402b8140804700ac011875b03c9008e015804d0eb22b642a48acf0a9a2b34355851324c62b2c3138647244a008c0fa874d04e60da4083402bad0e191c0158acb03ea01ec8ee9413064e1534566896f039d00ae01581e5011201342a68ad3159a47f4a3d8ad880571524567854d159a01341818bd115b1008e35f8ad90c8e15342a48551159a2b3c1818acb244a14fc0fa806307aa008c0154087a256018e3608ad30a52018c0478ada80c71afc56c8617091e189c354843b0c8e15442a481f500f62b3c02685130b422b540318483078a4c5cb3985bd239a50c442d40638c8e123c34d808703fa013435484b509920ffcb3985bd0cde47343aa889b07060aec8ce8837064e190c031408f9bc222dc3b586bf0e4e2b62045d225268e01b60b3806d020e2b1c1778073027e028c16f8326810f16ecae485b481030dfc001406781c619240a44063819646a2023c741011501162718164806b1d0417e4033887250e2009c03300250036023800c803f1a6c19640158daa1c6a001d039002a039c1a28f6f01da03a407590c51e4e422c330823508da000a00ad03902723f6c0318fa7021a051c00a81a7024d005603b90c902723f6c00f84f5218213c400a90c50832018c7d38147006a01143ce922300ce427c0ed82190446089c837907d2116433c0eb85ad0676020406890e505560462033c1391fb601140318fa7006a051c03b90c9002a431420c879d24461e5c3d1801f09ea430427890390eca002c11290cf016a53da00fc1391fb6018c7d38a1b02723f6c0318fa7028e043403b90c9002a431420c812700521b9405b8518802b40e400a80ad011e43042108077219204e47ed80631f4e04340a38045020a1334313844900ce13c4288931707fe4f4c25590bd076e1914043897b079a046400f881f02c21e8484f81290446089c1d6908b219e09ac095406782723f6c0318fa700ce55d44bf4067811e4304082842100ee432409c8fdb00c63e9c0868147008a019c05880c70346455484f8223044e422c33990ce811f02b403b90c902723f6c0318fa7021a051c022840f09ea031c81c8105011e42f407780f108924fec3e1884d019903c608284cd000247fa077c077219204e47ed84f5081e018c7d3810d028e4a5ca05811508921724b7490ce815b04e403b90c91fb6128c86084f5091e018c7d380ad207204140868147008a031c04790bd0342208c41087991096049c066c3350a31031e01a93810dca0332056c0772192103c25190c0811f109c109812502c2007a00ac077219204e47ed8015018e13d4860808f2072018c7d3957911fe0572047c13920723dbc7ed808f015a031e00a806700ee432409c8fdb00c63e9c0a38517016f18bc425406780ee432409c8fdb00c63e9c08681470832105420e80c7218a42f48679039038e04dc3d2879900ce0eb42424067a986263c2398416802b005409c8fdb00c628dc7d3401580ee432409c8fdb00c63e9c0868147008a13c427a90c1024e1e7400a95332a12074c862401582723f6c0318fa7021a051c09387a1108a01dc86484f5218213c4033851b207253d405b909f2d7a088c10c8425211641f425580150556057a05bc18d016a433c1129167211502d609c8fdb084a25047b7808f832a) (q (ReplayFast.packedGroup 6 0x92c33c8079006a305405f80d900aa3c2c7f2900f200e0514b04800c80c7151c2a6844100be00241bc81eb051e00a41938b43014e1e7c5544035806a018a017c10301a200bc6608395194103460688b83070e32c2081c00900be0c6c5f080ef871e0e1c6a5409b80e608c202fc009118200a457e404b8daa1adc1d4805f061a254428697a72aa100ee368875702821cac1b091068013026cbbb809b0a96026c000803b00962b74178800115ba2bd458086bf0a9e150457996af007e37840368377064e22ec57882490746192c004843508b22bea025c1ff013500ee04d81ff0076026c00086bf0a9e15041de96af06ee03bc5778b1d00962c3c2a580a121ee226c44a88372226222ca948b4101e3002419340ef8a82026c2a786bf000206145708de11172215487b854b013100ee01d809b8dca006406940818db22ba200ccbd10031011e7da8f49032a407200cc6e5005203bc02381c9160201ec19e80f1203640a41ba87330032012c587808101360d8c1af8f07203a116c1c59021064e156415740f18dca072411089df1652144c82c90330e66546c8b78a5881df011c372810301de011c19a8b01067a03c40b38080820700a457740f1870e1a42023c6e5005203c4081833d008d03c6372802901e1040e08186e5005203c4023cadd008e0bc49c18107916e444cba1808081e31abc35f80f1067a0bdc02d85410102041c57a96af06c61b8457d82150b7e2be431582da81e31b1435781090e8622e442a86ef0a26040c07841098c72190431f832704a6040c57d8af30c4a11ea081d78701dd03c61108af481df1b9403740ed86ee000a068c38901a103a61c48809025903461c78b74819f0bc4357888c819b083401b40c782860a6a05bc64b046602dc7e3883c816f1c2caa540b58a6e4ca4453938e8163195c3318118815b128407d821d00cd02ae3ad88d881471d7c001408f95360e2454c408b86f6000a03bc017155614cc54e4039811600bc2a480770d7602ac0178077054e1b4435d864702e2023c01c8b98811f14b40b3802f17a22e9c03b808917421ac430b856b0da2050417782a70706023c5c280bb0e3a191c2a68b9b086a14cc1008b4d0c5207b40028b65047a190c8d691ae80ef023c5c2802f0a922e7405d8bd1174e15345cd8ba506062e64912816b00ee059c5d086170145023e0178549173a02ec5e88ba7011615345cd808f054e2e941818b99244a0484114408f873a00ba045c02f0a9a01ec014802f0c8e15045d3853f173201ec2a4875b173a022c45697b116ed022e5cd8b990176471441b923311162d345d186290baa176cadf40818a820b42017c02f00dd014629b807a805f2ea44608ba7011e2e6c31f802f0a7e02ec5cc80b101162e7436a808100a222b41e288372a26518c17a93608117022c976402f91822e9c0478b9b175200bc5cc80b1015a08c2058c63f0a1e02ec25b8270815b252c1e280bb00a310d430e84b70a6626dc040402f91822e9c0478ba9244a189c2ad81670a3a0cbc615805105de047c5c2813f16ca09443258209005d023e0478b990a7e48940e689812886059c11e83d5174204bc30b8b850147001c5bb408f811e151c5ce408f975202ec366808f1746020445290ed0e8619042fe8b64811f2ea405d9241011722dc3b58081a5ca1acc5bb4077848209145a6820516c901be014807a80c701741758b9680af00a400b40218002008a00ec6290525005e031807b002e48949ca83d5003a2ab41148bd1025e0e0454d813b153100769ca83d50c4e018c0108017244a14fc3a0801d153e1924b0885470412567c051801b011d00763a0939507aa189c031807b0042013400b9225087614fc247855b0dce01bc54c823f00ae04bc1938077050e0abc06595a1003901be031807b244a059c1ca80cf116e444c04082df047a01ba040d44500df0d640114063802e48940b3855102ee2ab454c939507aa01bc1289135064d00869128627272a0f5404580210c8e08a4104812f10720692010c08b002e14fc0318a9f272a0f541e28329023a523455586b10ffe4894556855b00422aa46f088bb254e16042df8aa70c8a07d409780808117005ca468aab244a059c2a88177155a2a6487f8a9a802f005ca4683810005018e0d99610802f01349ca83d5244a10ec29f806300f6152c249959502ea06e40da806f04a20c9c00b808b0952567c039808e811713641ed843b055e07740ef81070dea579c29240178c4e10ec04584a9050e19d40ee81d9002e28c2045c1bf1f1206ec37f829d003b00747aa4063a72a0f5431392250a7e063404584a92be2567c00d808f00c5028ead080a305b5023e08480770dea0b22031d2250a7e063404584a92b424e541ea8063011e151c0e680a380b204bc22991f106fd023e29f818d0116018c026855b041e14fc91284a92b3e01f49ca83d5031a189caf8801b22ba489425495a1272a0f54a39825f08fa465432281f5025e0dfc27b408ba72a0f543138063244a10ec29f84c10cba0abc337855b041204bc00d88390512018412d811b00ee13ac15b847c80ef13fc084406380ee1afc354854900c64a94011922502ce4e5411483c507aa08f4097805305e20d5c4029259254e22c4884932d167101de29f8551244a189c9ca8bd10c8e08a41ea812f06fe018413984eb0e9a01da031c551244a) (ReplayFast.packedGroup 6 0x3e604a80ef0c921b5c00d409580a61b0c36686cb01422ba428e85d5001d005e04a801681df2b8431f8743116e1dac03c853f06521c9c57340958d8a01e43558095117222dc42a876b0e4e4e3c5738531264102566f08ae10dca1d04105854f0a8e204c04a40e78b6e22dc1fa92512221038612283930c821d1205ad2e52236002203bc07726020dca024c0210005006e912853f0a9e00ac0a08017048654f4127801a801b01246518cff016a347c0778b871a2a00340f89243116e1dac073400d81de2e1c05a8d1f19fe00340709785127e478c6888a651a35038667f80ef0092328c05a8d1f001a22dc45f876b0ede1c9c1d88d17066e0cf468d851d01c103de36288ab11724c9415c40b5809203c468d854903e202d468a40f19a2a022468b854d1a221d6c2a481f10da2012435d80f10a6e2b7a078d333115a22bc43b876d0ac6143c2d483df0e2103be0008ade816b02d456f400f8e2e003c38840e794be2b7a070c6b90bba314a06ec2410c3e08b43c340d983ce0904ad2878707564b2a00fc6c100460cdc180801f23263d6a03bc25326610016002807681470014051408b800a022a06ac00501a9034e002814e81a300144f240c7800a1e52062c00506d903060028934816f001449840a7800a1d7a04fc005179502660028bc0811b00145b84087800a2f7a042c005155501e60028aec80eb001457f4073800a2cfa036c005163501ae0028be280d300145a2405f800a2e5202ec00517b90166002837e809f00145c0404b800a2ed2024c0051a3901060028b5c80670014610402f800a2f5a013c0051671003e3818049000a0dec0074013800a0dea007c7030e1a1d6c1a580130cbe19ac007854b046e05948c8805901c2070a007c02f002619ac32f834b001e1d6c37b87030e1a459c0b280bb009213dc2938119045e0a4417c802700e609540194027804e012c020855b07e25caa025c1810352096a017c0130e0606348b38165005e1c0c386875b02ca01241a586f700320a44039818d22ce40ac02e852903520164020c3f3047100be11b818680271bdc0078013005e0724381875b0e16290c0248291061e484c019c035205500be1868140802700bc38687030eb6003c385804906961bdc0c680010a9600cc03582e1014249e407380fd01ee012c2888515035e290c93483270082420c85690b31e3e3dac112808d0025012e7d290c31e463fcc7b6810f0f6a4f347ea844d062a0c6405b80c7064d00ce000800f0eb61c0c3858a4300920a440b2830f24260c9c020902a805f1c343ad802f0a96493c2948058805f1c34381800f00921bdc0b8930303922354279804d005b14a427b400f805a013c08280fb02020d2c334865d0cea1bdc38180490522059400782fb018e0b04170832700020a2406f402d8e1a1c0c37b8085084e0b842764021800a0e0200cc65f0cd6082200acaf5160201345798afb06922bc2006c38903a22e1a004c0171539001600280010032230400a802f00420e240b7834f0e82001400680330132029c004874703d2144c45b88371632444c445827d167a2aa417f80f0801300644608015005e00841c4816f001a1b343a388bd0eda00b4004857f163100ee1a7837680330054017816f069e00cc04c803b0a26006201dc02f006600541a780991182003458c806d050100664608015005e00841c4816f069e1d043918099014e1d1c45e88bf0eda1dbc2b1856707620ecc29e822301e6211c460800d0076006458c403b9182008400a834f02de00bc3a084b900da01d447088df068201a2019c54b0009008602f80210009005600a81ff0009005600a88c1001a0064575402f802a2f4400688c1168600660048032802b0004002c8c1000a017c0148ac8800b51ec3ac800d0ab651ec01d8723002a021c0048019005e1d7458c8b4301ba22ec45e88370f7e00145868543087644ac11f816722a20c9a002c0150e46021c004800d28f61d7458c8625007601e400c9353064e094c3258005038900ee1de87590e46005404380090eba2bac178800d005e2d0c08380dc802b003401480150ab61d5c1de800d0052005401d855a802b00a439d801500521b5435b8343005e147402581c905ea027c83888fb053d012e0148015039200640de85290e66283a00ac0290d6e0d0c2a4800d01820594062851d06ee0054399953d00e6111c02540c58e7600a2060c0290d6e0d0c1b281c480f323040694075850236c200ccbd1118201d405d8be100322e0a03ac00d00ea2dec00488c1177d01d603d802f001a18fc90088bf0ede0ec419b80290d6e1d7400a855a805f003403c80c10ab61b8c01786b700c601d401a81ed06ed03061c182a7005201e4006807b005a002402f838715d501e603a8723051e00a4043807b0012017c1c78079168603e439891dc80eb254c00685290a1601d401481c90d6e0b94a7482610ab613cc36a82f504ca067a03ac72300ea017c0434075817e01ec03a873b00120e0c88595d501dd02fe03d807987160c9a031c447088a0bb202ac0c5160100362a0800d0e4606f40148086801b018c2a686250a9e110400683a90caa0302006c0630a8e15342a781c900121104006802f005240ac5a18aeb014e0ddc3bf82d2801b018c2a684410c4a192408c805f0a9e07240de873b0eba3974294837704fe09d412e81ed1d12))) (q (ReplayFast.packedGroup 6 0x4a9c87687bb0ede242c8fc9243076600fc9b6803102a2011c28c885310961f543d182d901d606649a6819a808f107420a872e80631c9c457876d008e159c07982d90fda20a425e841b08261cba002c03100b2143c00240598d7217740074005800e005401394430a3a011c0f886cd195614dc00240438dae029a00ac01500631b5c00f802a802b007c00a802b8042028a00ac007003e05041778c230086143c28e804718124894015855b02ce00c45fb84c10b321ffc00a40478c3a14cc13c4043803e1aec00785bd0bba0474393872f115e0f143dc84e709da14c429f812301722ab40e4802118121fac0c5866f08ae40c201fcc110a8e302a018c38f070e2fda013c027000e308c1c7803117d600fc0738bf2807f1acc1c780ff245606243ff811d0d8a0cf42fa80932b8a30741668641094e2f92018c0271846001c6089243116e1dac393811d0c76300cbc0804c800f001c0138b5e800f1d0405d8b5f00622d3c21d803f1692151c0218b5116b218fc32281f5047a14fc297974702ce1ffc003959d169603fc5ad40439692490445b876b14be01ea01fc031169e2d7c01f8b59248222dc3b587270c76047201fcb5f16a600c45a7803f16b603dc42a90f7169100fe32281f5047a2d7c5a986cd089617542fe81fd168e0e3488f82cd0b1d00c65af861d0f6622948768031007e2d4c36696b324822d1c2fe8b58807f18743d988ad106e00fc3658b5924aa1e345a883e50c7e518a01fcb490d661874246854716a100c65af861d0f66229487680a316b61b14b598b4701aa0162013c551003f007c076803f0eb600a200fc01f0392008401380030ea240ac1c5938d221614a44488326804f007c01081c900622244294938c803f007c01382f7073a15345f280bb0392302c03b9396804f007c01f8be501762fcc12b8169100e1efc2a691531815007e05d81c9074a005c5f980590821005e010910a802b278c08e4009814200241938017007e007c58086cd120e22dc889877b0045002601f801f09e20134013820b0492010c14c8afd002a1b4c004401f809a022c00f803f00ea1d6c57e80430a9a2bcc181805715e1010e03a820b04922bc414c830315e5007e2a884f10086022c0e4804d00f6005c19383910c8e00fc3ad82c913be01cc57886270452489403382890412153403092f1018e1d345798f93008e05c4065801e80e7005c193803f00ea0e4429980d080870c9c01f8551009a13c4045875b15fa144c03d803f002e031c2a68af3091e0a5c7b8886b26024e9c677401b8036010a034c64101c2233445286830e5100fe00d803f0087004c051403f802e154403d80130275009e02c80a300371b5c004c01701161d6c026801b00120c9c011836b11124964458803f00ea01a404285df01d2009c03986b9052900fe35980b48013022c00d804d0eb61b9400b85fd007e008c17886b3001200f40f0804300ca2ab4553808f04cd019688d88ad115622943a587f3228e0374ad2404380461acc54d8b0115f6187c31c86cb28a10026359801705e21ffc35a88ad11562294953874b0fe6451c004804311b62a6c57c8afb048206c434a81e7121617041314043802e0194556811d154e023c95a4009914a451c45587f3115a1d2c29980090086019609680d91675010e46d868b15f100fe2fe807500d2021403980e90045006e045875b003601a4011801300861774954801705e200fc1248299010100fe01f80168087022c00b801b0026008c3ad80690086014c2258327294e01ca029c64b05c609249b486df040652c2021c01b002e022c3ad80690026008c17886292326010cb56803f807e0c9a021c075002e01a41c4807b03921dd481582cd2e2e0ea200dc0130036022c3ad801700a619bc32b87090ce218a4026802300860c9c12493692d5a0a340e4919309ee054c36f4053803618a4045875b002e008c02183270c9601e2021c36b05e256b430b803f1675006e314825d01161d6c37280170af21ae401e85dd03c2008c00982f10d66006c2ce844b0bfa07f4193824506d65cf490495ad0b6e200c19b85eb0fc21fcc62982a305524a3418488c3059a33dc075804308d2053416e903713e6172c2e6832510f60ccc032401b8116004c01185dd255218a43ad801700a6192400d8079849203d4182936880371924011808b0eb6005c193836b2b5a16dc30e88b70036478ca218b0a8037006c587405380f22c040298081064e56b434b861d0a620ca4587408181ea20649b4405387060e14029407981ce0e0c1c98053864e03d49b4847701b5005e0268053002e1534577405395c2005c577808115d61b4402980790c8e02243ad8ae701da18a48fe8273244a03c2040cae1002e2bbc03c808115be0c0c06680a1116a155c03d408195c202540508513002e2bbc02986470c4e05ac9128ae704e616840404095802e1524577401780f2025457586c5002e2b84077859115bd005e04a8aeb00f2005c56f9351114a43b407c4017812a005c57540f9812a2bac362874324821904574832723f6028407c8017001903e604a8aeb00f21aac9a884671155025604a80fb15c1025603c80f915be187404a85330c7e1d0c45d88b7238a1dacb9f84bb078a4aa457340fb81f6151c05040fb81f6229487691c72482190457485fd064d03ee03c80f915be14cc95e86b30045) (q (ReplayFast.packedGroup 6 0xa9a005c5490052277c4f0802303f6269a001c0010a5a09b401085290b9e15342a48007036e000c01480572a4e0134262802c800f001c17a82850016000e00187510009002e35d80ab007e003a002c00b0001000e2a680010aa20014153802900060134010818728f20c1c0164007aec6056c000813d05e64884003400b80060122003c69f0d760dc40108003800e029c008839900520c9c003802303d60e0cbca80050006032c58e8b1900da2bcc71391048007000c0038029004607ac00883992f2a00140e480c900164f2418a803080170bdc12683710c520e641a7800b02ae0ad407280ad2da2009433f858d00b6156a005cf4304ba524479b8f5d021e0a0c13b8efd18f6002c18e87af02d9000e008835f001a000a008c029000e5e5400680d5064e4c8c14b80bf00a90036053800784da14b4020400180020724000800d000e004c0088005002a40ac17a81171f6e5e2ca3b4015800a13cc815810b02ae51dc7db4011802600440008007002a003429688d5023e025c1d4864b03da04d47c495f3018601fc03e862705be035c33d82c700510056006801309e600540038001022e05f4052801300c20abc81c40158002001c08b80130a5205f4052915d01065204030883909ee00540f98017002600040b98026802f006481c40158106005400e827b04761d4c15640158bfe0a2c4aa81f6800f004c0018007001a00040028015030e0bd406f902b1fc6064c0ab8f4a802b0054003800d0002001417a8977002e055c40e40178002001400382f512ee1d441d482bd057e135c053801f05e6011403e8331038202c4b1d4015800e0034000800501be00a40ab8977064208c2008c7510005003600485490035001e0e480018002152c004400580de0014ab780050eb6022a002c011017601440088007017a005c0158b8f0c2e00545c5851d001a22b443b86d716ea1acc35d80390462003c01985d5000a2ba48f2804707060b0c01a402b800e00545c5851d0dae016200bc007017a2e5a00ac00d114a43b400380390d9a5acc92080370bfa2ba2006c0110176001c39387cd171e510c0064007869e022c003838300720e24017854d070a005400b8005069e004c1088b60800f007c03d8011017614dc01c81c9002a005c002834f000e1d0403480a700262d848158053063e0502003c02b000e1534017c015170500ae01580390392005403d834f0022004c5c18b7920561874bc083a5114a0a945b0402b802201ec05d853703920d3c009853f2069007e36e8042802b007c01c8017000a02ec00a820b0055005601c801f002e0054002401f802200e41a78013000601ec01780bb14be22ac4528855228e54a45b4801f0ade1d6c5b9402f802201ec01792591162297c05d402f807254a4008834f0a9200d40738b72802b1b741d282e3002900ae31480110d6609240f681f9088a111c003802b176e18749728533115a22ac8e287f3228602a419c81e128a6026c5f0402b8712039a00bc017007200441c48351116e00ac9968323114900ae3418746802f005c01c801104ba0d3c0768b83014e01940f381e1007a2f6200bc0170056000a00fcb6116de43dc5b4401784ba00ea008c01f00d6019c04386c50e86013c03380870022023445f876f003e00e41c691048023004402f88b910aa019c043801f0732013c00b83110072232407a40178022005c02f401584920052008c01f0022013c03380870d8a01ac48e8038802b07b43259269053218a4188867b27961bc4031858d2da1004603a8007003e1c7c03380870d8a22e403980710b7a013c067811305e2059c45d8837116e01ac00a86e309e2030405b9225009602ec93e946301220f941dd959709a2017400885bf0b3e091c01781d503c2127203ac067010e22e403885bd009e1fcc00a937300ba16fc017849d03c2514c01c4073809e007c03885bd0ada0174382808d00ce5b840434071917221540338087003e013c392803880d7005400f86410c7e18e4046800723f6017200ac0151172215404f8067010e013c01c90f70175005600f8067010e1b1400a805f24821d0c02e8641013a023200ac01f00ce021c36280150e8d019e03580670bfa0172033c01f0dae050417d82f900ce0d3c009804f00d600e4074800500e207b2035c067011a007c103804e80cf02f402f40478dae07f42d1920f0b7a02ca019c2ef0d3e1f1cb2181b0804f00cc0138bfa80830e7417b80c4807f1c1c37d80b88063038c4ca401f803e01aa002c0050081007e037956f0c8e007c313922500de1b44057401f80f6007c015c75b00dd007e2a4809f009602ec00f803100ba00ac2a68006806300a435d85a8805712dc41a888b0b7a20dc43182c5010e1aec368800e803f143c069804b00be02ec2a68029000e022425b8039005e158430c885d054a47740464015871200e2003c00700de03fc00a4007802a00e4003956f177e02645dc802b0175001e0038bc2802b00e404c80bb003e2ee400a8bbf00572dec87b8217112a2ef43b592a521f22eaa00ac01517862e2404c802b16ce0e140448bbd0c2e56b45bd402b802a09a45e1401f802a15245e14015971202641c480e716f5001e3a0855a800b001c00a838f003e00c41d88005005500c60038015071e203c406876b21da4442002c6e5000e00541c78005023a1c9c45688a51162) (ReplayFast.packedGroup 1 0x3017a0002001c005014e1b7400180890d82152401481590011000e00080410002173c003852d04da0084001800b0436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39383 : (runProg 6 (evenMask 217) (s39383,get4 s39383 0) p39383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h90 h91 h96 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39383 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7410 u16 16) u64 64),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z4496,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,Z5129,Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z5966,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3801,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z4738 u78 78) u96 96),Z1118,Z1118⟩,⟨Z1970,Z5267,Z1970,Z1970⟩,⟨(R u120 Z2911 120),Z6350,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4048 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R (R Z4837 u78 78) u96 96),Z1302,Z1302⟩,⟨(R u111 Z2222 111),(R Z5510 u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3090,(R Z6754 u30 30),Z3090,Z3090⟩⟩,⟨⟨Z659,Z4250,Z659,Z659⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z4950 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2581,(R Z5642 u96 96),Z2581,Z2581⟩,⟨Z3373,(R Z7026 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7438 u16 16),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4546,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R Z5176 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),Z6034,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R Z7711 u64 64),(R u65 Z214 65)⟩,⟨Z1146,(R Z4759 u78 78),Z1146,Z1146⟩,⟨Z2007,(R (R Z5327 u90 90) u96 96),Z2007,Z2007⟩,⟨(R u121 Z2936 121),Z6426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4096 u112 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1379 91),(R Z4870 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),Z5533,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6842 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z734,(R Z4301 u90 90),Z734,Z734⟩,⟨Z1594,(R Z4985 u96 96),Z1594,Z1594⟩,⟨Z2634,Z5679,Z2634,Z2634⟩,⟨Z3420,(R Z7117 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R Z7456 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4664 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5203 u90 90),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2821 53),Z6142,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z277,Z3907,(R (R Z7753 u30 30) u64 64),Z277⟩,⟨Z1176,(R Z4781 u78 78),Z1176,Z1176⟩,⟨(R u120 Z2059 120),(R (R Z5351 u90 90) u96 96),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4134,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1413,(R Z4897 u78 78),Z1413,Z1413⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5576,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3211,(R Z6917 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u111 Z751 111),Z4398,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u65 Z1698 65),Z5010,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z5737 u112 112),Z2669,Z2669⟩,⟨Z3479,(R Z7198 u16 16),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R Z7502 u30 30),(R u4 Z154 4)⟩,⟨(R Z1097 u30 30),Z4702,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1944,(R (R Z5240 u96 96) u112 112),Z1944,Z1944⟩,⟨(R u120 Z2895 120),Z6262,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z330,(R Z4003 u78 78),(R Z7839 u64 64),Z330⟩,⟨Z1211,(R Z4815 u78 78),Z1211,Z1211⟩,⟨(R u106 Z2180 106),(R (R Z5383 u90 90) u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6626 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4190 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R Z4921 u90 90),Z1479,Z1479⟩,⟨(R (R Z2476 u16 16) u47 47),(R (R Z5601 u96 96) u112 112),(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨Z3317,(R Z6970 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z864,(R Z4446 u96 96),Z864,Z864⟩,⟨(R u106 Z1755 106),Z5055,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2706,(R Z5844 u112 112),Z2706,Z2706⟩,⟨Z3538,(R Z7296 u16 16),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R (R Z7422 u16 16) u64 64),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4510,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z5982,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3830,(R Z7647 u30 30),(R u68 Z174 68)⟩,⟨Z1122,(R (R Z4744 u78 78) u112 112),Z1122,Z1122⟩,⟨Z1974,Z5283,Z1974,Z1974⟩,⟨(R u57 Z2918 57),Z6366,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,Z4056,Z384,Z384⟩,⟨(R Z1313 u30 30),(R Z4843 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u111 Z2233 111),(R Z5516 u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3095,(R (R Z6783 u16 16) u30 30),Z3095,Z3095⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4262 u90 90) u96 96),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1557,Z4968,Z1557,Z1557⟩,⟨Z2599,(R Z5650 u96 96),Z2599,Z2599⟩,⟨Z3380,(R Z7043 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7443 u16 16) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z5181,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6054,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z228,Z3875,(R Z7733 u30 30),Z228⟩,⟨Z1155,(R Z4765 u78 78),Z1155,Z1155⟩,⟨(R u111 Z2012 111),(R (R Z5333 u90 90) u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2946,Z6450,Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),Z4102,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1387 91),(R Z4875 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5540,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6848,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u111 Z738 111),(R Z4306 u90 90),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R Z1603 u96 96),(R Z4990 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2647,(R Z5692 u112 112),Z2647,Z2647⟩,⟨Z3427,(R Z7151 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R Z7462 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4671 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5223,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6174 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z291,(R Z3978 u78 78),(R (R Z7762 u30 30) u64 64),Z291⟩,⟨Z1180,(R (R (R Z4786 u78 78) u90 90) u96 96),Z1180,Z1180⟩,⟨(R u120 Z2068 120),(R Z5357 u90 90),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3002 57),(R Z6542 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4154,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1429 91),(R Z4905 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5584,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6935 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4410,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1715,Z5026,Z1715,Z1715⟩,⟨Z2681,(R Z5797 u112 112),Z2681,Z2681⟩,⟨Z3491,(R Z7228 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R Z7522 u30 30),(R u4 Z158 4)⟩,⟨(R Z1102 u30 30),Z4722,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,(R Z5245 u96 96),Z1951,Z1951⟩,⟨(R u120 Z2899 120),(R Z6298 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4021 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1221 120),(R Z4821 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5389 u90 90),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3072,(R Z6650 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z602,Z4206,Z602,Z602⟩,⟨Z1490,Z4928,Z1490,Z1490⟩,⟨Z2507,(R Z5607 u96 96),Z2507,Z2507⟩,⟨Z3327,(R Z6991 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z885,(R Z4465 u96 96),Z885,Z885⟩,⟨Z1782,(R Z5076 u90 90),Z1782,Z1782⟩,⟨Z2716,(R Z5851 u112 112),Z2716,Z2716⟩,⟨Z3547,(R Z7302 u16 16),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7428 u16 16),(R u1 Z18 1)⟩,⟨Z966,(R Z4526 u112 112),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z5158 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z5998,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R Z7672 u64 64),(R u1 Z186 1)⟩,⟨Z1126,(R Z4749 u78 78),Z1126,Z1126⟩,⟨Z1984,(R Z5295 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2925 57),Z6382,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4072 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R Z4850 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2247,Z5521,Z2247,Z2247⟩,⟨Z3099,(R Z6789 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z717,(R Z4270 u90 90),Z717,Z717⟩,⟨Z1567,Z4974,Z1567,Z1567⟩,⟨Z2605,Z5660,Z2605,Z2605⟩,⟨Z3386,(R (R Z7072 u16 16) u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3679,(R (R Z7447 u16 16) u30 30),Z35⟩,⟨(R u68 Z1008 68),Z4614,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5192,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z6078,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z251,Z3879,(R Z7737 u30 30),Z251⟩,⟨Z1160,(R Z4770 u78 78),Z1160,Z1160⟩,⟨(R u111 Z2021 111),(R Z5339 u90 90),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2951 57),Z6470,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,Z4113,Z493,Z493⟩,⟨(R u91 Z1391 91),(R (R Z4887 u78 78) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z5556,Z2348,Z2348⟩,⟨Z3197,(R Z6873 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z742,(R Z4370 u96 96),Z742,Z742⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z4996,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2659,Z5706,Z2659,Z2659⟩,⟨Z3443,(R Z7189 u16 16),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z7470 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5229,Z1931,Z1931⟩,⟨(R u117 Z2845 117),(R Z6194 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,(R (R Z3986 u78 78) u90 90),(R Z7775 u64 64),Z304⟩,⟨Z1184,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1184,Z1184⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z5362 u90 90),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z3026 121),Z6570,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4170,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u30 30),Z4910,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R Z5589 u96 96),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨(R u111 Z3247 111),(R Z6940 u16 16),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z811,Z4418,Z811,Z811⟩,⟨(R Z1737 u42 42),(R Z5039 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 Z2693 120),Z5806,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3500,(R Z7250 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R Z7538 u64 64),(R u68 Z162 68)⟩,⟨Z1107,Z4727,Z1107,Z1107⟩,⟨Z1959,Z5255,Z1959,Z1959⟩,⟨(R u120 Z2903 120),(R Z6314 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z4826 u78 78) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z5401 u90 90) u112 112),Z2189,Z2189⟩,⟨(R Z3078 u64 64),Z6682,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),Z4220,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1498 u125 125),Z4935,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5622 u96 96),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,Z7004,Z3341,Z3341⟩⟩,⟨⟨Z903,Z4470,Z903,Z903⟩,⟨Z1792,(R Z5087 u90 90),Z1792,Z1792⟩,⟨(R u53 Z2725 53),Z5862,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3564,(R Z7342 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7433 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4534,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5164,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),Z6014,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨Z1134,(R Z4754 u78 78),Z1134,Z1134⟩,⟨(R Z2002 u47 47),Z5305,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2929 57),Z6402,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4080,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R Z4856 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2266 u42 42),Z5527,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3103,Z6814,Z3103,Z3103⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4288 u90 90) u112 112),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u91 Z1590 91),(R Z4979 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,Z5674,Z2610,Z2610⟩,⟨Z3413,(R Z7078 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4652 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5197 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6110 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z264,Z3883,(R Z7743 u30 30),Z264⟩,⟨Z1165,(R Z4775 u78 78),Z1165,Z1165⟩,⟨Z2035,(R (R (R Z5345 u90 90) u96 96) u112 112),Z2035,Z2035⟩,⟨(R u121 Z2974 121),(R Z6490 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4118,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1405,(R Z4892 u78 78),Z1405,Z1405⟩,⟨Z2368,(R Z5567 u112 112),Z2368,Z2368⟩,⟨(R Z3205 u125 125),(R Z6902 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u111 Z746 111),Z4380,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u1 Z1663 1),Z5003,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z5724,Z2663,Z2663⟩,⟨Z3456,(R Z7193 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3749,(R (R Z7482 u16 16) u64 64),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1938,Z5234,Z1938,Z1938⟩,⟨(R u120 Z2891 120),Z6218,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z315,(R (R Z3998 u78 78) u96 96),Z7798,Z315⟩,⟨(R Z1205 u56 56),(R (R Z4797 u78 78) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2176 106),(R Z5368 u90 90),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3036 121),Z6606,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4182,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,Z4916,Z1473,Z1473⟩,⟨(R u111 Z2447 111),(R Z5595 u96 96),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u120 Z3292 120),(R (R Z6945 u16 16) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4426 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),Z5046,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2699 120),Z5816,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3530,(R Z7255 u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R Z7588 u30 30),(R u68 Z166 68)⟩,⟨Z1114,(R Z4733 u78 78),Z1114,Z1114⟩,⟨Z1965,(R Z5261 u112 112),Z1965,Z1965⟩,⟨(R u120 Z2907 120),(R Z6330 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4040 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4832 u78 78) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u47 47),(R Z5411 u90 90),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3086,(R Z6710 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u109 Z644 109),Z4234,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z4940 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2560,(R (R Z5633 u96 96) u112 112),Z2560,Z2560⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R Z915 u90 90),(R Z4488 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1803,(R Z5118 u96 96),Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R Z5895 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3583,(R Z7400 u16 16),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7411 u16 16),(R u1 Z5 1)⟩,⟨Z940,Z4502,Z940,Z940⟩,⟨Z1815,(R Z5131 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z5970 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R Z7643 u30 30),(R u68 Z171 68)⟩,⟨Z1119,(R Z4739 u78 78),Z1119,Z1119⟩,⟨Z1971,(R Z5278 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z6354,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4050,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1309 u30 30),(R Z4838 u78 78),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2223,(R Z5512 u96 96),Z2223,Z2223⟩,⟨Z3091,(R Z6764 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z661,Z4252,Z661,Z661⟩,⟨Z1553,(R Z4951 u90 90),Z1553,Z1553⟩,⟨Z2582,(R Z5644 u96 96),Z2582,Z2582⟩,⟨Z3375,(R Z7030 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7439 u16 16),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4548,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z5177 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6038,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,Z7713,(R u65 Z218 65)⟩,⟨Z1151,(R (R Z4761 u78 78) u112 112),Z1151,Z1151⟩,⟨(R u111 Z2008 111),(R Z5328 u90 90),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2938 121),Z6430,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,Z4097,Z440,Z440⟩,⟨(R u91 Z1381 91),(R Z4871 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),(R Z5535 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3158,(R Z6843 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u111 Z735 111),(R Z4302 u90 90),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u91 Z1596 91),(R Z4986 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,(R Z5687 u112 112),Z2635,Z2635⟩,⟨Z3422,(R Z7128 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3694,(R Z7457 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4666 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1913 117),(R Z5205 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),Z6146,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3967,(R Z7754 u30 30),(R Z279 u78 78)⟩,⟨Z1177,(R Z4782 u78 78),Z1177,Z1177⟩,⟨Z2060,(R Z5352 u90 90),Z2060,Z2060⟩,⟨Z2999,(R Z6533 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z541,(R Z4138 u96 96),Z541,Z541⟩,⟨(R Z1415 u27 27),(R Z4902 u78 78),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u109 Z2382 109),Z5578,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6931 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z752,Z4400,Z752,Z752⟩,⟨(R Z1706 u105 105),Z5011,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2670,Z5742,Z2670,Z2670⟩,⟨Z3486,(R Z7200 u16 16),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,Z7503,(R u4 Z155 4)⟩,⟨(R Z1098 u30 30),Z4704,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,(R Z5241 u96 96),Z1945,Z1945⟩,⟨(R u120 Z2896 120),Z6270,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z332,(R Z4004 u78 78),Z332,Z332⟩,⟨(R u120 Z1212 120),(R Z4817 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2181 106),(R Z5384 u90 90),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6630,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4192 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z4923,Z1481,Z1481⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z5603 u96 96),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3319,(R Z6972 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z873,(R Z4450 u96 96),Z873,Z873⟩,⟨Z1761,Z5056,Z1761,Z1761⟩,⟨Z2707,(R Z5845 u112 112),Z2707,Z2707⟩,⟨Z3540,(R (R Z7297 u16 16) u30 30),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7423 u16 16),(R u1 Z14 1)⟩,⟨(R u91 Z954 91),Z4511,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1822 4),(R Z5141 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z5986,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z3833,(R (R Z7651 u30 30) u64 64),Z175⟩,⟨Z1123,(R Z4745 u78 78),Z1123,Z1123⟩,⟨Z1975,Z5284,Z1975,Z1975⟩,⟨(R u57 Z2920 57),Z6370,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4058 u90 90),Z387,Z387⟩,⟨(R Z1314 u30 30),(R Z4844 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2235,(R Z5518 u96 96),Z2235,Z2235⟩,⟨Z3096,(R Z6784 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4264 u90 90) u96 96),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1561,Z4970,Z1561,Z1561⟩,⟨Z2600,(R Z5651 u96 96),Z2600,Z2600⟩,⟨Z3382,Z7044,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R Z7444 u16 16) u30 30),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4598,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z5182,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6062 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z248,Z3876,(R Z7734 u30 30),Z248⟩,⟨Z1156,(R Z4766 u78 78),Z1156,Z1156⟩,⟨(R u111 Z2014 111),(R Z5335 u90 90),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2947 57),(R Z6454 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4104,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1388 91),(R (R Z4883 u78 78) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2330 109),Z5541,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6858,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z739,(R Z4308 u90 90),Z739,Z739⟩,⟨Z1611,Z4991,Z1611,Z1611⟩,⟨Z2648,Z5697,Z2648,Z2648⟩,⟨Z3428,(R Z7172 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R Z7464 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4672 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z5224,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6178,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z301,(R Z3980 u78 78),(R Z7764 u30 30),Z301⟩,⟨Z1181,(R (R Z4787 u78 78) u90 90),Z1181,Z1181⟩,⟨(R u120 Z2072 120),(R Z5358 u90 90),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3010 57),(R Z6546 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4162 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1430 91),Z4907,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z5585,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨(R Z3237 u47 47),(R (R Z6936 u16 16) u30 30),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4412,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1724,Z5027,Z1724,Z1724⟩,⟨(R Z2688 u56 56),(R Z5799 u112 112),(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3493,(R Z7237 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,(R Z7526 u30 30),(R u68 Z159 68)⟩,⟨Z1103,Z4724,Z1103,Z1103⟩,⟨Z1952,(R Z5246 u96 96),Z1952,Z1952⟩,⟨(R u120 Z2900 120),(R Z6302 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4023 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R Z4823 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 (R Z2185 u105 105) 106),(R (R Z5397 u90 90) u112 112),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3073 u64 64),Z6654,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4210,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1495 u125 125),(R Z4930 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5618 u96 96) u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R Z6992 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z887,(R Z4466 u96 96),Z887,Z887⟩,⟨Z1787,(R (R Z5081 u90 90) u112 112),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z5852 u112 112),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,(R Z7303 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7429 u16 16),(R u65 Z20 65)⟩,⟨Z970,(R Z4528 u112 112),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5159,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6002,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z193 1),Z3858,(R Z7677 u64 64),(R u1 Z193 1)⟩,⟨Z1127,(R Z4750 u78 78),Z1127,Z1127⟩,⟨(R Z1998 u47 47),(R Z5296 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2926 57),Z6386,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4074,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1372 91),(R (R Z4852 u78 78) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,Z5523,Z2248,Z2248⟩,⟨Z3100,(R (R Z6792 u16 16) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z719,(R Z4272 u90 90),Z719,Z719⟩,⟨Z1568,Z4976,Z1568,Z1568⟩,⟨Z2607,Z5661,Z2607,Z2607⟩,⟨Z3388,(R Z7073 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R (R Z7448 u16 16) u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4618,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5194 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z6082,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z253,Z3880,(R Z7739 u30 30),Z253⟩,⟨Z1161,(R (R Z4771 u78 78) u96 96),Z1161,Z1161⟩,⟨Z2026,(R (R Z5340 u90 90) u96 96),Z2026,Z2026⟩,⟨(R u57 Z2953 57),Z6474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4114,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1392 91),(R (R Z4888 u78 78) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2362,Z5557,Z2362,Z2362⟩,⟨Z3200,Z6879,Z3200,Z3200⟩⟩,⟨⟨Z743,(R Z4372 u96 96),Z743,Z743⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z4999,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2660,Z5707,Z2660,Z2660⟩,⟨Z3445,(R Z7190 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3730,(R (R Z7473 u16 16) u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4683,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1933,Z5230,Z1933,Z1933⟩,⟨(R u117 Z2847 117),Z6202,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z306,(R (R Z3988 u78 78) u90 90),Z7778,Z306⟩,⟨Z1187,(R (R Z4793 u78 78) u90 90),Z1187,Z1187⟩,⟨(R u106 Z2173 106),(R Z5364 u90 90),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3027 121),Z6578,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4178,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u30 30),Z4912,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2444 111),(R (R Z5591 u96 96) u112 112),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u111 Z3257 111),(R Z6941 u16 16),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u1 Z814 1),Z4420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),(R Z5040 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,Z5808,Z2694,Z2694⟩,⟨Z3501,(R Z7251 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R Z7568 u30 30),(R u68 Z163 68)⟩,⟨Z1108,Z4728,Z1108,Z1108⟩,⟨Z1961,Z5256,Z1961,Z1961⟩,⟨(R u120 Z2904 120),(R Z6318 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4030 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R Z4827 u78 78) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2193,(R (R Z5402 u90 90) u112 112),Z2193,Z2193⟩,⟨Z3083,(R Z6686 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z639,(R Z4228 u112 112),Z639,Z639⟩,⟨(R Z1499 u125 125),Z4936,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5623 u96 96),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩,⟨⟨(R Z911 u90 90),Z4472,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1793,(R Z5108 u112 112),Z1793,Z1793⟩,⟨(R u53 Z2726 53),Z5867,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3566,(R Z7357 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7434 u16 16) u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4536,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5172 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),Z6022,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R Z7688 u30 30),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z4755 u78 78) u96 96),Z1135,Z1135⟩,⟨(R Z2003 u47 47),Z5306,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2930 121),Z6406,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R Z4857 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2268 u42 42),Z5529,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3104,(R Z6828 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4290 u90 90),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u91 Z1591 91),(R Z4980 u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2611,Z5675,Z2611,Z2611⟩,⟨Z3415,(R (R Z7081 u16 16) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R Z7453 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4654 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5199 u90 90),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),Z6118,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z270,Z3884,(R Z7744 u30 30),Z270⟩,⟨Z1166,(R (R Z4777 u78 78) u112 112),Z1166,Z1166⟩,⟨Z2052,(R (R Z5346 u90 90) u96 96),Z2052,Z2052⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6494 u30 30),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4120,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1406,(R Z4893 u78 78),Z1406,Z1406⟩,⟨(R (R Z2369 u42 42) u45 45),(R Z5569 u112 112),(R (R Z2369 u42 42) u45 45),(R (R Z2369 u42 42) u45 45)⟩,⟨(R Z3206 u125 125),(R Z6907 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u111 Z747 111),Z4386,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u1 Z1674 1),(R Z5005 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,(R Z5733 u112 112),Z2665,Z2665⟩,⟨Z3460,(R Z7195 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3756,(R (R Z7485 u16 16) u64 64),(R u4 Z151 4)⟩,⟨Z1070,Z4691,Z1070,Z1070⟩,⟨Z1939,(R Z5235 u96 96),Z1939,Z1939⟩,⟨(R u120 Z2892 120),Z6226,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z327,(R (R Z3999 u78 78) u96 96),(R Z7802 u64 64),Z327⟩,⟨(R Z1207 u56 56),(R (R Z4798 u78 78) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u106 Z2177 106),(R Z5370 u90 90),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3037 121),Z6610,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4183,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1474,Z4918,Z1474,Z1474⟩,⟨(R (R u111 Z2452 111) u112 112),(R Z5596 u96 96),(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨(R u120 Z3295 120),Z6950,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4428 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5048,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,(R Z5838 u112 112),Z2700,Z2700⟩,⟨Z3531,(R (R Z7256 u30 30) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R Z7593 u30 30),(R u68 Z167 68)⟩,⟨Z1115,(R Z4734 u78 78),Z1115,Z1115⟩,⟨Z1966,Z5263,Z1966,Z1966⟩,⟨(R u120 Z2908 120),(R Z6334 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4042 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4833 u78 78) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2214 u47 47),(R Z5416 u90 90),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,(R Z6716 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u109 Z645 109),Z4242,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z4941 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2576,(R (R Z5635 u96 96) u112 112),Z2576,Z2576⟩,⟨Z3357,(R Z7015 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z916 u90 90),Z4490,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,(R (R Z5120 u96 96) u112 112),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z5954,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3585,(R (R Z7401 u16 16) u30 30),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7412 u16 16),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),Z4504,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1816,Z5132,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z5974,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3806,(R Z7645 u30 30),(R u68 Z172 68)⟩,⟨Z1120,(R Z4740 u78 78),Z1120,Z1120⟩,⟨Z1972,Z5280,Z1972,Z1972⟩,⟨(R u57 Z2916 57),Z6358,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4052,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1310 u30 30),(R Z4840 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2224,(R (R Z5514 u96 96) u112 112),Z2224,Z2224⟩,⟨Z3092,(R Z6781 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z670,(R Z4258 u90 90),Z670,Z670⟩,⟨Z1555,(R Z4966 u96 96),Z1555,Z1555⟩,⟨Z2585,(R Z5645 u96 96),Z2585,Z2585⟩,⟨Z3376,(R Z7036 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7440 u16 16),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4550,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z5178,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6042 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R Z7722 u64 64),(R u65 Z219 65)⟩,⟨Z1153,(R Z4762 u78 78),Z1153,Z1153⟩,⟨Z2009,(R Z5329 u90 90),Z2009,Z2009⟩,⟨(R u121 Z2943 121),Z6442,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4098,Z461,Z461⟩,⟨(R u91 Z1384 91),(R Z4873 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2293 u112 112),Z5537,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3179 u64 64),(R Z6844 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z736,(R Z4303 u90 90),Z736,Z736⟩,⟨(R u91 Z1597 91),(R Z4988 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z5690 u112 112),Z2639,Z2639⟩,⟨Z3424,(R Z7132 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R Z7459 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4668 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5207 u90 90),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6162,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3974 u78 78),(R (R Z7758 u30 30) u64 64),(R Z280 u78 78)⟩,⟨Z1178,(R Z4783 u78 78),Z1178,Z1178⟩,⟨(R u120 Z2062 120),(R Z5354 u90 90),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3000 57),(R Z6534 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨(R Z1418 u27 27),(R Z4903 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2391 106),Z5579,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3233 u64 64),(R Z6933 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4402,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,(R Z5022 u112 112),Z1712,Z1712⟩,⟨Z2674,Z5751,Z2674,Z2674⟩,⟨Z3488,(R (R Z7201 u16 16) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,(R Z7511 u64 64),(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),Z4706,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1947,(R Z5242 u96 96),Z1947,Z1947⟩,⟨(R u120 Z2897 120),(R Z6290 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z333,(R Z4008 u78 78),Z333,Z333⟩,⟨(R u120 Z1215 120),(R (R Z4819 u78 78) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2182 106),(R Z5387 u90 90),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,Z6634,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z592 68),Z4198,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R Z4924 u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z5605 u96 96),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨Z879,(R Z4462 u96 96),Z879,Z879⟩,⟨Z1765,(R Z5066 u112 112),Z1765,Z1765⟩,⟨(R u120 Z2709 120),(R Z5846 u112 112),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3545,(R Z7298 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z7424 u16 16) u30 30),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),Z4512,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z5990 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R Z7659 u64 64),(R u1 Z176 1)⟩,⟨Z1124,(R Z4746 u78 78),Z1124,Z1124⟩,⟨Z1976,(R Z5292 u112 112),Z1976,Z1976⟩,⟨(R u57 Z2921 57),Z6374,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4060 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),(R Z4846 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2239 u105 105),(R Z5519 u96 96),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3097,(R Z6786 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z705,(R Z4266 u90 90),Z705,Z705⟩,⟨Z1562,(R Z4972 u112 112),Z1562,Z1562⟩,⟨Z2601,(R Z5652 u96 96),Z2601,Z2601⟩,⟨Z3384,(R Z7053 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R (R Z7445 u16 16) u30 30),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5186,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z6070,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z249,Z3877,(R Z7735 u30 30),Z249⟩,⟨Z1157,(R Z4767 u78 78),Z1157,Z1157⟩,⟨(R u111 Z2018 111),(R Z5337 u90 90),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2948 57),Z6462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4110,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1389 91),(R (R Z4884 u78 78) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5552 u112 112),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3183 u30 30),(R Z6862 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4310 u90 90),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R Z1627 u16 16) u30 30),Z4993,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2649,Z5699,Z2649,Z2649⟩,⟨Z3430,(R Z7173 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R (R Z7467 u16 16) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4674,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z5226,Z1928,Z1928⟩,⟨(R u117 Z2843 117),Z6182,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,(R Z3982 u78 78),(R (R Z7765 u30 30) u64 64),Z302⟩,⟨Z1182,(R (R Z4788 u78 78) u90 90),Z1182,Z1182⟩,⟨(R Z2078 u112 112),(R Z5360 u90 90),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R Z6562 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4908 u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5586,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R u111 Z3243 111),(R Z6937 u16 16),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4414,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R Z5036 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2691 u56 56),(R Z5800 u112 112),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3495,(R Z7248 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R Z7527 u30 30),(R u68 Z160 68)⟩,⟨Z1104,Z4725,Z1104,Z1104⟩,⟨Z1954,Z5249,Z1954,Z1954⟩,⟨(R u120 Z2901 120),(R Z6306 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4024 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R Z4824 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5398 u90 90) u112 112),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3074 u64 64),Z6666,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z624 u45 45),Z4212,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R Z1496 u125 125),Z4932,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5619 u96 96),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R Z6996 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z888,(R Z4467 u96 96),Z888,Z888⟩,⟨Z1788,(R Z5082 u90 90),Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z5856,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3551,(R Z7305 u16 16),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7430 u16 16),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4530,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5160,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6006,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R Z7681 u64 64),(R u65 Z202 65)⟩,⟨Z1128,(R Z4751 u78 78),Z1128,Z1128⟩,⟨Z2000,(R Z5297 u112 112),Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z6394,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R Z4853 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2249,(R Z5525 u112 112),Z2249,Z2249⟩,⟨Z3101,(R Z6796 u30 30),Z3101,Z3101⟩⟩,⟨⟨Z722,(R Z4278 u90 90),Z722,Z722⟩,⟨Z1569,Z4977,Z1569,Z1569⟩,⟨Z2608,Z5662,Z2608,Z2608⟩,⟨Z3390,(R Z7075 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R (R Z7449 u16 16) u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4620,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R (R Z5195 u90 90) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z6094,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z254,Z3881,(R (R Z7740 u30 30) u64 64),Z254⟩,⟨Z1163,(R Z4772 u78 78),Z1163,Z1163⟩,⟨Z2030,(R (R Z5341 u90 90) u96 96),Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z6478,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,⟨(R u91 Z1393 91),(R Z4889 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2363,Z5558,Z2363,Z2363⟩,⟨Z3203,(R Z6880 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u111 Z744 111),Z4374,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5000,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2661,Z5722,Z2661,Z2661⟩,⟨Z3446,(R Z7191 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R Z7475 u16 16),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z5232,Z1935,Z1935⟩,⟨(R u117 Z2848 117),Z6206,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z307,(R Z3994 u78 78),Z7783,Z307⟩,⟨Z1190,(R (R Z4794 u78 78) u90 90),Z1190,Z1190⟩,⟨(R u106 Z2174 106),(R (R Z5366 u90 90) u112 112),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3028 121),(R Z6598 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4180,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1471 u30 30),(R Z4914 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2445 111),(R Z5592 u96 96),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R Z3259 u125 125),(R Z6942 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z833,(R Z4422 u96 96),Z833,Z833⟩,⟨(R u106 Z1743 106),(R Z5041 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2697 120),Z5809,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3505,(R Z7252 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R Z7577 u64 64),(R u68 Z164 68)⟩,⟨Z1110,Z4730,Z1110,Z1110⟩,⟨Z1962,Z5257,Z1962,Z1962⟩,⟨(R u120 Z2905 120),(R Z6322 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R (R Z4829 u78 78) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z5407 u90 90),Z2198,Z2198⟩,⟨Z3084,Z6694,Z3084,Z3084⟩⟩,⟨⟨(R u109 Z640 109),Z4230,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1535,(R Z4938 u90 90),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5624 u96 96),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,Z7007,Z3352,Z3352⟩⟩,⟨⟨Z913,Z4478,Z913,Z913⟩,⟨Z1796,Z5109,Z1796,Z1796⟩,⟨(R u53 Z2728 53),Z5868,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3568,(R (R Z7361 u30 30) u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7435 u16 16),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4542,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5173 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z6026 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3863,(R Z7695 u30 30),(R u65 Z212 65)⟩,⟨Z1137,(R Z4756 u78 78),Z1137,Z1137⟩,⟨Z2004,Z5311,Z2004,Z2004⟩,⟨(R u121 Z2932 121),Z6418,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4094 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),(R Z4858 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2271 106),Z5530,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z732,(R Z4291 u90 90),Z732,Z732⟩,⟨(R u91 Z1592 91),(R Z4982 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,Z5677,Z2613,Z2613⟩,⟨Z3417,(R Z7085 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R Z7454 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z4656 u112 112),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R (R Z5201 u90 90) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6130 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R (R Z7747 u30 30) u64 64),(R Z275 u78 78)⟩,⟨Z1169,(R Z4778 u78 78),Z1169,Z1169⟩,⟨(R Z2053 u56 56),(R (R Z5349 u90 90) u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2977 121),Z6502,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4122,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1407,(R Z4895 u78 78),Z1407,Z1407⟩,⟨(R (R Z2373 u42 42) u45 45),(R Z5570 u112 112),(R (R Z2373 u42 42) u45 45),(R (R Z2373 u42 42) u45 45)⟩,⟨(R Z3207 u125 125),Z6910,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u111 Z749 111),Z4388,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u1 Z1677 1),Z5006,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2666,(R Z5735 u112 112),Z2666,Z2666⟩,⟨Z3462,(R Z7196 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R (R Z7488 u16 16) u64 64),(R u4 Z152 4)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨Z1940,(R Z5236 u96 96),Z1940,Z1940⟩,⟨(R u120 Z2893 120),(R Z6230 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z328,(R (R Z4000 u78 78) u96 96),(R Z7807 u64 64),Z328⟩,⟨(R Z1208 u56 56),(R (R Z4813 u78 78) u96 96),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u106 Z2178 106),(R Z5371 u90 90),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6614,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4186,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,Z4919,Z1475,Z1475⟩,⟨Z2465,(R Z5597 u96 96),Z2465,Z2465⟩,⟨(R u120 Z3301 120),(R Z6958 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4442 u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5049,Z1750,Z1750⟩,⟨(R u120 Z2703 120),(R Z5840 u112 112),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3534,(R Z7294 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R (R Z7596 u30 30) u64 64),(R u68 Z168 68)⟩,⟨Z1116,(R (R Z4735 u78 78) u90 90),Z1116,Z1116⟩,⟨Z1968,Z5265,Z1968,Z1968⟩,⟨(R u120 Z2909 120),(R Z6342 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4044 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z4835 u78 78) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2220 111),(R Z5417 u90 90),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3088,(R Z6730 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z646 u78 78),Z4246,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4945 u90 90) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2579,(R (R Z5636 u96 96) u112 112),Z2579,Z2579⟩,⟨Z3359,(R Z7021 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z917,Z4492,Z917,Z917⟩,⟨Z1808,(R Z5121 u96 96),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z5958,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3586,(R Z7402 u16 16),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7414 u16 16),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),Z4506,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z5978,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3823,(R Z7646 u30 30),(R u68 Z173 68)⟩,⟨Z1121,(R Z4742 u78 78),Z1121,Z1121⟩,⟨Z1973,Z5282,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z6362 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4054,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u30 30),(R (R Z4842 u78 78) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 Z2232 111),(R Z5515 u96 96),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3093,(R Z6782 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4260 u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1556,Z4967,Z1556,Z1556⟩,⟨Z2598,(R Z5646 u96 96),Z2598,Z2598⟩,⟨Z3378,(R Z7038 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7442 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4551,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z5180,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6050,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z225,Z3874,Z7725,Z225⟩,⟨Z1154,(R Z4763 u78 78),Z1154,Z1154⟩,⟨Z2010,(R Z5331 u90 90),Z2010,Z2010⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6446 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z462 u42 42),Z4100,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1386 91),(R Z4874 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5539,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6847 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z737,(R Z4304 u90 90),Z737,Z737⟩,⟨(R u91 Z1598 91),(R Z4989 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,(R Z5691 u112 112),Z2645,Z2645⟩,⟨Z3425,(R (R Z7136 u30 30) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3706,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4670 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5222 u96 96),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6166 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z281,(R Z3976 u78 78),(R Z7759 u30 30),Z281⟩,⟨Z1179,(R (R Z4785 u78 78) u90 90),Z1179,Z1179⟩,⟨(R u120 Z2066 120),(R (R Z5356 u90 90) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3001 57),(R Z6538 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4146,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u27 27),Z4904,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5580,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6934 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4404,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1713,Z5024,Z1713,Z1713⟩,⟨Z2675,Z5752,Z2675,Z2675⟩,⟨Z3489,(R Z7205 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R Z7512 u30 30),(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),Z4708,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1948,(R Z5244 u96 96),Z1948,Z1948⟩,⟨(R u120 Z2898 120),(R Z6294 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),Z334,Z334⟩,⟨(R u120 Z1218 120),(R Z4820 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5388 u90 90),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3061,Z6646,Z3061,Z3061⟩⟩,⟨⟨Z599,(R Z4202 u96 96),Z599,Z599⟩,⟨Z1487,Z4926,Z1487,Z1487⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z5606 u96 96),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3323,(R Z6981 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z882,(R Z4464 u96 96),Z882,Z882⟩,⟨Z1773,Z5067,Z1773,Z1773⟩,⟨(R u120 Z2710 120),(R Z5850 u112 112),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3546,(R Z7300 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R Z7425 u16 16),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),Z4520,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z5147,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z5994,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R Z7666 u64 64),(R u1 Z180 1)⟩,⟨Z1125,(R Z4748 u78 78),Z1125,Z1125⟩,⟨Z1977,(R Z5293 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2922 57),Z6378,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4070 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),(R Z4848 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2242,(R Z5520 u96 96),Z2242,Z2242⟩,⟨Z3098,(R Z6787 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z716,(R Z4268 u90 90),Z716,Z716⟩,⟨Z1563,Z4973,Z1563,Z1563⟩,⟨Z2602,Z5654,Z2602,Z2602⟩,⟨Z3385,(R Z7071 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7446 u16 16) u30 30),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4610,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5191,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z6074,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z250,Z3878,(R Z7736 u30 30),Z250⟩,⟨Z1158,(R (R Z4768 u78 78) u90 90),Z1158,Z1158⟩,⟨(R u111 Z2020 111),(R Z5338 u90 90),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2950 57),Z6466,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4112,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1390 91),(R (R Z4886 u78 78) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5554,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3196,Z6865,Z3196,Z3196⟩⟩,⟨⟨(R u111 Z741 111),(R Z4312 u90 90),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z4995 u112 112),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2658,Z5701,Z2658,Z2658⟩,⟨Z3441,(R Z7178 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R Z7469 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4676,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1929,(R Z5228 u112 112),Z1929,Z1929⟩,⟨(R u117 Z2844 117),Z6186,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z303,(R Z3984 u78 78),(R (R Z7768 u30 30) u64 64),Z303⟩,⟨Z1183,(R (R Z4790 u78 78) u90 90),Z1183,Z1183⟩,⟨(R u57 Z2099 57),(R Z5361 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3013 57),(R (R Z6566 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4168,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z4909,Z1447,Z1447⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z5587 u96 96),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨(R u111 Z3245 111),(R Z6939 u16 16),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4416,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1736 u42 42),(R Z5037 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2692 u56 56),(R Z5801 u112 112),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3498,(R Z7249 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R (R Z7530 u30 30) u64 64),(R u68 Z161 68)⟩,⟨Z1105,Z4726,Z1105,Z1105⟩,⟨Z1957,(R Z5251 u112 112),Z1957,Z1957⟩,⟨(R u120 Z2902 120),(R (R Z6310 u16 16) u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z4825 u78 78),Z1235,Z1235⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z5400 u90 90) u112 112),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3075 u64 64),Z6674,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z637,Z4218,Z637,Z637⟩,⟨(R Z1497 u125 125),Z4934,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5620 u96 96),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3339,(R (R Z7000 u30 30) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z897,(R Z4468 u96 96),Z897,Z897⟩,⟨Z1789,(R Z5086 u90 90),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z5861,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R (R Z7306 u16 16) u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7432 u16 16),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4532,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5163,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z6010,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R Z7684 u64 64),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z4752 u78 78) u90 90),Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z5302,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6398 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4078,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R Z4854 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2264 u42 42),Z5526,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3102,Z6801,Z3102,Z3102⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4286 u90 90) u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1573,Z4978,Z1573,Z1573⟩,⟨Z2609,(R Z5673 u112 112),Z2609,Z2609⟩,⟨Z3412,(R Z7077 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R (R Z7451 u16 16) u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4650 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5196 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R Z6098 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z257,Z3882,(R Z7742 u30 30),Z257⟩,⟨Z1164,(R Z4773 u78 78),Z1164,Z1164⟩,⟨Z2032,(R (R Z5343 u90 90) u96 96),Z2032,Z2032⟩,⟨(R u121 Z2973 121),Z6486,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4116,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1394,(R Z4891 u78 78),Z1394,Z1394⟩,⟨Z2364,(R Z5566 u112 112),Z2364,Z2364⟩,⟨Z3204,(R Z6900 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z745,Z4376,Z745,Z745⟩,⟨Z1659,Z5001,Z1659,Z1659⟩,⟨Z2662,Z5723,Z2662,Z2662⟩,⟨Z3452,(R (R Z7192 u16 16) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3746,(R (R Z7478 u16 16) u64 64),(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),Z4689,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5233,Z1937,Z1937⟩,⟨(R u120 Z2890 120),Z6210,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z310,(R Z3996 u78 78),(R Z7796 u64 64),Z310⟩,⟨Z1196,(R (R Z4796 u78 78) u90 90),Z1196,Z1196⟩,⟨(R u106 Z2175 106),(R Z5367 u90 90),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6602,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4181,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1472 u30 30),Z4915,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2446 111),(R Z5593 u96 96),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3291,(R Z6944 u16 16),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z840 65),(R Z4424 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5045,Z1744,Z1744⟩,⟨(R u120 Z2698 120),Z5815,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3527,(R Z7253 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,Z7583,(R u68 Z165 68)⟩,⟨Z1113,Z4732,Z1113,Z1113⟩,⟨Z1963,Z5259,Z1963,Z1963⟩,⟨(R u120 Z2906 120),(R Z6326 u16 16),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4038 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2199,(R Z5409 u90 90),Z2199,Z2199⟩,⟨Z3085,(R Z6698 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u109 Z641 109),Z4232,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z4939 u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5632 u96 96) u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,(R Z7008 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z914 u90 90),Z4480,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1799,Z5114,Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z5872,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3570,(R Z7398 u16 16),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7436 u16 16),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4544,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5175 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z6030,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3864,(R (R Z7696 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1143,(R Z4757 u78 78),Z1143,Z1143⟩,⟨(R u111 Z2005 111),Z5312,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2934 121),Z6422,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4095 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R (R Z4869 u78 78) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2272 106),Z5531,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6839 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z733,(R Z4294 u90 90),Z733,Z733⟩,⟨Z1593,(R (R Z4984 u96 96) u112 112),Z1593,Z1593⟩,⟨Z2623,Z5678,Z2623,Z2623⟩,⟨Z3418,Z7087,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R Z7455 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4662 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R Z5202 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z6138,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3886,(R Z7750 u30 30),(R Z276 u78 78)⟩,⟨Z1172,(R Z4779 u78 78),Z1172,Z1172⟩,⟨(R Z2056 u56 56),(R (R Z5350 u90 90) u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6510,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4126 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1410,(R Z4896 u78 78),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5571 u112 112),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R Z3209 u125 125),(R Z6916 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4396 u112 112),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1689 65),Z5009,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z5736 u112 112),Z2668,Z2668⟩,⟨Z3465,(R Z7197 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,Z7501,(R u4 Z153 4)⟩,⟨Z1088,Z4698,Z1088,Z1088⟩,⟨Z1942,(R Z5238 u96 96),Z1942,Z1942⟩,⟨(R u120 Z2894 120),(R Z6234 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z329,(R Z4001 u78 78),(R Z7814 u64 64),Z329⟩,⟨Z1209,(R Z4814 u78 78),Z1209,Z1209⟩,⟨(R u106 Z2179 106),(R Z5372 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3039 121),Z6622,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4188,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,Z4920,Z1476,Z1476⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5599 u96 96),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6961 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4444 u96 96) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),Z5054,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2704 120),(R Z5842 u112 112),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3536,(R Z7295 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7611 u64 64),(R u68 Z169 68)⟩,⟨Z1117,(R Z4737 u78 78),Z1117,Z1117⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨(R u120 Z2910 120),(R (R Z6346 u16 16) u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4046 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z4836 u78 78) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2221 111),(R Z5509 u96 96),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3089,(R Z6733 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z657,Z4248,Z657,Z657⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z4949 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2580,(R (R Z5637 u96 96) u112 112),Z2580,Z2580⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨Z1813,(R Z5126 u96 96),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z5962,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3589,(R Z7409 u16 16),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39383 ok39383)
