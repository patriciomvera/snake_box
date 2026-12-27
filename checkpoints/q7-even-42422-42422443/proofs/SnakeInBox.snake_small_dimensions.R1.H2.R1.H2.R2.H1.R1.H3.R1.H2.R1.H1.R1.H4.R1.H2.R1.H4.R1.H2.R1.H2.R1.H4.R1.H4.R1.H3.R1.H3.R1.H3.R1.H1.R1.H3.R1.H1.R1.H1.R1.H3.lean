import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29405 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 102266124582956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 6789122472035066576908) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980484301) (lf 6789194542823244169252) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 1080959577006932014) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 9372080995515052818484) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756131000460) (lf 720654011073822734) (lf 129756131000460) (lf 129756131000460)) (node (lf 1892535) (lf 127556100358206) (lf 1892535) (lf 1892535))) (node (node (lf 29139004497941) (lf 117653515780124) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 116561923440716) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622493337) (lf 96766955749396) (lf 123709622493337) (lf 123709622493337)) (lf 3227925)) (node (node (lf 33537319477269) (lf 1080958476085461022) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466155389082) (lf 9371972922318135263308) (lf 104466155389082) (lf 104466155389082)) (node (lf 13208364209366475784230) (lf 7010483408616565243930) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3195205))) (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 9150620983040286703660) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 8560081960708442816524) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175194319) (lf 7010591501604692099110) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 13690830855) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 131953610063926) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 792711605111881742) (lf 62128917192783) (lf 62128917192783)) (lf 1007707)) (node (node (lf 84023517438318590189256710) (lf 1116992771199516700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 139651802185806) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 6936669408524805292054) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321)) (node (node (lf 34636696870927) (lf 1080966172666970142) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 9298239996915272777818) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835916005) (lf 101165404979226) (lf 136904835916005) (lf 136904835916005)) (lf 3490127))) (node (node (node (lf 1220741) (lf 1105948) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 126455514972206) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 5903624714399380570126) (lf 15638012101) (lf 15638012101)) (node (lf 132507057856689) (lf 11811815472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113811198713999) (lf 15435874309) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 9372080996614564446262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14497259668) (lf 108861181181966) (lf 14497259668) (lf 14497259668)) (lf 8523849841)) (node (node (lf 5973155865) (lf 17046683676) (lf 5973155865) (lf 5973155865)) (node (lf 12819292327) (lf 139652339056726) (lf 12819292327) (lf 12819292327)) (node (lf 139653010866382) (lf 90170020102166) (lf 139653010866382) (lf 139653010866382)) (lf 3522863)) (node (node (lf 123156108083344) (lf 1117004865827602462) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672815) (lf 5460875833932270125068) (lf 69823216672815) (lf 69823216672815)) (node (lf 892971) (lf 118757591285786) (lf 892971) (lf 892971)) (lf 3211609))) (node (node (node (lf 1187975) (lf 119855827861534) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 123157382692916) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 8559964868217642598414) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121131093) (lf 127555697705016) (lf 8121131093) (lf 8121131093))) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 9150503897146556252218) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761431) (lf 84672327663636) (lf 1761431) (lf 1761431)) (lf 3547567)) (node (node (lf 50031738724379) (lf 1135026961187029020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424628641944) (lf 136354743648356) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 107598678076773038304280644) (lf 855766397941694486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)) (node (node (lf 125905692565667) (lf 1117012562409111582) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 7969660049559096819724) (lf 13356277955) (lf 13356277955)) (node (lf 8389533805) (lf 7010609512704666730528) (lf 8389533805) (lf 8389533805)) (lf 3424613)))) (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7969714092754625363980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 918833288956182580) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 8043618185729653817398) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551566) (lf 6936714440123032567822) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121032793) (lf 13288210502) (lf 8121032793) (lf 8121032793))) (node (node (lf 83418980840616371656237060) (lf 136347495153692) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337380) (lf 125358016593996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 7969840197942238478356) (lf 136904298930329) (lf 136904298930329)) (lf 3227927)) (node (node (lf 10478020867438799962132) (lf 837769590141796382) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860085) (lf 9150566958536455831630) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257831) (lf 87971265249306) (lf 15638257831) (lf 15638257831)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 7600878309163263246382) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 103363488743436) (lf 5973286983) (lf 5973286983)) (node (lf 17114718415) (lf 8560118003799113007142) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 14227767301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155307) (lf 7896134305132256542774) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 101164599672846) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389500989)) (node (node (lf 963870386017198214) (lf 1144016568389681180) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638307680295) (lf 125358553464916) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101288655) (lf 84672461881366) (lf 15101288655) (lf 15101288655)) (lf 3162407)) (node (node (lf 10551816850933027094542) (lf 14227767326) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 138551150198964) (lf 9298276031209849946212) (lf 138551150198964) (lf 138551150198964)) (node (lf 132506789388489) (lf 7969840201240773361690) (lf 132506789388489) (lf 132506789388489)) (lf 3375445))) (node (node (node (lf 188423) (lf 136348368306204) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 139649654702126) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 7010429358823966933006) (lf 5167996995) (lf 5167996995)) (node (lf 132507124990128) (lf 7969840217733447778360) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 927837190414786694) (lf 16107217008) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 5682272796012252938260) (lf 1761367) (lf 1761367)) (lf 8523751521)) (node (node (lf 14563877015) (lf 1144026463994478620) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 131956025983066) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 91269531746326) (lf 53332287299617) (lf 53332287299617)) (lf 3260721)) (node (node (lf 2885984291) (lf 1117005965339246622) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 6493893502061884063756) (lf 140200551866551) (lf 140200551866551)) (node (lf 811051) (lf 6789149504627947126816) (lf 811051) (lf 811051)) (lf 3342681))) (node (node (node (lf 1187973) (lf 783720902088310828) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 136351522422836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386436) (lf 6789095451536813932558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389566517) (lf 108864268189756) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715085) (lf 1117004866700378188) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 9150512904345811009594) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882133) (lf 6789122476433113088020) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 102264984453258) (lf 1080989262411497500) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 136354877866086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307766132933) (lf 107762206408726) (lf 130307766132933) (lf 130307766132933)) (lf 3359035)) (node (node (lf 125906229502117) (lf 1035953265466703902) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 6493929530858903093260) (lf 1613893) (lf 1613893)) (node (lf 7315693645) (lf 8560136014899087638560) (lf 7315693645) (lf 7315693645)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 126455380754476) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 7231862344203410636812) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 104464611000356) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 1116991672560844852) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 112162400469046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 90169483231246) (lf 16040714439) (lf 16040714439)) (node (lf 13872496542763149099064) (lf 127557845188696) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 954846693886673028) (lf 1144008871808172060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 139651667968076) (lf 103916265447589) (lf 103916265447589)) (node (lf 9150562459341049888920) (lf 107762072190996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3375389)) (node (node (lf 18144022454295) (lf 981884780365135902) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 9298276019115222040654) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243941) (lf 91269800181786) (lf 62129454243941) (lf 62129454243941)) (lf 3440973))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 8486322024702932336686) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 108861046964236) (lf 7047028805) (lf 7047028805)) (node (lf 62129856913489) (lf 7969849215037097885734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401540) (lf 14362386518) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403519221927) (lf 9371873831031705026614) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586627) (lf 103363622961166) (lf 6107586627) (lf 6107586627)) (lf 2072764)) (node (node (lf 2214797335) (lf 14362001436) (lf 2214797335) (lf 2214797335)) (node (lf 11437233557518980268054) (lf 139652204838996) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 17114603727) (lf 6936696430122569564182) (lf 17114603727) (lf 17114603727)) (lf 3309867)) (node (node (lf 18144022470673) (lf 15301640222) (lf 18144022470673) (lf 18144022470673)) (node (lf 1564735) (lf 972862188551864346) (lf 1564735) (lf 1564735)) (node (lf 9150666052579048063144) (lf 104463939911706) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490133))) (node (node (node (lf 1237127) (lf 100064618266654) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 7822239241346715402292) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 5903633721598635327502) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 7969849224932702535736) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 16643981319) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1540278906820018198) (lf 7010438369321756573716) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8121098337)) (node (node (lf 12416458905) (lf 1144027563506122780) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 125359358771296) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272225) (lf 6936804516513626652694) (lf 15101272225) (lf 15101272225)) (lf 3473717)) (node (node (lf 93469629776035) (lf 981901273039798302) (lf 93469629776035) (lf 93469629776035)) (node (lf 1144019321196298414) (lf 78074720927756) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1941707) (lf 6936768493214165762080) (lf 1941707) (lf 1941707)) (lf 3473755))) (node (node (node (lf 1253521) (lf 918828890909671468) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 9371873829932193398836) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 693632413309550606) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2089209) (lf 8560262131081817030716) (lf 2089209) (lf 2089209))) (node (node (lf 1204243) (lf 1026943869269082208) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8265123232001670463546) (lf 3691421747) (lf 3691421747)) (node (lf 103972048106303450790821912) (lf 87970862596116) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 1117019159478976540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 138554572243056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 129757943210148) (lf 1044917583902015510) (lf 129757943210148) (lf 129757943210148)) (lf 3506491)) (node (node (lf 8412526040113556504708) (lf 1135043453861691422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 6125012663782550487052) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 107762877497376) (lf 7315497005) (lf 7315497005)) (lf 3506535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 139649520484396) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 91268860657676) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 6789194543922755797030) (lf 8523735087) (lf 8523735087))) (node (node (lf 42333143932939) (lf 12482723845) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 6789194530728616263694) (lf 44535523156041) (lf 44535523156041)) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 1144013269854748700) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366442524836) (lf 126457662455886) (lf 103366442524836) (lf 103366442524836)) (node (lf 1558312547387064394) (lf 127553281785876) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3408159)) (node (node (lf 34636831121431) (lf 927843783054671902) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658617006051033448476) (lf 9298194958719975735382) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 62129454227529) (lf 96767358402586) (lf 62129454227529) (lf 62129454227529)) (lf 3359055))) (node (node (node (lf 172037) (lf 95666571690012) (lf 172037) (lf 172037)) (node (lf 3020251171) (lf 116559910174766) (lf 3020251171) (lf 3020251171)) (node (lf 13490512069) (lf 118756651761676) (lf 13490512069) (lf 13490512069)) (node (lf 7584161841) (lf 8560118009296671146032) (lf 7584161841) (lf 7584161841))) (node (node (lf 81604190059559036492267526) (lf 15033475168) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 9298140897932261146678) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623764) (lf 104463134605326) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089199)) (node (node (lf 3825410069) (lf 15435874332) (lf 3825410069) (lf 3825410069)) (node (lf 12819308727) (lf 126458199326806) (lf 12819308727) (lf 12819308727)) (node (lf 17114521807) (lf 87970996813846) (lf 17114521807) (lf 17114521807)) (lf 3522861)) (node (node (lf 10805772432) (lf 16912449566) (lf 10805772432) (lf 10805772432)) (node (lf 34638576082975) (lf 12348842040) (lf 34638576082975) (lf 34638576082975)) (node (lf 9150666052578913616040) (lf 8560181047596826542106) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473751))) (node (node (node (lf 598021) (lf 245767) (lf 598021) (lf 598021)) (node (lf 1417261) (lf 113261777895476) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 7010438366023221690382) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 108863999754296) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 16912539772) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 139650460008506) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384967) (lf 6493947549655459119124) (lf 14564384967) (lf 14564384967)) (lf 3326211)) (node (node (lf 32437673631771) (lf 1144030862041055260) (lf 32437673631771) (lf 32437673631771)) (node (lf 136901614280857) (lf 138553498501216) (lf 136901614280857) (lf 136901614280857)) (node (lf 811043) (lf 7010609507207108591638) (lf 811043) (lf 811043)) (lf 3424567)) (node (node (lf 55528894308389) (lf 1117010363385823262) (lf 55528894308389) (lf 55528894308389)) (node (lf 1144019321196298414) (lf 6789068428839538032652) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1663147) (lf 6936804522011184791584) (lf 1663147) (lf 1663147)) (lf 3490145))) (node (node (node (lf 1646745) (lf 1116987274514333740) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 9150566944242804670516) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756131049668) (lf 6789122473134578204686) (lf 129756131049668) (lf 129756131049668)) (node (lf 2089191) (lf 12751339582) (lf 2089191) (lf 2089191))) (node (node (lf 10403094675) (lf 100059182252060) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 9298167921729048674362) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043093) (lf 7010510426915794632724) (lf 136903762043093) (lf 136903762043093)) (lf 3326221)) (node (node (lf 15944730714125) (lf 1135043453861691420) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 6125039693076896153626) (lf 1892455) (lf 1892455)) (lf 3277117)) (node (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289283) (lf 7969687071156861091852) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 127554087092256) (lf 16175177901) (lf 16175177901)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 9371783753541599313964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 6936696424625011425292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980484269) (lf 7231916400593078714404) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885787659) (lf 1116988374025961518) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 102266795671606) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 87970459942926) (lf 1695823) (lf 1695823)) (node (lf 1761463) (lf 108864805060676) (lf 1761463) (lf 1761463))) (node (node (lf 46732801187861) (lf 119852807471132) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 117661435084876) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762026697) (lf 6936804515414115024916) (lf 136903762026697) (lf 136903762026697)) (lf 3277077)) (node (node (lf 33537319477261) (lf 11677319198) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 8486466157483194499150) (lf 1548349) (lf 1548349)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095)) (lf 3227973))) (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 7010591487311040937996) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 7231952430489609371686) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 13825064965) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 136351656640566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 96766553096206) (lf 62128917192781) (lf 62128917192781)) (lf 1007675)) (node (node (lf 84023517546404981246148614) (lf 1144014369366392860) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 117661971955796) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698504347) (lf 7010456384819777716246) (lf 14698504347) (lf 14698504347)) (lf 3277089)) (node (node (lf 34636696838159) (lf 1144016568389681182) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100905971885) (lf 9372026973210245202010) (lf 139100905971885) (lf 139100905971885)) (node (lf 136905372803303) (lf 7010609509406131847194) (lf 136905372803303) (lf 136905372803303)) (lf 3211601))) (node (node (node (lf 1351813) (lf 112159112134684) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 131953073193006) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 6124985643284297842702) (lf 15638143177) (lf 15638143177)) (node (lf 132507124990184) (lf 118759067680816) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783705509597364358) (lf 15436128358) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 112162668904506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118761551593620) (lf 9530114062) (lf 118761551593620) (lf 118761551593620)) (lf 8523849825)) (node (node (lf 10268893333) (lf 981896874993221660) (lf 10268893333) (lf 10268893333)) (node (lf 12819292311) (lf 123159932829786) (lf 12819292311) (lf 12819292311)) (node (lf 139652608213198) (lf 7010510428015306260502) (lf 139652608213198) (lf 139652608213198)) (lf 3178801)) (node (node (lf 123156108083344) (lf 1144026463994478622) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672799) (lf 5682236762817187397644) (lf 69823216672799) (lf 69823216672799)) (node (lf 909387) (lf 127553684439066) (lf 909387) (lf 909387)) (lf 3227993))) (node (node (node (lf 1253511) (lf 126452897726494) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 125356405981236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 5903651735997144842254) (lf 1679437) (lf 1679437)) (node (lf 8121131061) (lf 104466221613116) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731956877) (lf 954875280114745420) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 9371864826031473524794) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430036119) (lf 8559982885914686996500) (lf 14430036119) (lf 14430036119)) (lf 3383707)) (node (node (lf 50031738740763) (lf 1144034160575987740) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116994424494424216) (lf 138553766936676) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076773038304280612) (lf 7969849206241004863510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227961)) (node (node (lf 125906229436579) (lf 1144034160575987742) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 81373255860236) (lf 13624713411) (lf 13624713411)) (node (lf 7584194637) (lf 846764696245076000) (lf 7584194637) (lf 7584194637)) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 119858310889516) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167501956) (lf 87970325725196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523751535) (lf 101166076067876) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 954862085975212084) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 9150422830154240180278) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920480632667160590) (lf 7010501416418004992014) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121032761) (lf 118760544075846) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283283) (lf 138546786844700) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 131955086458956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843240136) (lf 103364025614356) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3277079)) (node (node (lf 10478020867438799962124) (lf 12214255646) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 9298194954321929224270) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608413863) (lf 8560009910810986151962) (lf 128108608413863) (lf 128108608413863)) (lf 3260743))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 7822239238048180518958) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 104463000387596) (lf 7047028807) (lf 7047028807)) (node (lf 17114718383) (lf 7010609516003201613862) (lf 17114718383) (lf 17114718383))) (node (node (lf 918813498284261508) (lf 14228168788) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 8043708257722201391158) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 7010609502809062080526) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 13690830876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 131955623329876) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114603739) (lf 8559982887014198624278) (lf 17114603739) (lf 17114603739)) (lf 3227943)) (node (node (lf 10551816850382935736334) (lf 14362001438) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138551150198956) (lf 9298276032309361573990) (lf 138551150198956) (lf 138551150198956)) (node (lf 136905372803273) (lf 103364428267546) (lf 136905372803273) (lf 136905372803273)) (lf 3391829))) (node (node (node (lf 319495) (lf 139646432673799) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 9372026949020989390894) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 666610815545278478) (lf 6107537483) (lf 6107537483)) (node (lf 132507124957360) (lf 103366441533496) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 927837190347636870) (lf 16107233392) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695688749) (lf 119859250413626) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 8389599345)) (node (node (lf 10805780629) (lf 954876376337989660) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136281) (lf 136354072559706) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288929) (lf 6936768487716607623190) (lf 6510288929) (lf 6510288929)) (lf 3309873)) (node (node (lf 11208532131) (lf 1135020364117164062) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 7010402336126691033100) (lf 140200551866543) (lf 140200551866543)) (node (lf 614443) (lf 7010510433512864399392) (lf 614443) (lf 614443)) (lf 3359067))) (node (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 138550545711156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12248998395249496195084) (lf 6936669404126758780942) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7852564565) (lf 972880879511273532) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456909) (lf 1026937272199315540) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 9298086856935755857978) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 7010483405318030360596) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 119857170497674) (lf 1117018059967332380) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178124558541550665754) (lf 138553901154406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307766132901) (lf 108861718052886) (lf 130307766132901) (lf 130307766132901)) (lf 3391803)) (node (node (lf 6641602578041397330052) (lf 1117018059967332382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128323) (lf 7010438364923710062604) (lf 46734412128323) (lf 46734412128323)) (node (lf 7315693613) (lf 855771895499833376) (lf 7315693613) (lf 7315693613)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 131952938975276) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 90169349013516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 107763145932836) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 1144013269854748677) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 113261912113206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893165199) (lf 6936723447322287325198) (lf 13893165199) (lf 13893165199)) (lf 16712016089)) (node (node (lf 954862087049461892) (lf 11677319196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 117661569302606) (lf 103916265447573) (lf 103916265447573)) (node (lf 9150593986187843141784) (lf 108861583835156) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3490077)) (node (node (lf 18144022454287) (lf 1035927976698888222) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 8855446078252865290324) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500755045) (lf 6936768489915630878746) (lf 66527500755045) (lf 66527500755045)) (lf 3457357))) (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 9150404811357684154414) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 972854491232206860) (lf 5973352521) (lf 5973352521)) (node (lf 7584210993) (lf 104464745218086) (lf 7584210993) (lf 7584210993))) (node (node (lf 1171471) (lf 14362402902) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 8412679167994082541622) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 7305766415188206534670) (lf 1744981) (lf 1744981)) (lf 16980476092)) (node (node (lf 3825410071) (lf 14630469660) (lf 3825410071) (lf 3825410071)) (node (lf 11437260579116744491030) (lf 119861129461846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698602703) (lf 7010483406417541988374) (lf 14698602703) (lf 14698602703)) (lf 3375405)) (node (node (lf 53328528793629) (lf 15435874334) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576148527) (lf 972865487086747680) (lf 34638576148527) (lf 34638576148527)) (node (lf 8855486620552901755048) (lf 8560145018799807512602) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539285))) (node (node (node (lf 1368199) (lf 102263641554974) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 6493929531958414721038) (lf 14698520779) (lf 14698520779)) (node (lf 958515) (lf 104465953177656) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 16644104312) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384967) (lf 82473304375316) (lf 14564384967) (lf 14564384967)) (lf 3162371)) (node (node (lf 14563942553) (lf 963886874261880860) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 126458870415456) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101264032) (lf 7010591492808599076886) (lf 15101264032) (lf 15101264032)) (lf 3522869)) (node (node (lf 1351717) (lf 1035944469373550622) (lf 1351717) (lf 1351717)) (node (lf 139650796044470) (lf 6051198665889813790732) (lf 139650796044470) (lf 139650796044470)) (node (lf 1941675) (lf 7010555469509138186272) (lf 1941675) (lf 1941675)) (lf 3490139))) (node (node (node (lf 1384593) (lf 954857687928700972) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 84671925010446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2040039) (lf 127555966140476) (lf 2040039) (lf 2040039))) (node (node (lf 1543675923) (lf 1080987064797626464) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9150566947541339553850) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 8560009907512451268628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244301)) (node (node (lf 18143888236565) (lf 1135033558256893980) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 139654083887216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1062977070777794724) (lf 118757322850326) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3522875)) (node (node (lf 8412526040113757855876) (lf 1144050653250650142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 6493947545257412608012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177957) (lf 108862389141536) (lf 16175177957) (lf 16175177957)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 9150512896649229615148) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 7231916387398939181068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 7231916401692590342182) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 12483338298) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994343) (lf 123157516910646) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 6936768483318561112078) (lf 53331750412365) (lf 53331750412365)) (lf 136904768684216)) (node (node (lf 47830836371475) (lf 12214255644) (lf 47830836371475) (lf 47830836371475)) (node (lf 103366442524820) (lf 131955220676686) (lf 103366442524820) (lf 103366442524820)) (node (lf 1558312547387064346) (lf 5903651740395191353366) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3490079)) (node (node (lf 34636831121423) (lf 963872580610506782) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900734477227950124) (lf 9372026971011221946454) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 62129454227497) (lf 8560081968405024210970) (lf 62129454227497) (lf 62129454227497)) (lf 3408207))) (node (node (node (lf 303109) (lf 98964972404764) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 127552744914956) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 103365904662576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370651179753903570950) (lf 15033491552) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 9298167919530025418806) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308434414017740820) (lf 8560145012202737745934) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089151)) (node (node (lf 5972893717) (lf 16107044892) (lf 5972893717) (lf 5972893717)) (node (lf 12416639143) (lf 131955757547606) (lf 12416639143) (lf 12416639143)) (node (lf 123159933796558) (lf 8560009908611962896406) (lf 123159933796558) (lf 123159933796558)) (lf 3359023)) (node (node (lf 123156108083344) (lf 17046683678) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705583) (lf 12349038648) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 972862187813601306) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 598033) (lf 1105950) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 7305586271203111387150) (lf 13893197963) (lf 13893197963)) (node (lf 13651140117477859147826) (lf 12348686392) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 5435957261) (lf 17046683653) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 7600977394952135344186) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 6789095454835348815892) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 50029859676187) (lf 1080981565829988380) (lf 50029859676187) (lf 50029859676187)) (node (lf 833265998702641304) (lf 139653010145376) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 846759198686937110) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 55528894341157) (lf 1144031961552699422) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 6936642381429482881036) (lf 4765294659) (lf 4765294659)) (node (lf 130857723052202) (lf 7010591498306157215776) (lf 130857723052202) (lf 130857723052202)) (lf 3514795))) (node (node (node (lf 1646761) (lf 11678031918) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 9371954894725486215220) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713499443340) (lf 6936696425724523053070) (lf 112713499443340) (lf 112713499443340)) (node (lf 2089175) (lf 1044939574134571070) (lf 2089175) (lf 2089175))) (node (node (lf 10403111059) (lf 245788) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9372026955618059157562) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 91269397528596) (lf 136904298930391) (lf 136904298930391)) (lf 3162383)) (node (node (lf 33537051025429) (lf 1144050653250650140) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466222637226) (lf 8412643151291691417676) (lf 104466222637226) (lf 104466222637226)) (node (lf 57731273252903) (lf 6493974574551758274586) (lf 57731273252903) (lf 57731273252903)) (lf 3309885)) (node (node (lf 88859811084653856798556166) (lf 9371756731943835041836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 84671790792716) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484325) (lf 6789149506826970382372) (lf 16980484325) (lf 16980484325)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 7010483400919983849484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 792723699739787300) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 12080021509) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 7600896327959819272246) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 8560009904213916385294) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144050660230742198) (lf 13153992772) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 83417800140907063963435012) (lf 123151745007644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 119860458373196) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762026649) (lf 7010591491709087449108) (lf 136903762026649) (lf 136903762026649)) (lf 3162391)) (node (node (lf 33537050976269) (lf 12080021534) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 9298122896727891165262) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407277777063) (lf 720660608143589402) (lf 131407277777063) (lf 131407277777063)) (lf 3293509))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 7969822179145682452492) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 828753596270444582) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 13825515598) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 138550679928886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 6936804512115580141582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072701)) (node (node (lf 819738705199775878) (lf 12482723868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638441930775) (lf 119860995244116) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698496154) (lf 7305604289999667413014) (lf 14698496154) (lf 14698496154)) (lf 3195173)) (node (node (lf 10551816850933027127318) (lf 13690830878) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916332548268) (lf 8486529217773582450784) (lf 103916332548268) (lf 103916332548268)) (node (lf 132506789404841) (lf 7305757414586021543962) (lf 132506789404841) (lf 132506789404841)) (lf 3244369))) (node (node (node (lf 1613957) (lf 116557158711324) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 136351119769646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 6493920524759159963662) (lf 1663051) (lf 1663051)) (node (lf 1085498367919587504) (lf 127555160834096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 15436144742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715618958) (lf 113262180548666) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295793812) (lf 118756785979406) (lf 14295793812) (lf 14295793812)) (lf 8523817073)) (node (node (lf 10805780631) (lf 1080976068271767580) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552431766) (lf 125358956118106) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 1335331) (lf 954876376337989662) (lf 1335331) (lf 1335331)) (node (lf 69823216607263) (lf 5903597691702104670220) (lf 69823216607263) (lf 69823216607263)) (node (lf 909355) (lf 6936714450018637217824) (lf 909355) (lf 909355)) (lf 3277145))) (node (node (node (lf 1384583) (lf 136348502523934) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 126455917625396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 6125012664882062114830) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566565) (lf 8560145037491505184828) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 1008918475643289676) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 8265069188806141919290) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 6125039689778361270292) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 120409073868947) (lf 1135030259721961500) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (node (lf 107598382910851810972958756) (lf 104463671476246) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277113)) (node (node (lf 99517413531813) (lf 1080987063388209182) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 5682272791614206427148) (lf 13624729795) (lf 13624729795)) (node (lf 7584194605) (lf 7969840204539308245024) (lf 7584194605) (lf 7584194605)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 123156845821996) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 6493992581253686394892) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 8560118002699601379364) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 1008905281503756340) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 9297996782744185028662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 7305649321597894688782) (lf 13893198023) (lf 13893198023)) (node (lf 8120901689) (lf 14496235600) (lf 8120901689) (lf 8120901689))) (node (node (lf 117110136316053) (lf 139646432690204) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 136353133035596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265118743802991411352) (lf 8560136008302017871892) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3293463)) (node (node (lf 10478020865789331144716) (lf 927841584031383582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 9371981930616901648462) (lf 68723570860077) (lf 68723570860077)) (node (lf 1071984270166769830) (lf 90170288537626) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3342663))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 7896026214343152943150) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 107761535320076) (lf 5436416069) (lf 5436416069)) (node (lf 16040714415) (lf 103365233573926) (lf 16040714415) (lf 16040714415))) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 9150512902146787754038) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 7305757407988951777294) (lf 6107603027) (lf 6107603027)) (lf 2072812)) (node (node (lf 1253401) (lf 13825064988) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255887) (lf 6493974572352735019030) (lf 15101255887) (lf 15101255887)) (lf 3260711)) (node (node (lf 1318945) (lf 14630469662) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 9530269710) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136905372803241) (lf 8560136011600552755226) (lf 136905372803241) (lf 136905372803241)) (lf 3424597))) (node (node (node (lf 581639) (lf 94567060045854) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 9298276001523035996206) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 81373390077966) (lf 6107553867) (lf 6107553867)) (node (lf 132506990739632) (lf 8560136028093227171896) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 123157785346106) (lf 62125695672337) (lf 62125695672337)) (node (lf 1540279456911474758) (lf 6493929535256949604372) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 8389599329)) (node (node (lf 12416393365) (lf 1035941170838618140) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 138553095848026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510223393) (lf 7010555464011580047382) (lf 6510223393) (lf 6510223393)) (lf 3375413)) (node (node (lf 11476967587) (lf 1144027563506122782) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833775) (lf 7305550241306580729868) (lf 140200551833775) (lf 140200551833775)) (node (lf 109412288176133264657432618) (lf 747685504442744864) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835))) (node (node (node (lf 1384581) (lf 11543085061) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 139650057355316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 7010456380421731205134) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852564533) (lf 12617121852) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 1144030862041055239) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 9371873833230728282170) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 720657309608706068) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 119859250946194) (lf 1144039658134208540) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124558541550600218) (lf 139653412798566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128108474179749) (lf 8560181045397803286550) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 8412490009117514285188) (lf 1117019159478976542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150531) (lf 675616915288408076) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389501005) (lf 104464342564896) (lf 8389501005) (lf 8389501005)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 136350985551916) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 7010510422517748121612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 108862657576996) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 1144013269854748679) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714383) (lf 7010510423617259749390) (lf 16040714383) (lf 16040714383)) (lf 16712016057)) (node (node (lf 954862087250813060) (lf 12080021532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 119860592590926) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187708924056) (lf 9932767252) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3522845)) (node (node (lf 34636831121435) (lf 1116992771199516702) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 9150611997831264501844) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 7010555466210603302938) (lf 66528037642343) (lf 66528037642343)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 94566925828124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 102266258800686) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9395896332) (lf 7047094345) (lf 7047094345)) (node (lf 62129856716849) (lf 7969822198936891752496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 25840603750411) (lf 14630469637) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458762415) (lf 9298122883533751631926) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 855761999895183374) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 5972893719) (lf 15033171996) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091751) (lf 123159664394326) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114554583) (lf 7305631311597431685142) (lf 17114554583) (lf 17114554583)) (lf 3440941)) (node (node (lf 10625756950164884619280) (lf 16107044894) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576148511) (lf 972878681226281016) (lf 34638576148511) (lf 34638576148511)) (node (lf 9150634525732254580904) (lf 107762474844186) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408215))) (node (node (node (lf 1630343) (lf 245765) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 9371783757939645825076) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 6789077437138304417806) (lf 13758980235) (lf 13758980235)) (node (lf 811091) (lf 8560145035292481929272) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 16912449541) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777879) (lf 5903651739295679725588) (lf 1777879) (lf 1777879)) (lf 3195139)) (node (node (lf 14564139161) (lf 1035944469373550620) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297269) (lf 131956428636256) (lf 136901614297269) (lf 136901614297269)) (node (lf 827491) (lf 828744800177422358) (lf 827491) (lf 827491)) (lf 3359031)) (node (node (lf 55528357404707) (lf 1144030862041055262) (lf 55528357404707) (lf 55528357404707)) (node (lf 139650796044462) (lf 6124985642184786214924) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958091) (lf 792721500716531744) (lf 1958091) (lf 1958091)) (lf 3539291))) (node (node (node (lf 1646737) (lf 1008900883457245228) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 9150539922645040398388) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 8559982882616152113166) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040023) (lf 107764890763326) (lf 2040023) (lf 2040023))) (node (node (lf 1812127763) (lf 1117018060839911524) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 9371927876426256826426) (lf 3557187603) (lf 3557187603)) (node (lf 103972048137830297449857048) (lf 6493992585651732906004) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260685)) (node (node (lf 18143888236557) (lf 1117024657037197340) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (node (lf 127558718357668) (lf 8560262110191096102934) (lf 127558718357668) (lf 127558718357668)) (lf 3195197)) (node (node (lf 1368103) (lf 1144052852273938462) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 6789095450437302304780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980517101) (lf 10738073632) (lf 16980517101) (lf 16980517101)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 9371873825534146887724) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 792710505600253964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 96768163708966) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 13690830853) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 125356540198966) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 7010555459613533536270) (lf 62127843434573) (lf 62127843434573)) (lf 1024123)) (node (node (lf 47832447049751) (lf 927841584031383580) (lf 47832447049751) (lf 47832447049751)) (node (lf 101167217803412) (lf 136353267253326) (lf 101167217803412) (lf 101167217803412)) (node (lf 1558312547386998810) (lf 6493947550754970746902) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522847)) (node (node (lf 17044242358287) (lf 981886979388424222) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 9150621008329054142554) (lf 103916399665325) (lf 103916399665325)) (node (lf 108807751488355205487591464) (lf 6936804518712649908250) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440975))) (node (node (node (lf 565253) (lf 229381) (lf 565253) (lf 565253)) (node (lf 3020251147) (lf 123156980039726) (lf 3020251147) (lf 3020251147)) (node (lf 15638012103) (lf 5534689832924518449166) (lf 15638012103) (lf 15638012103)) (node (lf 7583965233) (lf 104465416306736) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723245044522893318) (lf 15301640197) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7010555477762724118670) (lf 9298276005921082507318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 882783597659455502) (lf 119311307415701) (lf 119311307415701)) (lf 17114718399)) (node (node (lf 3825475609) (lf 16643981340) (lf 3825475609) (lf 3825475609)) (node (lf 12416639127) (lf 136353804124246) (lf 12416639127) (lf 12416639127)) (node (lf 139653010899158) (lf 6125057705276382412822) (lf 139653010899158) (lf 139653010899158)) (lf 3408175)) (node (node (lf 15033704600) (lf 927853678659469342) (lf 15033704600) (lf 15033704600)) (node (lf 69823216705567) (lf 972881979761164350) (lf 69823216705567) (lf 69823216705567)) (node (lf 893027) (lf 10335420442) (lf 893027) (lf 893027)) (lf 3539287))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996574) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 117659824472116) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 675618014800035854) (lf 14698504387) (lf 14698504387)) (node (lf 8389599349) (lf 1044936275599687736) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288604689) (lf 17046741118) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 8265060181606887161914) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761479) (lf 7010456383720266088468) (lf 1761479) (lf 1761479)) (lf 3449251)) (node (node (lf 50029725442067) (lf 1008926169741606940) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116994424628740264) (lf 126459138850916) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 59930430971941) (lf 103364159832086) (lf 59930430971941) (lf 59930430971941)) (lf 3522871)) (node (node (lf 88253503491431971867082756) (lf 1008926169741606942) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 7010429357724455305228) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 828750297735561248) (lf 1941613) (lf 1941613)) (lf 3375461))) (node (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 9150611980239078457396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 7010483402019495477262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089143) (lf 118760007204926) (lf 2089143) (lf 2089143))) (node (node (lf 1220629) (lf 112155286552604) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9372080998813587701818) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622493385) (lf 6936768486617095995412) (lf 123709622493385) (lf 123709622493385)) (lf 3244303)) (node (node (lf 33537051025421) (lf 1144052852273938460) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222637210) (lf 9150512914241415659596) (lf 104466222637210) (lf 104466222637210)) (node (lf 13208364209916567371846) (lf 6789122479731647971354) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3350935)) (node (node (lf 100617059360931) (lf 100067101294636) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747322053) (lf 6125039685380314759180) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 7010510435711887654948) (lf 15906676941) (lf 15906676941)) (lf 3539307))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 8486322024707362447494) (lf 116559775957036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8412670170696942895236) (lf 720652911562194956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007367613317292) (lf 96768029491236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403029131) (lf 12080685108) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 7896044233139708969014) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 6493992582353198022670) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 126450682544156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 101165002326036) (lf 136904298930377) (lf 136904298930377)) (lf 3211543)) (node (node (lf 10477894764999764770828) (lf 1144013269854748702) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33539064504349) (lf 8486484171881704013902) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257863) (lf 7969714100451206758426) (lf 15638257863) (lf 15638257863)) (lf 3342661))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 100067235512366) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 101164465455116) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 101166210285606) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 13825531982) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 139650191573046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298454544) (lf 7010591488410552565774) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8389566525)) (node (node (lf 963853893275631750) (lf 1008908577555300380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101288663) (lf 693636811356061718) (lf 15101288663) (lf 15101288663)) (lf 3227941)) (node (node (lf 10551816850933027127310) (lf 13825064990) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1135011022429913260) (lf 9298194966416557129828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136905372803301) (lf 846761397710192666) (lf 136905372803301) (lf 136905372803301)) (lf 3342673))) (node (node (node (lf 122887) (lf 125353251864604) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 6789068429939049660430) (lf 5302231115) (lf 5302231115)) (node (lf 1085498367919587504) (lf 7010609525898806263864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842263877932630150) (lf 16107044869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 116560715481146) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118761551593620) (lf 127552879132686) (lf 118761551593620) (lf 118761551593620)) (lf 8523817057)) (node (node (lf 12416393367) (lf 1135019264605519900) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (node (lf 6510288977) (lf 747680006884605974) (lf 6510288977) (lf 6510288977)) (lf 3244337)) (node (node (lf 2617548835) (lf 1080977167783411742) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 6124958620587021942796) (lf 105015911309487) (lf 105015911309487)) (node (lf 811083) (lf 90170691190816) (lf 811083) (lf 811083)) (lf 3293529))) (node (node (node (lf 1646727) (lf 138547525812254) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 131953475846196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 6493947546356924235790) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566549) (lf 107764756545596) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456911) (lf 1026932874152804428) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328744) (lf 8855364999165921312826) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332287348821) (lf 6493974571253223391252) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 120409073868939) (lf 1035953265466703900) (lf 120409073868939) (lf 120409073868939)) (node (lf 32439015923739) (lf 131956831289446) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076771388835266596) (lf 8560145016600784257046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881)) (node (node (lf 125905692598437) (lf 1135030259721961502) (lf 125905692598437) (lf 125905692598437)) (node (lf 111063963566275) (lf 5903633720499123699724) (lf 111063963566275) (lf 111063963566275)) (node (lf 8389501029) (lf 103364830920736) (lf 8389501029) (lf 8389501029)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 125355869110316) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 6936714439023520940044) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584210991) (lf 103365099356196) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 1026919680013271092) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9371783759039157452854) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197967) (lf 738668409583337486) (lf 13893197967) (lf 13893197967)) (node (lf 66527500640313) (lf 15570108496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 11543085084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 138552156323916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9150593986187843240088) (lf 104463537258516) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3326231)) (node (node (lf 10478020867438799912972) (lf 963870381587218462) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 9372026966613175435342) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 7010510430214329516058) (lf 1908841) (lf 1908841)) (lf 3375437))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 8043600166933097791534) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 891789697402585100) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 855775194034716710) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 14362001413) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 9298086854736732602422) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 846754800640425998) (lf 6107619411) (lf 6107619411)) (lf 16980476092)) (node (node (lf 1677910037) (lf 14227767324) (lf 1677910037) (lf 1677910037)) (node (lf 11437260579666835947558) (lf 138552693194836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 17114603735) (lf 6789122477532624715798) (lf 17114603735) (lf 17114603735)) (lf 3309863)) (node (node (lf 18144022470681) (lf 15033171998) (lf 18144022470681) (lf 18144022470681)) (node (lf 138551150149804) (lf 972859989528608790) (lf 138551150149804) (lf 138551150149804)) (node (lf 9150666052579048063176) (lf 855768596964950042) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473749))) (node (node (node (lf 1171591) (lf 95666571690014) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 100067638165556) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 5682272792713718054926) (lf 13893214411) (lf 13893214411)) (node (lf 958563) (lf 855785089639366712) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 16644087928) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 125356808634426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540279456911474710) (lf 6789077440436839301140) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 8389533793)) (node (node (lf 14563877013) (lf 1080977167783411740) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 139652607492186) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585320401054597152) (lf 96767089967126) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424565)) (node (node (lf 11476983971) (lf 963886874261880862) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 639588118269378572) (lf 105015844192430) (lf 105015844192430)) (node (lf 1958125) (lf 91270202834976) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 1646725) (lf 11543814188) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 9371864822732938641460) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 7305604285601620901902) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852433461) (lf 118759872987196) (lf 7852433461) (lf 7852433461))) (node (node (lf 792721505079378060) (lf 1117012563281772634) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1080961228892078224) (lf 9298122885732774887482) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103971162662587912732344344) (lf 7969714097152671875092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326217)) (node (node (lf 119859250946186) (lf 1080990361923141660) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178115550791936065562) (lf 136355548954736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 129757943210180) (lf 10066984982) (lf 129757943210180) (lf 129757943210180)) (lf 3473723)) (node (node (lf 8412526037914533249156) (lf 1144046255204073502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 82472767504396) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389500973) (lf 8560145022098342395936) (lf 8389500973) (lf 8389500973)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 138550008840236) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 7231871351402665394188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735119) (lf 127554355527716) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 12214902838) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 91268994875406) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16711884985)) (node (node (lf 1237015) (lf 1026919677798285340) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 123159127523406) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 118757188632596) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 18144022421519) (lf 12482723870) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 9298140915524447191126) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642341) (lf 792718202181648410) (lf 66528037642341) (lf 66528037642341)) (lf 3539277))) (node (node (node (lf 106501) (lf 95666437472284) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1044912086343876620) (lf 7047159881) (lf 7047159881)) (node (lf 7584161873) (lf 101166881374256) (lf 7584161873) (lf 7584161873))) (node (node (lf 43433863667727) (lf 14630821978) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 9150566945342316298294) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623812) (lf 7969849201842958352398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1720444884832075838)) (node (node (lf 2214797333) (lf 15301640220) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114554575) (lf 720658409120333846) (lf 17114554575) (lf 17114554575)) (lf 3457325)) (node (node (lf 10625756950164750401552) (lf 16643981342) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 972878682836893752) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150666052579047833768) (lf 108861986488346) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424599))) (node (node (node (lf 204805) (lf 1089566) (lf 204805) (lf 204805)) (node (lf 12550758539) (lf 112162266251316) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 6936651389728249266190) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 107764488110136) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 16912523388) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384919) (lf 6125012668180596998164) (lf 14564384919) (lf 14564384919)) (lf 3227907)) (node (node (lf 1269787) (lf 1080980466318344220) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (node (lf 843875) (lf 101165136543766) (lf 843875) (lf 843875)) (lf 3408183)) (node (node (lf 55528357437477) (lf 981902372551442462) (lf 55528357437477) (lf 55528357437477)) (node (lf 139650796011694) (lf 6493920523659648335884) (lf 139650796011694) (lf 139650796011694)) (node (lf 1958059) (lf 96767761055776) (lf 1958059) (lf 1958059)) (lf 3318163))) (node (node (node (lf 1384601) (lf 1026915281966759980) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 6493974567954688507918) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039991) (lf 108864402407486) (lf 2039991) (lf 2039991))) (node (node (lf 10134659219) (lf 1144050653720461432) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8855446063959214129210) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 6936714443421567451156) (lf 123709622509781) (lf 123709622509781)) (lf 3293453)) (node (node (lf 33537319477275) (lf 1144046255204073500) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 139654620758136) (lf 103916399583387) (lf 103916399583387)) (node (lf 129757741613220) (lf 127553416003606) (lf 129757741613220) (lf 129757741613220)) (lf 3244349)) (node (node (lf 56628540203047) (lf 95669054717996) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 7010456379322219577356) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177933) (lf 118757993938976) (lf 16175177933) (lf 16175177933)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 9150566939844758159404) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 96766418878476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114734831) (lf 8560081975002093977638) (lf 17114734831) (lf 17114734831))) (node (node (lf 42334217805837) (lf 13691297868) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 126456051843126) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523155985) (lf 7305703364793423233038) (lf 44535523155985) (lf 44535523155985)) (lf 1040507)) (node (node (lf 84022336846697872777953286) (lf 1080963973643681820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241058964) (lf 138552290541646) (lf 103366241058964) (lf 103366241058964)) (node (lf 12765696388194831515674) (lf 6789095455934860443670) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211553)) (node (node (lf 34636696870935) (lf 1008908577555300382) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021045) (lf 9298194960918998990938) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789404901) (lf 7010591495007622332442) (lf 132506789404901) (lf 132506789404901)) (lf 3457359))) (node (node (node (lf 1155205) (lf 1089564) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 5682263785514463297550) (lf 14564270277) (lf 14564270277)) (node (lf 132507192074417) (lf 107763951239216) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96216999387275) (lf 15301910628) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 9372062982216054931510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497259716) (lf 107761669537806) (lf 14497259716) (lf 14497259716)) (lf 8523849849)) (node (node (lf 5972959257) (lf 16912449564) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010899150) (lf 7305649325995941199894) (lf 139653010899150) (lf 139653010899150)) (lf 3457327)) (node (node (lf 15033704592) (lf 1080976068271767582) (lf 15033704592) (lf 15033704592)) (node (lf 34638307647519) (lf 14496325720) (lf 34638307647519) (lf 34638307647519)) (node (lf 893003) (lf 1044919782925271066) (lf 893003) (lf 893003)) (lf 3178841))) (node (node (node (lf 1106053) (lf 117656804573214) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 119858847760436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 82472901722126) (lf 14698504331) (lf 14698504331)) (node (lf 8121131109) (lf 118759604551736) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436088337) (lf 17046683655) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849681) (lf 8855355991966666555450) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430036119) (lf 7969687075554907602964) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 50029725442059) (lf 1080983764853276700) (lf 50029725442059) (lf 50029725442059)) (node (lf 1116994424628740248) (lf 131956697071716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 57731139018789) (lf 8560136009401529499670) (lf 57731139018789) (lf 57731139018789)) (lf 3178809)) (node (node (lf 99517413499043) (lf 1080983764853276702) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570617411) (lf 7231790286609372577804) (lf 5570617411) (lf 5570617411)) (node (lf 7584194661) (lf 101165807632416) (lf 7584194661) (lf 7584194661)) (lf 3391845))) (node (node (node (lf 1006739467) (lf 1008901982968873006) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 9371972909123995729972) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049612) (lf 7305631307199385174030) (lf 129756131049612) (lf 129756131049612)) (node (lf 1892567) (lf 8560262132181328658494) (lf 1892567) (lf 1892567))) (node (node (lf 29139004465171) (lf 113254932398108) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286629) (lf 113263388508236) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930389) (lf 7010555462912068419604) (lf 136904298930389) (lf 136904298930389)) (lf 3195157)) (node (node (lf 18143888187405) (lf 11543085086) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366643761306) (lf 9371900864724097204300) (lf 103366643761306) (lf 103366643761306)) (node (lf 13208364209916567371814) (lf 6936696432321592819738) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3547567)) (node (node (lf 127005338427555) (lf 9371765739143089799212) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840344261) (lf 6493974566855176880140) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 7231871364596804927524) (lf 15906676909) (lf 15906676909)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4010804300da01bc339867511863b3420f88b10c22047469e8d3f1d7a15ec4168fb90ac53f361288fcb1f991cde40087369bfb113474b474191ae37f4672869d008a3ef445f887b110e179c33286191f8a3f6444b838307821d027ecc04100860c7a74fcd7b19ce05e45ff4dfd8cee19cc672806b05f601b41ad805f003e0804020804310f6225c46183c103ee3a7c7108cf9060637f274fc6b507ad35e611f8e9e99cb19c446e4bfd9af22ff40bc8ce49faf09c42ed4fd58c4219223cfc8010f3d3ea625a8fa89fa73b9418e4fd18d4608fc1d983689f9f19c41e947e386121f8c40087509f9b0f1c1d7837a9f9700fc02182db048e0a4239ac7e110221cd27e4c5d70c913f1e39f876e9d473a8c32d4fc58082010c7e2473b904e1cea7e2c35506393f0e15582b307013f0631086429f7f188c12883c7058d388e034806d05c937ee02180451bf638a42af8e228fdb1fb4408879c9f7b169c2b74fbb8d8622e27dcc8010fc5130e27f84c29f6f0f0c54146e9901a1ba402e4f8f894e3e3c02e4fb593060eec4cb4f9580ba3e540ee4fb38fc2204440e47bf8f7e1c1640987049f63142403e4faf8fde1f427d6c72103693e760a88f9c900b206c402865a9f573eac500838913f13eae1c6839314a53ea67d481070f831f0437fc8150dfd3ea621784f49f4f1c840db4fa581e604827d1c7630e8d1d6640887589f4319b4403c811100e196a3e1c80d0f851bee40986fa9e4f1334793857c8de320543784f9f82a63e76076807c9f37169c3214f998b56190a7cbc7a909711d0635587410d6d3e5639286e68eaf3a843ab4f9389ea1bae02e86eb0f893e3e7c786e89f231f0c7c7c80d0f491c9e40687268fa7055403e416f895e146c3e987db0ee220bc1b685c50d6d05b60b7802902d93e3614083aa9f172d8c2f78a0e9f13188c161452186da3e0c2904f87842a07727c2c3e1097d3e0e3b9877f0fa91ede40887b68f431f6c3d04ec38d4605847614f818efe1dca7bfc75b0fdf20043f74f238d460edc7914f7d8d460bdc1da83689ef73adc40b4f7980f60bba7bbc3cb0c56176c29183808f33209c3cc4f298aae3ca27bac0e701893dce08e83329ee310442be4f6f8bea1aba7b6c22f06c53dae04f83f108e13da668781811bd93d9e22784789ecb110403e4f639ebe0dfa7b0c6eb00b93d7e2ec85248ec720343b147678fae1d9a7aec4af099d1b8e37187329eb717dc3214f598c4619223fdc7fb0b993d5e2fc8f5588b23d2a40cc623057d1b6e36d88189ea717e423f4f5184a2176a7a7c40108f13d267a487b68f97209c3e54f4d84ae059c1bf47d98c423bea36fc6df0fb13c4602e8f1106a5143e07d812a8a17142c03c850e85d708c417242e785d601cc1734f4b8c42176a7a4c8111055116e22d8457006916062ab85809e8f113c7984f45844e08842b847f58dc61fd42e64f438b9a205c41387f49e83088c15682e49e7f1b7c3e94f3d90361f3279dc09502ca117401a4f3988aa114401a4f37806205aa79acf2d10553cce40f879390021e4a798c6051df53cbe12882c29e3317fc77d47419e322092370c6e10e813cb640887ec9e5708fc151435f86be1732794c4110b013c9e3f788010f713c962e687d110021fea791c2f706d13c8611f82f706e13c7e25584cc9e3b1f2c413878e9e371f2c78cc827102d1cfe400873e9e2f080431382049e2b014c10086271d9d3c4e1a8805d1e231d94375c7ff0dd516161f0841c8563014c2c282b104053c3e0218221039607ba786c0ed03853c2e0298223055a0802054c03f050202a2784c1250d06049a783c623016202a42fb808b04a6176a782c041029a01f2773c58b087a3b9a781c1cb03d93c0602a83e5089e106a77fc48d07ca106a77ec43908f13bee12585da9df3189477bc44f0bb53b8e1238ee29dcf014c7734ef581f2043a779c21b06993bc60b4816b06f23bbe29185da9ddb03e40a6810e9dd7091c3028ee988a6176a773c2050066107a772c15103713b8e31382c09dc30a041774edf850e3b4a76ec31106b53b6e07c8315021d3b6676980ab0c0a0a3a76bc37502d13b5607481b89da700fc0544725902a1c92766c0531d993b3e1108ece9da305440e04ecf80a6072c1024ecd840a007c03e4ecb80a6088c103478990261e223b5c76b10361c62764c69d1d8e14741b587cb0ca61b8c40b86aa9d8f1a743b487710dc61b7c40b87d30a36147432885bf0d553b161dc80b7034d3ace351844b02c23acc37187690f963b0e1b786590a3d3ace388878f1d66062a760c1db07221b7275fc5fb0d5d3af634f83c30d6d3aee75d86ab102e1b8c3b4880306d2172432d4ebb8b7a170432d83691d47201c408876c8f231a7c1de8ead1d461ada36ec3f10cd6027c2aa85670fc21b7439a87911d7309ac2e584709d6f209c3b4426b8be209aa75ac1e905213a762aa866d0bd63a72759c54d08dd3ac60e982c904cd3abe22985248d6718043594ead8d3e0ef40ac838b04760db2755c16306e13aa608e81a49d4f07a4752c4010aed3a8e4148ea190361daa135c09f04d53a7e17983689d3b076c2b34e9b888216da3fbc5cd10520d7e40d87f686bb0d7c03b835c9d330bdc1b74e978d4212b428c4e958d42058c1b64e93904e20920dfc09f031506f60de8071037d16c6038807705dd16be2d7807b0b61) (ReplayFast.packedGroup 6 0xa3a7a4cf49099d416e7dc8560a0b3114c7a7505782060e5425d90558d561ec4410505387c2106a3d7c5e909ce19ac25583f1096e11a43c987ae8f771eec32d40bf84a602fc1615051880a12fa827c227040141361c186aea09703ec78450499e7a1462823c3950d5541161f9877d00b9410e36d87b487ff17f41ff856ea0830e0c355503f9e7e196a81ec3f11f0d40ee04680c2a07308cc2db47f1845e0d6a3d0c44d095e1fac3f88f3d0f421eec28f848b033a134281bcf3d1d2d40d616182c5049e0812819c4cd20631edc3e7502f8e961b9a816c2130dd140ae0a6810ea05309441bd5027a0321472812c3bd0ee63ff2811c08d01954086373874b05a5407e2c98ee18bd23b827c3cf871d7540760f48318a03720a479e8ebaa0333c6c35550178bde1aaa80ac401097d404e09187050db14046200900f89ee12fa7a7c5fd1e9d40360468f74a017023406241bf836606fa804c561200f12dc3d887e4a00b17f4200856ea00717ec35650018f3e1f427f8c6010d593fbe26985129fd712bc7d2c44b0a313e7622685189f0f12dc7bbc7ad0f9d3c9e07d81249e43112c28e4f078dce1d2c16a4ee187e2158276ec5e70d553b6e11885b68f3b1e743db84cc9db3039c0644ed7846e1fca761c3e1083d046e09e8f128233046408d86d30db13aee2258e969d5701347f84e9984a23dda290c6a30a4135e634e8eba904f013c7f7481b8aae3c9a40ac44b1d8505be351816e902700fc7834811807e3b6236ec5f10db9203e3518eaa901b155c7f5480b8d4635e2404c0491f49200e1178f9c900300ec7c347ff87663c823fec14d1db51fee1158edc8ff3021c76b47e981d63b821b6c6a306d915862aa8560820b00e4082457d8aae15f20eec03b03b90fce01e83f287eb00f41fa40a5806e0292050c0370141028e01b80a28247012409141218092048208fc049023d02e602380b88177011c05d40bd808e02f20fdc04b03f507e602581f8821300e408443f7807a0fda083c039020d1f7e3518e98882b013420a4413809a104a20bc04d082d15fe2ab857e8f57206c3d547db90361f7a377c8270ddd1e2e41387e88eab209c3aa4717904e1c5a396c7ff0e591bd63ff86f48e931ffc3a447838ffe1e2a36bc80d0dad1dfe40687828e5720343954709901a1c22380c80d0e011d763bf875c8ea71dfc3a947398efe1ce238ec77f0e391c563bf87148f771f6c3dd47b18fb61ec23cac7db0f291c6e3ed871a8e271f6c38947f390021fea3f0c811101d1d3e408874e8f5b20443d6478790221f823bec77d0f0d1f5e3be87f28f931df43e447a78efa1e9a3c6c77d0f1909163eb82448ef71f5c3bd474b8fae1d2a397c7d70e5d1b5640a86d48f0320543c04775902a1dd2369c8130da51ca640987288cb7202c32d47319012196a377c8030cb517363fe85cc8ddb1fe42e642458e62091202ec6ef00b91b9e376805c8dcb1b9c02e46d98dca017200cc6d900311b5e36b80188dab1b5400c4fff87e217a43358471012e0a540e985668ee71dcc3bf88310d6d3ff61de816306d6196434f836d0b96171435b8ffb90521f3640d87cd0a3d0da6351836886e31a8c1b8436b8d460daa1b7c6a306dd1aae34e86aa8d6f1a7c35b451d8d42147228cc6a10a31146e350851a8a3f1a8428f45638aaa158a2b2c5550ac9159e2aa85669d8317c47604fe9809e3fa27f1c5f91fc53dd60278f749ff317dc7ea4f0980a23c22158c22305613c561108f149e2f014c78b40a981d602a22c2c0550b09143e028850e9dff015477f4f0384423c0a776c0411dd93b9e1138ee69deb010477a420180a60802101c0530405081602982048413014c104441f80aa107a20ec0550839106e02a841a88430154210420780a6081a0f6c04303d902be01f80ae815700fc05541138082044a088c0410221043e020810e818f013c06340cb809e032a093c051024d04ae028812a8253014409440c9809e0322061c04f0185031602780c4815b00fc05640b1807e02c2092c05102490456020811483d7010c0f541f3808607ca0f7c04303dd07c602181f0880b01142024403808a100a204c0450811101e0228406881701142054fbd8be63ef27e5c5f91f953fde0b18ec71d293fd63b383508da71b4c00c4ff181c23fc27f9cfc7054d3fc62138f8e9fdf030c0478e6b8122176a6f2c52b02d92f9e5f38ccb02f2346a6f1ce6b1bc6151c6f24e6b8a9a152c7354fa9827600f47d44fed806200a42304feb8c2215fa7f4c09101893f9e027805305813f962f581db04cd3f8e1718fd49fc337c42af8dc69fbf3ec42a94fdd9856343c0bf8dec9fb7054c0e14fb18a0e3ec27e6c17302fe2fea7cccb6b08222cfa69fc3f1104934f66c48d39033a320a67bc023004a05aa412cd111b6a05e4616476993722d640d9893e8e8318847cc46e38aae18540fb857e874f010402284c280bf1b8c3b4402191ae00844438fc5112e01147de88bf0cca179c34e8fd907061aac40b8827104a19c446e88571d7a184433988c280431d047e5862311ae1a740228fbd008200fc02182fb0cd222fc43785e70726076c01083a7113633dc60782f30476017c413876906de05e441f405f8aaa1f74399856304ce163c16486448043339417d88d70e8201147de88bf1f9621bc0ed8fcd0bce19a442b801d00d6017c09288970aaa)) (q (ReplayFast.packedGroup 6 0x20e62fc8838a43b0524573521b81c63b4a90cc03f01d201f290bc3a321c10ade2f98fc085570aac15b85daa42b132c090426d84be0292132c2650b8209b2909c14909ae049a908c04b241f1b9c3b3834ca1fb00ec09a8049086e43f2906c48f1fd1482e10b832506994826249841aa40f080c902c02b0185480e249900a8e0f1c1c08340078f063d8400384129f5b03747d65201811e0aac06351ff8872124c82951fd851e0a5407580aa8fb71f6c3f551fb959a0edc54d51f9860204e408251f781e6047a5aec59516b9004e00981dc8e073d843818106a3eb038c04280c286a73d84347876506a5020604080a0a3e7050c07b8110a3e3058456a51ef8296070a893c35d224e0d827cac1c71f2947b607382b305d947ae0118061015547a604280c6a3cf01cc0388362a3cb01e403d8362a3c705140dc51e1829604528efc1210f7e13ba8eec0f90225476e2c88b6892cf16542cb8966a3b3033c7b051d5828647528ebc6fb0171475607b810ea3a73adc3a651d181ba3c1a8e7c0ab0052043a8e6c4430b6942f685e89b4a397172c28f5009845a0a424bac5e907e240224b8c4af0a3520e61718648906f20dc41c807c92d725ac4ba859112e11df60a6811487ef01743be83f6a39320a4750836aa38f081415f4fad8dd23eb28e2d02f059d470e78782bea3831ca436c51bf85b6191217ac0ff05ea0c2a224c5e907da112423851bd890a3aaa8ddc6030d5946e63ea8f8106d546de226851c8dd71bac27751b58b9e174c16151b38bfe15ba8d8c3e1080d46be1128204a35b072c0f551ab81d63b4a8d4c25506f5469e2bb822d0add46960a78ef4a34703ac23e51a18bee03a423f519f895e147a8cec61d0b46190a854c5f521c519368548fea8c9719342e7864a9ee3155c7b8519b834631ea8ccc637090d3f6e8a880751fb5465e0a381289f4f1ba47d351958bfe0a4a8c9c22905c9464606c82cf01421bc43a2518f8b3e1874321518d8fea1cca8c5cfb90fa14626220840aa30f0bc43775185888210128c1c79f090d0c562f985a70ae20c5434d518183960802753c6051d4d3aa61e18ea8a2ff0c5c263517d8e3606928bdc31f06320534088517983d217fc147517788021312851c5ff214545d604280e31da602ac89c80c3219f113c31690ce9e13050c78451738c4e0afa8b8c0e5037145be2e785d508f9120624085d108f545b612a837ea2d7052c08851698af607ea8b3c5ff0ae13bde20384030bfa3bda8b2c03701b61b628b1c58709b2107a8b0c5d30bb211fa2b4c4410bee15a28afc5f30b690b46373874b05a11be61f9877d0df145762db915b80ee144a8acc0710a2543d603b90f4a2af047c00981f8a2ab10f421051538b9e175423f50cf8c0a433a8a8c1530a25453e0a887faa29b1a642db514b80f60bb22b4c569080945262b68406a28f12f40885145880e100c2fe8570a28703e40885141810e02aa89fc09302d544f635f86c716b144ee3668b78a273021407180c4a26f08ac0f64ed181da3b427b2c0451ec944d67b0805d0e161e340918015082544ce219854901be3e3a898ca6b142e0e1456b4a758cd619b432f8a74a25f0bdc6bc512d81a603446ea512b829a0c4c1b1512981be035463b5127829a0c7a892c337028e0d8282bc66920ad3b0e21c8ec2a2470e2c48a5121a2420e141c3890ea24328041c88924a23f0acc07382e4a23b0e54487511b877208fc762876b06d944663618b70a22f053c08a41c182a60704286511581d202c2889c1450251444607280c88e0f1bfc383510f8c4a176a886c08702d5442e046816aa213038c0585107878a441630c86b698fb067463e5103873e1abc2e9837ea203040c18550ff8a562d2287ec2191ec142ae33390aaa1f70f2c87850f9872e405a87bc4ab099d405e3339016a18b17a486250f580e20bb2879c3c721e309441c050ef889611c2876c103097543ae3e58710a1d30f2c81450e78aaa3b5a872c60307421aba573c0fb024d0d561aa831a95bf2b9c24d8adea1c70e7c35750e18c061aba86fc54708d1437622185b8a1b7076c336856290170e244055085a10a1aba86cc3b9047e203a86bc5c106dd43562e086aaa1a7091c14950d1848e0b0a867c2470bb543360b1836ea197076c18450c982b6431e256851aa18b0fc42b350c383d20c7a860c0b7163542fe3668b6ea17b06cc49d50bb88b6176a85cc0b7088e0a9c37085cca16f1d1c3b18352a16b17f42b750b38b8e146284fc6690bde427a858c7ab0f6942be308909d10563af20b7c16102dd411e3349046a15b185c75e50ab8bda1aaa267c11d09d2133a854c5ed2031429e08e841109a142960a18124a14707a42b850a183ee1b8c7bfcf7f065d427e1c986aaa13b155c403509b876a2bea76bc61b1dad426611d838d1ef90a9605b861b0549425e3778816a12b1eec267503f8b9240fa849c5d90525424608e8f5ca11f113405b861b0911423617b836aa1173b1c1b55089829204a2843c44f0a7542162e9837aa1070de42ed41c180ea0702840c15106c141fe1fc84be9f473e8c16a507d82b20daa83dc37502d941e60a28124a0ef07a483ac5ff0aed41ce2fe8406a0e30bcc1b7506f8c5a176a836c4ab096d41ae1ba83d2a0d313140a9843f0a25419e1bf906584a20f5a831c08f01954186125837aa0bf0224769505d83be) (ReplayFast.packedGroup 6 0xdd46f3535f823a35729aec3f11ce94d6e30d87f2a6b305cc25c472d83f21cb438553578396080a9aac039007a12ea9a9c5fd0ae54d4624e926c8c630fc433585550896178c7dc87930fe63b8431884688ac317ac2b0534f896e1ec432d534d8f964c229a5c51f0b960db29a4c16126114d1e2328e56a68b01e403b85b8a1d74c24875818ca68738ec97d8c28a5274a4c984534182e6368299fc76d0a3e171c40349e382c2278a99ec17909754cee27484b8a6731a8c3e787d5100e3e042e483708f4310443d08f708a43058c22685208873120421c847aa66f010c01f828ca66b00b40188168a66741dc851844108054cc6227847ea65f195c3f9532d9cb611946134ee98bee3ba2995d1e71dc94ca66eb8ca3032e353a993c09f0be209a2992c07700e20b92991c44708e102b607580aca643342c614817f1bcd4c7e2f887f2a63b08bc172531b830a379a98cc14d22854c5e0bd8d7ca62b092c1ce837ea6270e748305311895a113428f530f80e601c41b0530d8b2e2eaa985cd011b3205e460f447588ea11dc2ed4d6d882235b297ec66b07e24bf4984c4ad26054c1e6d08ddf02ea309a982d0f525b93ffe7dc87931ffd4c0e225851ea603489c05552ffa3fa021c14a52fda316159a97dc0eb01614be62e792f78baa11e297ac22f06c14bce21f8406a5e332c46f381971ab94bbe1e390289e6f00b479b43e387c6100a833d06706f94bb602e87a709494bae0c88dd6a5d301d403c81b8a5cf375c68081731b314b966838da102f2309a971c2bf057a18b480552e18292049a96fc5b125bb03b40dc4bbb97762ee437752db81163b4a96cce5f1a0e12d472b52d7895a147a8c6c09f23194b5615f8f75058d3d167a28204a5a700b406252d1a53e0e02967c511029205541a252cd9e8a080a965c5e504d14b26240847f008a3ce2963c5ff04f615c42bb84411db54b161b0831ca587039c17752c18aee469c0f552bf8fde16022e6c44b0b9a1fcc7c087d1102941268248828a57b1cdc3f9863304d14aee04380aea26f4aec07c831f226e0c6a95dd17b03da01dc115811106354ae62fc8648a56f07dc19782a30e7f1cfc3ad505d8492417295ad0230196023c1bf52b381ee049a958c2f702c612bc751908c83fb114c2fb908283a3093c0fe81d0a55f0b2432545638bce19942b152ad88a63cc2955d12706314aa695481d30ac6163c3bf52a98bf24a9e125828ea2db4a7c8b652a5846e3f927bfc1f71efe4a8e2c986e2a543091c2fc85da8fb317e422c87d8a4c7186405b92630d6d4a7e015802f02d5409e2259026a53b196428f518d859608dc8c68268981f027c1c88c0ea5371ce4411529985e60e1c83e50b98c3642e208cc0490231000e2148002820f04ec0835133827e44ca857c69f215d4a5e0389142a50f10dc943506d8cce41b2905c13124153c2607b8f08a2bb110c8ae4f87895a3e1a81ec66b2079497e17b929684db0364136522181aa488290ac1352429029606a80a4a2d3117492f514d842645a2891c233229944663649118870b0e14891511d87264472948c0eb2521001e1168006a4470e7c842521b8882488a7b8c6131ee1458e2219162a31f17cc8c7512d81aa44b2894c0e12251202609788088fff1a8c3ff47fd80821ff23f4c22f0fd1475e06982d323ae1d0a042c085243546061109180a403052c8a151e981ce48028d8c4392361038e07191e8a0a710e48294f1583963c522c2c4390b093c0e0218f02a52f08ec1db8368a1a70f241bd45a985b6434a1ffc5a907fd4a561d186aea5273e0c1b747d3845e1f4a948c22904fa0bba925c2310b7144d621980e10db1001e220924a800701342659135000e000c3858122a51f15bc0f6528d80f601d4172862305dd4a2e31082eca51318b424b5287843e0504374477f8bf2191a005c03d0efe1ba400583f2a50b03ac92d528381ce40ea940c6790b5d451e0a79146a4ff173c2eb828e8e471d24391527d812a024c2ed527b806607b293cc621089e17dc2ed527782ca00d293ac5ed089611a23abc2f706661d5c1b452738b9617143cf87ef090e18dc2be5271855649be0738826a4db111c2345097a08e0bc484b526b829606e28acc5f50d590b1603a9158857b0b142eb82bca4d33aa438e88311d793d867b08478a0e741cc23f447b88f611fc2fe91b0a4c7498c0d3526781ca402a932cae70a49498e38d882ea4c3052c8a18524a4bf00b401881690a494976074925b810e3b4a7b0c6051da6120240dc4110b26206a383c0f30e0d1f167b087c509e549662d78ea58bfa3a9292bc2770bb5495603b807303711f060e381f889e310ec03e4107820e1f0427852538aa206f214bc15524650a3614685d3052d49460a99218a49f00bc100924d8d02080a925c56d0b6949260aa8360a48f11042035245887a107a921c1550d32110c288524181d202aa91fc0e91da548f633e862b0cf246bc15f51f781b611940514767884e104a386c7670e191c1e097870723ed48ee112835a817701fc06780baa473169c91bc5f30c8948d604280e3015548ce1198362a463021c408522f8036008c03e522d87c61012915c6750ce6107a914c3131dd9489e044808b0bb5489626b921ca44715b42025149888245228d6c2212359488624280ba8e0700e4381521f85060b9a8a3c0f9228d029603f84650149))) (q (q (ReplayFast.packedGroup 6 0x156417c86ee8a67092c8ca4369a7662a6c0d4c581076219841b481a90a660f2c51e87ab07060e7c49a8a6106920bc4081830b0ea21d343f7875523961db23d5c1a91d7e2d441b485810a660f2c51e86b3160e1f6c3b6c67916a514ce0d48369276619843438b5b0a662d0c25686c516aa17d48718a6106ba0d24178876d070624d4081830b17761d32299cb5b0d3e06a41b493b30cc21a1c25989350d8a2d542fa90e314c20d741a482f102061db41c1830b0e9a3a4c299850b166a12ac2748bb5230d14ce2998b17215a26ba3b6c1a906d22d6c3628b550bea438c53089351d7e2d4435990e50eda2c1a0d4d13d16b626bc0d48b430cf62cd45d88934835344f45ad83690b020f2c51e89af0762198429b8535162e2cd405b84ab09d2047487b87b50f7a1eac38e81a903564d6449a4bbd84960b925d8c4ad09d240c23b6cec114190da62c083b10cc22b3435182f70eda0e0c49a8369168612b40b09339267e4d2a3b6d3d5159a0bdc35185810762198475f8b510aaa24d41b48b43095a2ef21b4c93527aa4f0c56682f70b020ec44d7853502b20da43b6904106e2180c9de4369935e0bdc35193b30cc21a1c259850b166a12ac274811d100e2ebc2878bb080bf08fc1c5809f05960da402f92caa7ab4f0c5668581076219845ac8935071e44bc9b484ad166a14d45a153c3959a2d6c9e993d5070624d49e186610d8a2d547f88b0727ae46ec50653d7a71e08ec9e2876ea7ab4f4c5ad86c51ede2d529e9d13d16b546c622791b0a7a308fc9e649dd82c227729e7c34902060e1c18547dba5461f6c80f481b85ee1a8440d53cd9ef60da284cc38d21323dee7bd86aa9b3f18746cf53cb8baa0b0299dc66126754dd6325807526e9308e1df8557184545ee18f80f922f54e3e1c5925ea63f00bc0b450b3903a205c40387cb21654afe95f87b8a39707dc371868b065d42e61c79368a10b44e423f4d9f8be64e3a682c4592541308e0fb90b8977b058440393390eda2ede8e583708b034ecc54d8c230b022d6c1e189ae8b031a1c2c08bbd263e24d49118a6102064ecc54d82f106920d7433084b3210a19e429a838316a6142c59a830b0aae12ac2748bb70e99308e3438581177a24d49118a6102064ecc54d834906ba12cc9e58d05074247848ee8113022a376c6cf802900e205d47698c22a7971a1c2c08bbd126a4ecc54d84b3244629841ae8349020634148ee837ca63f2ef42c093b3153619845a184ad244629841a482f1126a040c98f874d06160e0c1c890e114194c7e35087cb2166461a818c11d02b63d74818851aa52b1a8c11d8447263d407e330901ea08341348464bbd935e2b3435193b315361a1c25990410a162ef459a5041935e19849d98a9b159a41045ad8e9916860bdc2c086c516aa17d449a92950a662c5a94ac61723921e441c38a0d252a2982820d0411599081e1138206a0834ecc54d8661135e3a645a185350d461a1c259850b27962cd274cc3b505ee1a8c256881b82c64f2428f85c78b96171c751880e8b032d642c086bf16b516062c08b43279a2b3433d8b3509562d649d98a9b0cc2206c3da84cf135d206e79e86db1d2e431c2df815720820df22c0d3cd159a19ec59a8b59135e12ac9d98a9b099e13a425593b315361ee43f786cb0cf22d545a98537162e184c208881b0b022d440fb85f31d3228f29e6c67b166a1a1c259850b16b21a749e5d3b3153626bc5dec2f709d212ac33083b5099e2ef43dd53c9876a0bdc0b19338a78f12e4347830ea65f49f40b84fe5871608ec2f2932e8e6b177c16590db0e6a3f92920c08724814ece9d9867d26f31b145ad51b18c424de48d88478a393185c0ac83bd23921ada9e2cfb90e6e3b84993858f255d4ece9d98b54a787400c5a853b3a2b24eca9e0d27d02d13e5e33084ab09d21bbc7cb53bfa036441a9dec23b14194eee7818344a77302cc16353b582c61a8c86c9339267d4ece9d98b589d2b058c74a87711f023cfc41193b4a76f0e3c49a535b889a4d6a9d9c6bf27654ed635585bf25ad4ece33e8b5aa74312b433082f302c20e1c9d0851f0b96171c751836ea763127c78353af8bae0a4a9d6c5f30add4eae2fc8290a7530fec1f353a7a5de433c1d753a58bf20a4a9d1c6110b012e962cb8ba4a7430bcc330939f8faa3cfc7c0836f0b92196a866ceb721994e7678782c0a56702bc95d808b0a49201617b90f7095620143da414382864aca6e9cdd31a9a065c64e539b845e42029ccc6170f2120163518ea110094de69bc938ca72f188c7754f518c463d42950c62325414e5611182e4a72718ac7a8514b80ea452a9c8c62b1dd52ede5db9186a3a7474c94c5371a6e20e029b5c3770bb520169b58804a71f167c323538d8bee4cc29c5ccb91aca065c6f6447d889e11f29c4c3a120c11ce639c87d4a1a7092c86953878bf615da9c2c045008615da81ec4ad20794cee255933aa70717dc9c0c45308fd4dfe2328c28a6fb155c309844d0fe53ac62f986471d6215c29bdc62307ad4de60428496a6ef489c057533d902e1f2c98484ad103a1eb440f879326794dd603985b4a67b4cf4877536985ee199c9b45373886e1f129b8c24b075d4cbe997836ea6df058428f536d8cce1a74255909ca6d7172432b8368a6d312ac6bc536782c605644b15365886a1ba29b0d3611bd94d8e0bc8c0aa6c3) (ReplayFast.packedGroup 6 0xc842de8b4f08a63d4c950917507ae0a045248ca91ca60a7c71b45bd8a8a0e54178869d11be236c2de8b311772396c377830b061204040e98ea516ca179c0ec85c9095e2d0427b8e5f08661bac06d80e1184e0a0471b46ef8d3a1d343a786ef103a12bc8238b410bce40445b245bd872a1a7488084ad0e9a1d3c377881d0b7a411a7cbca6d072a1cc4190868706ba392a36fc6cd16b513b6343832106ca416c2768b790dbe0d7439883a912820e3c72546dfa0b613b45bc865d0dbe286484c89ba8dbf416c2768b790d962dcc4a0838f0cba0694598935914923f447c088230d56179c2f68b651d4e2c42276d05b09da2d6c8ac87ba89db416c4a086a322b22dcc36f8ff10d5a400c58885dd0c062d9450c8555047613b404f876f257a3b862258447169e14a45904ec59d4a10048bf44ed871613b23aac623048e0b6c3aa82929d2f17dc324470381e61c0a5dfc44b0fe52ece0bf931a962b095496848058cd643123f1c5f708f91ef63358ee08bd717ac86d476b8886448a2e4c669212d156601d92108a9f01cc2dc44cf8bd6436c0ed87e2834b133c2e481a50d9a14ac1b444cf834a153c1c7905b099e198458885ed0d56205c75b84eda0fa26ea0dfc6cb16e506a62f491d2834b1724267866109661a1c17b86a306ca2c545d981a909da069449f8b0f0a6a142c59f8bbf09563e5c32d855902061ec45b18a6b096e0fa483b83ab142e0e2c73741a58352172417b86a30a6a06940df84ab100a1ef42ac9003136106fe74b84cf160626ac3b5815920fa29743b892170e2606fc5044e979262201447d41a5a09a1b442e4893b0a6a26d485e8b3b076a05640d24bb3962a14ac2e44b15a0b62c548ac8b78968f0e1c1c58a6d16f2485c50c4b158b92133c82d82f70d462de458887bb06d2400c5b28559095628462938b408dbf0e0c35845c98dbe17243668369099e198482d82f70d462d3c4998b05071e14bc2f686ab16662074255909d0cf22d1a36fc6610b923a6426782f711f626941c78b148b931b7c2e48b4c8dbf45642e48a110dbe0da2508c6d116911b7e50885c90dbe26b429788051665284650885c9070e0e2c5a68a5f242e282a508c9330b93198417b86a3095a28445d981610b92431a5d9c661095a206c47d4a11870612b436f866105ee1a8c5d985591d2e4e849a4838b0f9e19e484e8a6516d6485c5084e97926e3afc49f4bb3899e1a8c5d993a1071628142678b0f242e295a5d9c4cf12552c5625686a302c24d2481f92928dbf2c54267905b05ee2d3c5bc8b110dbe29b490b894102c24f3c50c4b15899e416c17b86a307062d3c5bc8b11095a3afc2ac8b648f7b133c4d2880516051cc61a48a6c8ab319842aa855907e217a439847bb8da22dca3d5c4ad21661aac2de85bf100e1f3c74b476b876a1eaa36fc6a3274225022a7d05b1281134e0d981590ffe1dac76244cfa25e06a49ea936d0f7a1b34276866109661a1c17b86a3037a134c2858ff113721da459f8bb309561eec26744d386ca14e429a8b15169a05b44d686010d5e0ed40d981590706361c83e84d30ee2360c36f871b0a9e12140d353d5a25e06a43668ff1127d4db63de8661095a206c47d8679095a206c17b86a3136642743e793d48f7b44bc0d486cd27b5069625584cf023a1ef438e81a4a25f4f7c9f0936d0cc214bc2958933166626b41c784ab076a44ba9b6c661095a206c28b86cb0a5e4f644d5853126d94f869ef905b27c225045a789bb071e149c1da936916814f86330905b095a206c4dd53df9fe24f6c9ef852b16994f7e33084ad103626e29eec43f0a2117263e787d5100e3e042e487dea7b73fc482d8b78900b0ed43308804a6db12ac17b86a31036269c6fe87cf26da201c4d98555231e26c29ecc9b510362d2284cc5ef21314f5e0e78208a7ab0584863526d8bf64e128e9c3f1093649b23d5d1d30f5541f617b83b520f94f3e11d9292944b0d24512481b876a206a7e8c2f71fa14f0e5b2859716e54ef62e886aea76700c40884bb79d423cf45db51bf8bf2188c8df538f8c42125a85dc6212175477e09a91dea1c712fc26083fd21c54cfe0c08cd2a4bf130426284fd0809472e6f6818318552dee25084a316f5416e82d86bf267e2d343638b59076e497c9c78f81267220c459f852d23954e3e82d86bf267e497c49f86c516e24e3c3ff8a17148e4d662fc934f8c460b6c324534b823a359299fc6bf20b61b1c5ac83b70d6a0d94190893f07a626e40ac8527167e04746b2850f1b614bde21f84c4a1ef17dc221843f25ee3d6a80dd01b0d6d438e086807ca09b17d4826505ba0b61ac2846c2470c460b6c15f505ba1c644f435f90e307060edc82d8529211a416c35f90e30a522d341db893f02c243dc99ccf8110621dc479f84af0d6e170c28f508da11a497e5a68161127d416e35f90e305ee0e0c58f905b127d472e3ed8b1ea393188c16050e3a1c61b148dd838322b2284c5a4925f1fe21dc4585893b1e7e05847905195a672147a8c3c1612605438e8dd86c50d8e0e0c35685f516aa14a487150f78a5a2cfa82dd1c913711cc6398868920b5438e3628ff120062c6c5af8a131616185c2aa925f252a1dba820c5c50d6d2eee3108f5a8fb7185c35b47ab8cc20bdc9e7476d848e0b023aad23505811d46137827f0bb5160630e858c8ab315541f8934e85f3)) (q (ReplayFast.packedGroup 6 0x6944c747859fb21e1286fc5970b262d9a86dcaa1034a2b4a4cec99d034a2642106c04b04193ae63518eb8a1b3187c7ad50c58cb2146a85ec4af02c6147a859d0b30a3d3ae60b1844d1d721dbc3e8929d21b11e163c29314a1671f5438e81aa8b5317e42d450978bee42562298478a10709cc8d5506f871e250276bc2371dad1e163c29312a09b176423c503f9906407e2a88cc4a01f14c457f409d836202740c54f9b87760f045414f978d7e26e27cacebb207a1f443448fb90f793d4e87c8ed70dba207c3c9825a9daf43e476b881e9e17188c16d8e969df338ec658829d1c593b860b6914104960a4a12dc5cb04b53b5e1cb93c486db0ef41b64eb9847e4d6a758c38f12793a8e80c8dfc9c6b12b41f884ba984b17e493f864897734afc2684bb58d3e0bdc7518f22975316444f64a118d822dba46fc4ab09ce1a8c17b811d21291fae3de8fb30d551ebe3678b568f4b3a8436d90d506d91e2e3118ee88f0b0de484192ff03be3cea3aac6410bb51cee2ca859117511cc603c80770b661a6a377d1ab0c9111c62d3864a84b7096c23846df8936111c3d746d58c3e158a2e4cebb0fa21e4c22583f10bd2437c81e45bd9d76462c402457f8876107a2b7c08d02d1158e2f98f9a899f03b417744b1875236aa253c401090105c6015802f02e1127e3cf848a841b08347ca44998e121cac8ab446180fe02e2224c27b23590fd6073926f251603221a5c67502510cc6140928486170e7c99a426b82963bd2134c0af01624aec97d9115005201c408792e6847b188c7ad41bf815e4aec12b837e813302645bc81bf20062d9211cc02903af01c408741bf928202645bc84ed15b206fc3988a6d05e2456432f855b278607548728a1883ab0e4426741bf81322de42768ad9073e1ac20c7c09f143102664a08099037d0466128906e8133197434e84ed15b2237c46d83210c5e026436f8269162217b411c8b6d04d628641cb809f0d56207c40e88211f721e4c39b87e10e260c2c0c7833116ca15542b184490f7a15840ea81d716620fa41f7867f16823b84237834b16423b5c24f90210db24c9c39484c5137608f40fd83f51e1204642c48d4887eb30ec97d8e4486970e5c294864d169d0cc604f85f30b3e0cc2185c09f0b1e0c2c5b285f3066315bc2b883e903a63ae2185c58f013e0c2c2af84710b964abc993430b813e4abc132426b8c3a2c442f688e111ba0e7498993150bf2092c77d815725fe49f40e981e903be2d9479d8b4f0cfe2d0425793030fa23ee42b192a90b1e3c2c2c68fc107ca118211cc269013213b456c83210af208e450c839d262a17e412592ff03a607a47678b650eaa164c2b18a490fba1e2c951423984d22c442f686df0a8a13b456c80990c5e197447088dd11be236c1cb809f0d56207c40e88211f721e4c39b87ef0fc21c4c1988b210c420c2c524823916ca164c2b181d70ac20fbc2948b4f089611bc0c78f8f01be103c0c5418f86961a4409f813b031d08e6128809f0c5e17cc7a8844508e211bc1f4842d0aee15bc0e981e30b1e099413590bb01c2171411e823901e2129c2be87a507b61b5a198c65d04d22c442f683970d56207c3f787931f72027c36f844708e20fa41fa8b650be60cc21fac593203e3dc42588b30866309a4588865d0bda0e5c355881f0f26027c223846f093e126423883e90d3a155c76b87ef0e6e1b7c317833116620fd45b285931ee212c68078b40881f056c4dd43f587d2184c2ad85770ade074c2c782650afa15fc207820f07ea0b4c3a58784866319742f686ab103e1e4c223847107d2205c3e587ef07e237f45b28b4f0ade163c7b88a1085eb12bc7ce426985ea197434384ed15b209a436f430b846e4a8c3718b650b1e3ac2134ca19072e17bc34e83210616175c30486210c4618745908a4916da08dc2ab81f722a609a4325858f0dc61fac1af844d169e149c3424269812e08dc164928504d20e0439983b10e760a8a185ca19072e17bc2fb8f5b0c92163c18582df085e114c2278813169e2c84355881f102e3ee43e58dfd166212041f48401066110be2fb8f50861708c42c78a19072e17bc2fb869d14920b94355881f1f721fbc18586e30bb22db48d1859f07d20cc62b08b648617163c2fb87ef0dc62db477c859f0bb62c845b2844521cd0bd62fb809909da2b64190931305ea192416d83d685eb0c842768ad926f64c4a04cc6df09da2b643528f97075e29b41ca82f10e620c84343835d0cba16f458885ed0d56207c40e87930e9e0c2c18481010dde2d3c22582f51682026404e846f093e14b459042f58cba193204cc73109da2b6432e83210d0e0d745368f970d4a0ebc2de8b11072a17b4355881f0f2620743f082f10e9e0c2c1849101166204043778b4f085e0bd43ac854511be236c5a084f701321bac106833123be056c81340998e6213b456c865d06421a1c1ae8a6d1f2e1a941d785bd16220e542f686ab103e1e4c40e87e105e21d3c185830902021bbc5a7842f05ea17e412c862f0d3a237c46d8691176a163c10c85c91f821b9478384b1164238d416d8281149230949ad809903921b52217c65d085e1a4421a843124e910be217843324e91bbe12585f90c5e237c46d852916421bbc16d82811492309c0bc8da106ea26ec1df8e528ddf111c0e982591c6e0a4410a809708e211bc21693b08b7b) (ReplayFast.packedGroup 6 0x1b24362887910d621d41d38ff110e620d4438483ba4da00fc0218045059620ec478888d03b630347018ff111ca1194702483ba4da20ec47a889103b6210c7f888e89087010c01f8c0d013e212241dd26d007e01141d38ff1108621140ed888b1076306c4444845808200fc447884711d6239c081809f17ad210e020803f008601146068e0319ea210c04f8845108d210e42188e2908b0fc404f88449bff128c7024cef86e6176a60bc043008a4d4a455c01d00d200fc021806d0c0a092c176829080430084035806900da01bc45592a9074e3eea34fc6671d45008695e869f112e4aa47e28887008a3ef43528021117e17dc2fc889f116221ba405c3bb10151a7e95e869f00da007400f832104021a9401f8043008a1afc45b88cf212e3ef43398021113e22fc46185f907e207dc711886f1bfe305c12f8e1a916f007443d469f9d3a1a9434f80450d7e4af446788b7110e3ef401084ad05e222fc2fc8cef10de207484f4e9d9d3a199c352801d008a1afc95e887b119e226c0108fbd284a17dc45f886f107e3b5c44f4e9d8cce1a9474e92bd004217742fc8fb310dd3a7682d88ce9c270bc46774ce58cce17b480c8eba9087210c081888891630fc474e401d9ea600748dd886e803b3d4c7098ce5003a22c444b4ce59ea649b445f8ce5070620fc7608fd9110d22c66728f5324da22fc8098fc51f9500769e6889b047633947a9926d117e19ac2aa9013003a2ed4255867511614f366728f5324da22fc78f8fcb910e3b0441f4f5399ca404c00e804511ae4af43338fcb1f7a00844379427117e17dc44f83f11d3a221c7ec83831ea620fa7d9c3b7071a4f3274ed09f1f663a727b5c5f11ed5339667294288e07012438145738be615ca709cff1113d21de93688be906b0104021804510ee0fc47098d1103b6040c41a4877808200fc43b8847204f027c0818be285870b0c78b82bca027007446786bf11ae456446788c90d8a00727d0c049202515de2f9857699df15547d04c0f83b6303a00ecce5003930266778c0902f2361a699c5ed204d33960208045098931f66c08c7d1a650076672801ca37346e428d536399e24d8c6c44c1b87e2027c60d542b9fc237e278fc39f1fb1007646e801d1e3e50a6035806900da01bc4554f1f919e226c33e81a5112d3b362088f1e803b237487d88dd0cfa0f2c128862b00d601a4036806f0cf23b3400e82c6a84f179c2f78876803b01a400e801b221614dc0625425873a3f624bac66b12e94e162fe9384a8470fc474e542180a6013c2ec85d5058d476601b804723b1507e14e82cea83b18ec21a9020a8373c5c8688200a8332924a0bc3bd146950561bd816ca82729ac35f8a68a7fb132c59e4f9185ee0dc2209c3db08251cb6396811e92ab039c9fe49538c5e0bba4a5c95312aa10444a544ef886612947c884ee8e4706dc39182cea823132c375540f8c72502aa06c2331e09502e3458b6ea323083c130829d2321475e03f91d68e0704bc3815409871a1aaaa03c4ab09754b169628404a80b18bc2d94ed582963b52a01c14515cd4b1621f84c0a233446496254018296070e07481c2a7ff01fc05053fd856640ea8a6c0e91dc910560728ee4802f45342bd801708294fee07082d38c7a0b4a9fcc0db0dc94fde0a892dca7eb052c96e5133890a44ca9f9c5930b222dba9f8c04f00a60b1a9f7cfc307554d9e072926a93c70dd41d4490da6ce278c486508b82c6422a9e6c2f704764f329f6d1bb07494fae1138204a7d34fa41ca838715f94fa64be838912514f9e1ca8940a7734ee45b952a3829a4a8a9f2c4cb0f894dc69b88b76a79f2dcc9e78b5a8efb0c4c3be53e381322dda837cad920de2de23f5c66b0fd54f8656c93df87662a9a917d22f1da54f6e0d685528fd7179c3f553d9844e080a9eac1b312814f4e0dc8552a79f1b3c5bc53c580ea01cc2d953b994920b2c50c52118da248429d8c22903d91cd611b87348a974ec42a6854b1d194ec66fb85471be94e860818a6ca6e32db42c98b64a6db174c2eb8644a27b2de45b986cb16ed284635f8a10a27744ec9e98b56a27744ec5ba86c316ed44ee89e913a86d30da4593535b8896113457f531b81da4c7298cc36916ad4b4604b818ca58b2d543608b58a57f4dc41be52bd8d822322954c6bf119d4a8e189835aa53b16ac2d6807ca5172b4c56b86cb15a949d63028f66a4c70aac41348ad878a498a455c8ab115a01f2852c0ab016217e491340f781ee4292278c05509e148463648b76a3bf398c61581851a1d474e10d91d08e7f3dcc39f82a6a33307d49dc4faf9f5e3ca28bfc14715cd435e7338d0b096a39ba151c6150545410686b9046a00317bc1cb86aa976f113417a900109150dc62579339176e0dc441490408eaf04743ab5071870e058483844738caa193c32b8d7888d711cc2df846aa2af207c7dc85ea8ca70e342f7823b0ee220840b086ab0ca60dba7e3c5e90cca1aaa151c3b31fa207dc7e382a2a25f08b40f65123a44e02a2880ccab1bc2065c6ac50f9863e0c6c11590809aa332940cb8d50a1cf1f2c749851d0b861ada861d29f03e13ca63098f28a03b19bc081830c9e5b47741bf4ea78bda411a3c2c39d262a430c80e8ea726311bb61ce878486bf184c20885570dda0d7c796879b23323dc204cc099154d266e0368043008201ac962498f9336)))) (q (q (q (ReplayFast.packedGroup 6 0xf42c8856499eb00ec01e866d0acd32f601b803d007210047528c2d1a220a1c18b92c1005600bc0eb8ede991f12b49aa4c4b806e00f49914c1b806e00f42f690ee8f8319942b3479d8076012c8e087c0854703e40b44147828e0a8a243c4110c261134257879d090d305e74484651861303609a813b19a5006e00d929c89e3006c2784be58036438a5e1c01b21751f4e00d87d29777006c7ef4b4780363ec2572c01b1f3d200e00d880288b7006c22d499b80363cea477c01b1e7100d600d803480fb006c03e4355826a504218ac35524d648040a581bd25ba01d403980e509fe19dc18a864b11ae168c74b86490ba623bc10282c111ef19c41eb48f5983e39042328e3e91e711945f748ef806641422d4cecf05810d56477835506ea06f40b6852b07aa188c41c915907550d5647780e901da03941aa88d711e60f5c1e985a906f20c7c1608f031b3e3b3a479c35511ae23bc07686d50c9620e40de852b253e44bc18f48ef91de3b9418d48f18be607b2477c37511d719dc7e748e980c606e2473c1f7119123961308f0691c704cc85b82d491bb0a4c126824b02d1235e30f937a919f199476e48c99e523cd43ed48c38266047a277c1350996121427747ab8d3a1eaa45fc0d3283d00fe179803e841b00ec10641b7827a06da12dc5c104b522e61c78b4690d7024c43548b7878a505a455c5ef281122963358e348f43184c3d047bb8d8e1eea44fc5e925f9104e212841288c3033c230489b829a053c34d48978d464ac2448c3b92769223e3518fe48ab308542ac488da4fa3bc2445c4af206118c62fb91b08893199c74a40a38d4218c2001c135000500862f1935080230c5c224400b84363eb2004c46500161bcc051800900220082444c27d2509221e4dc8997071a25fa441c3970726246241dc83b072e0e544fc4881871e41f243fcdc1198a06746b9487d8326317a43dc5cf0ba2125a43cc8e111761b0c36488d922b2232a43bc19b034634da43ac20f205e507a439cc0b1bea21c62328df090df3aec8c587bc90d7006c12a927690d313b44db485797763fe411885f70c42113c9c680eb1e8e3d441724849892a123c2ed4847863a0eba26bc4d721110cf60a3833d09c204a2422ced9092a49ba421c5f7233920ee88e8914906f03cc90a47c1842a0a6c3e04835806e036c37347ed885a00f406f813d0dc91e6e34086830e6b3b0c210843b097d1b8e03a80730b6d15f630684110b2a15f43f684868c8b39dc65c84851cf1183e14f829d1c6517366518c97053632e2166cf1524fd026e04d82cd04c915ce17883491069119e1ce831887cb04c409e8c54866f034c06c8bd0860f06048fc42a3866e0d2c8924295a25619dc95141d5826a0482036c4a3093a2b92034c603051a0a4c0e681ee80bf17cc2d38570808b0f9492240439cf230ac2328e748083199c80c92d6804300f4232842d2089007e2e785d70529006e01088dd003619c433e899a803b2f940cb8bc28037006c44f801d0082163c60b801f0c1e19c40ea40418036221c00f805f11ae227c00e886f07264e1439a401d803a01a4036801f05da017c45583a9266d00fe334838927a1006e15188a5116e186c22380690546006c00e80c7110e017c020803f008601142b985cd197a2f3c6478c4b08ce0c1418384890f361b6c35588d68b9b02dc42b4573893a007c46442e985964a92151c02111ba007c46482e90a621b3c45c406f8d9e42fa035c19b034634b200fc88700422374036806b106e0d8c0218045003e15dc45f401f919e007c036806f0ab619e42da401f8ae622fc00e887b003e01b433c867d0406230c44b83490545164e298852f083515ce02180450ae50ba602f88d6854707dc6fd405f8546221c02f8fd885470a8c17d859300d2017c7b786af0c020074036860305d249b4021887b117e2324437889f03b60b2c6ff459380d2017c7b7801d00da1abc30182e90d0e173443f88f3107621d2151c2fb00be49b435786030bea0756036806f0b72007443d88bf110e21bc46788c90b2e191202fc05f03aa0e7c44d405f8706183c00e805f0b1e0a8c43d88971fa21dbc3f786e30cf2230a151c1d524da01b40378fc522b216e202fc1d5003a0e8c711860f00be23240ea85931f8a183c1d18679073e0e0c00e887b10de0b2c15145938c1e075400e83a31c46017c2c9483f82fe05cc5f945938b2623220eac1d527d90a8e00e887b1186226c44b823f0545164e2e688cf0da222e20eac60f0cfa0e8441b926d1086233c45f88c3107e221c44b886f0cc6164c178834903a9210e33c860e906f19c43074735803a21ec45f888710de1cd446448358cda432a322c01d00d2010c03682590596076c1748e088c1f008446e41a983523c746fe45cd80422374338887724da0074035806900da01bc2e68883106e45642dc860f1fe221f2307c01d22b222042cb803f0d5a180c61d809f10d117368ac85cd0aaa2dbc2ef860f004223dc29588ef0d4221247f886ad0d6223a430183830896463443c45cd80da01bc93691590b72007403488c905da165c3568e450c060b2c43743a78d42173202fc5f50c3e1912010c02111ae017c8ac88c880bf007443d802111ae1b1441a83a7242e233c4378ff11e3e3f1444f889b112e3e6c41f82f700bd20d6317801d00d201b417643a78d921b1441d91bb24da) (ReplayFast.packedGroup 6 0x13d62a484f49c473a3c2a48e909c3f1b3c46c4e1b808e316a668d05309890d5602483549977065c0cd8cd098c3386c65d819918c1386e0cb819b1acd386650682cb14790d4e21b83529c2b06646244c4385360a7c6214c378c7a30da703cb5700de2af26c0c3b106460af45134d239066292264fc1490a251d863b08e37042a382a3b0c2170436381a3afc75f0ec208741078e288ec31d7c70c82131c711d7e108821f0436387a386cdcf0422377a382c21f26c9047e15782230401004e10b832524161d7c3b087050e4a004c08f434d8e1a0d325c9d31917252df65b784a309422df2628cc7b1afe067469849919a4636040cb8c6c93130efc51a472d8e5a23e647c81a1032a067c62848f998fa064c0c88c588e5b26244c888f88df30a743964015924a23ec0b18932801b3ea425a800d002a1be2646cbd108ca32fa5e6cc8d193e097c5e64c17982e3a0a702c6ad0c060bba383c19d0e0d002621680089c07456449d473f83ee104439f4dfb823a350a6f8c9350d9e24fa6ddc93b1b3724f436889349b2f12bc81982f48cdf19bc8764d8791de3cc2675c3a10d6533760b18f90991f091c28cc5ff0bb508f6333823d0a323cfc410882f147f1aac2dd86b68a3308f425686670a3216fc2e182678d5622d440b423d878a0ef41e18ce50d7e08f45088ad51546291458690f30c46055c74b875b05b6285211ec23d0cce1b041e283bd07860ec413388170f96431c0ab815b191e28fc8788a82991f0f144894a3fa1e62492133c6ab119e28fa11ec6c1078608f433b8aa0847b0f1467284ad00be169c0e98c8f047a17bc80b881f102e1cdc3e585190b964abc133423d940a08f44fb4c8f876246fc45b864b04f6418251fc5dd0d4a3e2c5af934f147d1d6e8638f1b202d1cfe05b861b1ee61cfc3ad85cb093d1e262b6927b24351ca6072920909264b4a00bc7290f12005a158c1cb0562014c220856d1e061d44477922c9897497407c814b1dea4c4c6ff4107899603cc083450d82a6143260dcc671af6065c68e47738ee64a62608ce111ca60c0c6874bf78956429a48bc66b0cde245a5dfccdd1b0205fc5fb435fa4e60d7a235c3f10fba1ccc3c787bd08d6096c31d92ca972b37b468781731b612bde04f8c1295e3045c69e8191032e31ca56fc63d204126460b08990934724344d14add80f2043c3df49dd8d5a1744292499f9b7615346c3495d82f205d467544f5886613d2493c0e700f92416493890513ba267a493c95d124e056c578495d82b2058c4ae4625889e189424b488f813e179411d844b2692058431ac7d10faa1e4c39b8f8108de4c9c31a888e95b7014c113807c801704f40054a7f8cd619bc53f4a7d8ce616ca036c06d15be2bda036c06d15ba128456d4a7594ea18f431c8dbe94eb365c31b8d9a874f0e2c1d348db8ba6173c9f848cd807a00ec01b8c1087770eec9ef48c7a40a08021d3c23b0be20e9a45ec15b21d522d674986b6915f117422f8034901f07dc30a83bf047e0bdc7f9880e9153032c064802b00e60802451c11d21652266038835a910b16442f5486d87e2401c402483d895613a44ba476d845a08cc18e40c181820b643b647bfa5ee1302393ca7514fa19bc5ca400f81a61d1c3a187270df6200400780b88953130420141d58c7a03842544135826a13cc3df81d490673e6c51383b714691be68fb84650df11fd63e887d51f02223a3e3c21d28391cb610784990dfa02e4006800f0e591f061dd91048f6708a418c479796d21e5630886b6844308849ab47858c3a17d42ed4059873a01622bdc5891d9d159622791a301ce11b67618496848b1a845df41e99be605dc73441e781f2021c77a806300e200d48a0845107cd061e087802f03d5015e6188c190af630ea000c46d119a000401b8039107a015c45e818703ce227460d87970e2a06340ad885483cf20f402b88bd030e079c2b288a90cce415464741e7906600dc01c85e10bde231c436805f0b4e0ffc0f3864b1be209f413d807d11362f6a0c3c83d07060e541c78397110a2264436805983d21e1412585ff25fe4c5202bc0370072179c33280570fca1e1c38987b1103a323c4679001208e22a41c7886d110a13fc44c931502ae4f6c0c34057807600f42f387c0800b169c8514001916a11b400088c70a5637ea000c8c1119a1ecc27f84bf0a521614293846d115e228c2088613107a1304259869d0d4a15142ab80050002015c02c852b11b6380c44e85ed088e312c74587950f1e13d41c783971d261fd43e38855220e09123cac8c1082200dc3ca4e0388a617dc23f8ed50aa51e563ca8c309bff021c0b44dfb8d82236a65ec45f0a491ece466846d0f6620f41c18395071e0e5c41988b5110a22644369313262a45ec0ef86710cee266c46d83d70d824a8446347b388da22a445a86670f66227465e852911451ece454883d0cce00dc01e80390a4e22bca0387b30e2a06340ab8eae997b17b46258f330d551e56460803b007213242088ec31c2a344c7348287062e0eba2b2c03d0bfa100465e8e6688db230446a846d237621b2236cff1006e00f48ac88c7113a179480188bd0aca1f943ca846d114614a487788b49be30b8c32545e38bf23f8c00d8fc08acb177c2b2446d806e00f422385e3093a11b2688c11d1e923af2473c2f121410ade2d382b687830f0447345658076)) (q (ReplayFast.packedGroup 6 0x3edc43e92131fda3732084c60f0c5e19c427284b3120636142a2852b0a62140416b90030d5a3c7494086030cf206dc3178ddd196a259c0848486836f3dd4016925e821310ac5be88f9243e43ec33e82ad074a4bd417d899102121bfc38f8703036e3982381c7030e0d0b5e6c284fd0a0214c43078f1d1c6a47a476c82b3124e0b5c8174e358ce2183c4818ddd10fa36ce65a88fe9b0b18bc338860f058a3e2c70286710c1e240c6ee8cb512c9242e247926292130a0c177460f8c1e18bc3388907a0064a0464049038aa23f6a480c55122a123fe48486cb1215183e69b85510a623c7430748fd8d9624fa243c8ff11fa240c4808487120d25963d789790da2259269bc671199134b64d489b919ca26b2676c63d11e9320669b8d2c9837306c6c28c808c1f36cc3074c81990233b471a4ddd85024bea6d9d0330c7a36cc6fa460f8c1e2bc447d460f8c1e23f269bc63d1a6d373617782ed050609c431585da9b0b18f460d4d378c6e3912696ce410c723a3a676c193032218f462e4c818c7a3eca383cc811a6e36146768ddd1b9a0c9c3834c1b983634b40c9819118a534b663b819d1a5940ce6a792eb1b313ece69b8c81033a361269ec60f15e132d67d4936295e336f468a81731be921f67d98af110fa34f2307c63d25cd17360cf8cb48543183c2e682a11c7940c661e863925cd40be1c083aaa027345461a81791b79401e0cc819b18ad3fce69c81a3190536ce6de81911add34ae6958db30322359a7ebce3b1fae375a7f7ca5314b6293c0d28a688df304cc37c4455890200b422a90729ec33d8461481751b553d860bb8f609fcb3b3c18e4f9f9a3205fc61d4b7b9ce62dec7ec4bd79fca375a047c08f018920fe7cf883f02ea2f5a47ec8ff093a23f2712ce2518993f9660f817f1a013f7e0c08daa9fb337d4736818318693f5e0c18c1e9c3b0dd41d542a1854238727e8cfcd136d3f3e0bd8d889f9b1b2c4dc46f9864e1be27e5c14f228532160248c849f6f01ec7db4fc580ea01c42884fbb888616dc7dbc0770a213ece5788d289f63452c87a85109f5b0a0c7eb4ca1994237d27d4cfcd19c205d45f14f9f907e33625facbf502fe336a7cdc997071e26e27c8c99703662b327c5c07b22b53de649e89150692246a7b0c18317f505f6605817d1b113d4e5f7817f19a53d2611489269e8f34e46f6819f1b1134ae0ca81991a55183e30785cc997732ec0cd8e249e770e1c1ca8ad69e7305fc6184f11827a3c4279acef5257e0ea2799c273050a176a0f4c1e91b7139ce6fc8c3b030639ca78fc4651ccd3c7633e90889e373d840554e7b9bf239cc0c08d189cef19f49874e5d8ba2424a667c5cf275d2ece6678bb319e1333e990818303022f8a5d9cbb31815259e3178966987b37e46e181731a3126466678c3c92d737bc4c88d3a92cf259c4b54e4f88761082717c60508fd38960bf8bd0812302440654e179c2e285270dc3bd1f6d385e4fe84ed1401382e58e849d161935566aa8e7a93130ed44c44e098c560b026eac45b092d023e015808f238d35c631590349aab39741928d7089432aec2508aae85130a2492b4d4d953e2a6454b84871525332e1f38034974f3e6458f473b8e764c345d34c0784f60b9a5efc039007a00dc5ef40dd81ba301a642c04d1c3530f661e8ccb026633a25aecd4d16ba2d825e2c5b119091c0e3818cf081bb03745e24c07978a038406c8c0697a700e401d803717a532161628f790a252ea625084a315fd27ae6428d551a7527a65d489eb0b2a27a26e4c43b1fdd35560d18dee989f313c10b821f1c2d351e6a38e4f1ac20c9c7174d479b9235541918d469b930c941968e249b2b0c941968e2693230c941968dc891f3264447c4ba98b2e2ea26bfc5d3209935362cb91da9a37067c6bf4ca19bae18ec6fc4c7d8b6e16bc116938698c701246504ba581ba2e9247ccc7d11f2318c0d18d1a9a8b35145d2472381ba1c8a667c137199d35160708e769a3b08c471f4431842e087c70443f78076157c21883f6994301340258d44989f382c10c8e6080a7014c111807c8e0710ac69c8df90e06377a620cca70332315261fc04718bd206e257881a97e72fcc6ca81a31a392fce0d0819d1a992fa65e48be9033a2fca610c5d3049e091c9474b7d984230fa1a9c21f06a5279e3d789e696f718bc5bd8b7d16ad30f609c8137025e34ba493c04f124d30866108193032230f2610cccb033a31024c8c8f91322066c0cc8c4e93cf27c436889e6983b033c06d8ca08e0710d410f870297ff308431b8c1c978b2f1406b80df18392f165ff80db1ba910ae2158bc51e3526f625184a1137937ae6f58c80978b036c06a8bc49e37301c0678c808857035c06f80d1179d005e21580169e0f362c31b8d849de321ec29d4deb90ee37aa667c13d0262333a5d2d12d225232825bec59517492dee5be859716f538564cb83b7137532ee65d8e1518793b76114822f06393b5e46c86c111c12b165688ac51ee22b2275ec4430a25332666487af8d961eba3d0cb1f16d61e845a64e1f8c5e3af245dce1f11750b2e50a82cb14893af689e8a110d8a2dd2623cccf19d2065c6234ea3935e1b3c4dc4e9d8c5e335688c93ce99932d643688b74987f30fc66a819719912c5e24e8b169d2b42dc1674e7781a6320271fc6790b6d38d663881971a4d38a66bb81991d01) (ReplayFast.packedGroup 6 0x2ea458b446d8c4a11b247fd285176522be457852490e321c4605486790ce37d247ec9410d9224d2433cd1502fe30d2251c92b094624d2408cc4d17a205e463941cf8056073c408446d889e454c23684808f5f3eac898473b81f24432396c3ab07520a1c18e471f8d96234a35cc0d91839183e9f683a88c0f2e2c2268b9e803b05fc00e457588960102250cf9b11f50cc624e892c83832fd40ba817317b106de804807c80a7014c19880f9036e128404386710382451c0a780f9021e021c1628f1b24b64be42e88523090e4c4c99744a1836e0cc40a786710e5906de029833101f219c40db808722820b140e0c52b02d506de0298331029e450c3388053066203e40a781b70a6e14c46e4910b0a6e18a407c887b24fa05aa0dbc3310ce207042958fdb029e19e475e84bd0cfa1aec3038575036e1ac438f41b780a648943388331029e19e43178ebd245206dc47f8c80836f1ebc0db873b09423552303c331029e19c40e0852b00a63bd418b860e83830cc425e862f0ce2014c91284e50cf219f435d8607088616dc76d876b18fa089c0e08ced1575181e35d86b90662014c07c86070e7f44fca0a471f96f62592303c331097a014c07c814f0c5e043c18b857502d605b493e9313073e181a1fdc38b071e285a198c62f0ce20cc439f83fa890f181444643fb8c5e19c4198805307f6450433c86e286630cc402983fb010e46ac64043318e3e121c295805307f619c4317867902da219c640833121d23ec2433c52b02da33ac2a8900519020cc447e8b5d1cf51c7e029886707f5121e3388c370ce2014c162914107f719c431784870e7e1aec029871f07f614ac298816d253e24221fdc0530e3e121c8a9867d0ce2458424083fb0cf210fc4809225058a3e2c2898ff12016055429b929f12061ebc4f38965036e1cec7ee896b033235da1fdc43f200a0fec7e28ef720152f1621f848093d32fb40cb8bce920719f4102471f890e19c4317871f0e7f19e468e471f80a6121c3388903244a3fc435d8fd10e7e1c7c47e4487890e014c6f286710a16014c24393351992400c96284c491ff46ec5e2471f99763f72243c8ff0aa219c4029848706ea2ecc35888fc890f23fc029852b253e1544298862f0ce24894272867912121c7c80185af090e1cfc5ae8c60890f18bc2d7848713d227ae7cf8df88e3f18bc47e8fd11fba32ec39f8deb08863b6c38f49098cf2402c806902300e619f43158251238d21de73c8877198523fe338862f0cf2457466490e5178a3202433d14101d6320239fc9eb0c6e37aa38fc63d17ad07066a38d4c82130efc39f40538d761c7c0e0814f0aa214c429581090ce2014c89c872d890207a625e93dc80a7050c47c8d2700a63fc447f4053828623e431786791a3a393c0a780530a22044421f8ff1216a00a424089e9015207a47478909090a331a029c8f90cf2053c7f884fd097a40142408d7f13d203ac029867d0702242463a88670fa61cb263acdbf18ea12146dc472d8e5a19146ca8d769a4f18bc33c8c811a3b110c7dd85b7045a4962686c6790cfa35c20e0c6bb0ce21c7c2988d0d227215440848ff11e3a0702686c1090e3e120421f85511a3a349c3388d0c9a4f1204300900308fe11442034d1d9fe213fc686ccb511f9326e2299086907f20fc74f4c079fe23a8a38fc71f180d1eae33387aa8e3f1aec38f4c719a2a18f4680471f82123fc431786790cfa19c4844915d200a18bc8ae8fdb0f5e279c39d871e98bb18141494c379fe233225d2cba51a8917362e68d2718e2068c6d745cd986e173462e4c37834206746b04b17962e2c1a610cc9b1b2606746a5486790ca1b2c4334abb9c161b2c58741c191f23f420dbc7af157618bc0db410982121ac40e089078ce223f20e0c1c1120e04240be86711f6e3f1435c80ab011602c4126862f0a32437464082852601301e338850a8383241c2a881c097ff356c657819d1b4d128631b84a11aee3a041928e60920f19c408486b1120e23f24e5c2b31db123f647e893c920f272c27e85510a620424317867117fe05f497d9291050a09cc8fe8d1d00524b8433889cb0a5614c42a8850109fa2ffc08486b10c5e241c97d91eb01d644e4948828500a6459c98086790d7a0df447c8f9b13d21f4c7328d5f1b5a0d1472683250e592ffe0848f1d0d6205f489c8c1b1fa1272e08486b11a6d183e3588cc882fb3d840be8de6885705dc0b98d0c821313943388109029e10ac307850b0a2214ac29885510cf2110c21f81431bba04540888317005215d47ba887d17fd24264e586cb1391183e21586710c1e13f431781090cf23b6c6ee85510a6214ac0a184e51212400c6034909885619c430784fd0c5e042433c8edb1bba1544298852b028613944848c0797fe241c4b386bb0e3d241e3818637120d2ffe24389e9120d242633c84bd0aea4b1c603822918421aec81749079bf21c1e3838dc28e3f34ac6f78d3b033e3c1a383c1751875183e21586710c1d1c0e6fa86ff9b7a05d461a460f8c5e2f1414186ad199110ae3178671120e04240a7862f0ce232042218511097a110c33c85b7045a19e435d85af234e41d42e9902e85af2ffc31c8c36836f1b4470341098c5e19c430781091f6e3f1470286710212142c2a885311f8a3edc307862f1bba36cc0db8ed91fd2242415541b78a161544298852b1f8a))) (q (q (ReplayFast.packedGroup 6 0x151c8c14eb3964210445b645f1871608ec04f85f11d6527ee580809f140d0e16890838514a5220e79d8a53071e29aa40ac81511060e544fd4f2982e63132511ca2316f13c963628b0c9e3b28543628a128a3f147c58d4f07895e12b45914e9f94b62cb41a48a949d2b27e40818a069d0702bc11c80b09d032d744f54dd79bae36640ba8c1e9ccb377c9a08d069cc3341c6ef817f184d394617586429bd332d41ba8fdc980318541224ae18d82290a540c033083d297e52f8a9906922d2a511c39514d9184e5a486cb16950d7e208835e88ff17dc23f448b8c2610443cf87ef0916466479440b38d42184c059481595020e4451147338d8a2b8231aca9918022c922f2c23b264e1ccc3e58eb710290e9e2f2823b02c2374c225809f0c69093e22583a70716093a600c1a51695223e1c5888e8a3f1b1458e424f8c9e147a0ffc24f03fd2ede58081a5152108d61db8aa2816710442ab84af1f3a2edc6f787d1016608d43f78c01058d147e32a86571bd2147a722c6bf1695390656c8e398d7e2b5271ac6bf161938965908e238d7e2c7270cc6bf1489383617a81f71f5d382e3608b3a9c0f387c5b84e058d822d225dac5550cd62ed2700c4af08223e746cb87d10fde1a247b84def889a3c9417a4deb8b2e17aa1b8c2f306e137a6351939e9ba712bc8c34dc98c1e1ac26c5c6890d163942600c1f51e5107060e08c0099e702c476984750bee022c23c496b92d637ca5dec2511779338e671817702f633ca671cce30302362a6d6cb5726f22d52215cdad085637a26bec14f1b912f165e2814f0a25301610d8e9497bb0e3c2f086670d552efe70c8b5492bb2efc4ae8c0502e62f72600cce9180205e46be4ca181d609f491742d794ea32840ba82d68df3034c37c40bf9e2e02fa312c62516a937362e885d50c8510c68da8f58843b10c410e8e0d042a38e2692c5d10baa114c9804d239992348a5edc07f23211d7e32082ec8937189458d849b1615087610e875e96bb2d745af90df16dd271e01c803717b5067e0cf8cb91aca06746d8419f9a4a31cc0cf8c5e937b26f44e34c8f991e091c8e148e5843623926e2c1cd276136fe0cd81a11b1136e624a92708f7748443dd4db397e60f526d7c1930322315a461c3251185369e4c289b90712265a6c7c0f90069361669a8ff327150d4e1a98d7688f711ec2364d838c161e426bfd3bd0a49276675792b2931f263c4ec4d7192fa220c4884a55a7d229541c78a808a9f01d42a749d99542426c4f7498f95420edc4c749cf9c4637e24c7c3c3134123064e7898f13b1015e01b805711810d4e0a083529ac3065c65441ff83fe0b026afc5d30581356e69c8df3099637da1c2d121070a27e26a6c6c914cd351e12f8dc499771ac466a853d0a9632ec6a38d4d1ec6059489d8677135e2cd454d812b26bd35365ac8935072e28326a3c53d1a8e32ea682cb59126a0e545304cbb8a9614f465d8d0486cf0d9c4034d0596b62b344d783bd1cc634145068b5b227608ec6a68f7d1aab19dc54d4d4d877a3e0441887950ce62d4a65dcb59276e2b321acc3591975352e41d893f142e0e4453543fb9a960fec500839715ad352e492890f071a24fa6a3c7d90a8134162a08d0507a9092612480349a8b03e49e04cf9889a3fec3ed497b8bf23d2a491c92312f5125e31084971ff131b66a28b6e98cb3d4c69c4c4995a605845a44c4396de2a841a48a66979738946414869931621a44cb4bc7983233ec0bf8dce93cf343c6d8817918550a6e62189e705360a7c5e349e793ce2f2a621cc4302f2312414d829f18c93126636829d1b1d310e6218cf9053a3122491c92312b125e64bc86cd0d8e25f24bcc9790d8625ea491c929034a248a6a2d0db16551eee3dd8b6e9a77187c95c4d3782aa3db2692c1a1034634a268fcd25137131a668f8c69032e35f2696cd2d1e8d34d669a8199032e32e269acd650336317a696cd2d033206446d84d2d9a5206546b24d2b884e10b47414515829e10fc25e85149a4f110c3254d258d9a26da52cca9306922962691c06f16e1125e93884969a3b1b0c4dd4d1385ba0b7c03e4ced85c20b8c03e4ceb8ba217543244cdd8d8626e2663cd2d134932ee1ab807c8b4316848d94c9d8bce1a7a407c0b7101d326614f91d6990f021443e4c7f80564c7a63ec2f303121c4438a8eb7104641024e3c9bf0936271a63bc6d112790aae7f482aa98eb47ec5ad4c6f8772422a5f9c2a9056a176a5eccbf317b1319e36889b6906720cc9f08d2298c31b245534c5b98b631fc69a819d1b05316e62d8c6f032e349262dc1930322316a629c44f1fd100760b9801c988b0dcc1ec475f8432087c3af8f0f1c0130de07d910c86d30da45ab400981b6002260ec1731fbd30561db8cdc97eb1a849be44f5827e13d2151c08d054522fe10788be8863086c21842978d320a5a3c4c22d0f11114622893a890eb012c43a47c781c21f1a5eccc9d18a6067c633406b9ba601ac629819918ed2ea670d8aa6971708f449948b7a83222dc1dc8ad896f70e8c0424b17927a1b144a04abb9a2636dc0bc8c3086470c941918d4893cf0a7460a4303988a32641818c86818f16e42d78073044e45cc063496b9e72344a4b2c5cf0ba60afa0dbc0ef036d2426484896519e205dc6704965921206047e749099a16379c0b98daa920304f40988d568c4b) (ReplayFast.packedGroup 6 0xe8c16582388c53187c2fc93c0859734ec664423982e60e8c89d41738472368c16581730c5243947ef86b31d050b2e6d1823902e60e847be8f611b4605cc1d08629047219f487d8fcf05ce0d740de8e6519c6310c16592e69f9f17d430f8d0526ed3d866d18f19a2b21eea6d1cda30c5205cc89d86bb06f9368e11c83af05160a0489d8cdb99b63322682c61f0bee448c3244629847218a430081730d5e0e847f892ba99b7187c32446299992336c0de8629227619f41ae854b1a0a338c7254d1b81f2306a314ccdb037a08e40b99175234a44ec7f4861f0cfa43a41ae8bd9250a18a47b08ce314b2368c5124bd98c924ae42fb92ba977f26bc63389b484732f6411c817319921eec87290fb0cfa0b9c1ae81bd260e2efc6eb4c55999e0a3472e8f1903dd02462ed8849012108e60de8c5517b219f41ae8239108b35fc98342399a3605cc5ec8c5521f621142fa8238908b06f45ec88450bf20ebc0be48459a3605cc5ec8c5521f608e67e7884504713f3e68d91d517b206f443e4f55819621164228fd49d033dbc89d4d7f930a26dc1a4898a9ab314f47aa85409a3706f45ec8cb498d306f465a4c55a2b244ea0c9cc69032631e40ce8d2e8327064c0c88c54977f2efc62182cb8da20b2a5eccbd91f9e2f647b781bd17b22ecc77a807100ee05cc68d837b177a3e6a68dc1bd17b244ec30f8bb31dea01c407c91d502e60f2c446903b0bf2352c9788fe897b305cc5ec8cdb0f7606f480186791a363bd48ee91a500f2356479b8fb29ab30dd49c487bb037a400c33c8d1b1dda19f477a85b100e201dc8d285370d5a152c8058ce30b9e40d45df8e369a3716bc7404cdb97b2332260dc0950a4605aa5ecd15902e60ebc2fc913b0c3e4dac29187e3075e17e40b9913b0c3e49f49b5852302d603ec1ba8377037a21244eccd851fd11bbe68a8185186910ae92683448513066443941739afe0e944ec86b30dde276460d8d7f051206f474183a50162479c66d92fb02e601cc03a8ebf0b72503c21549d999921bbe60d89d917b2306c6bf83a5051206f44848e830bee489c37749d99afe0a244ec41959ab2065468d8d309fdb00ac0118029049a2f0a6bfc60f21c235fa7edc161135935fe60d8d7f227633247ed867b17b214ec7d88ff89fd3347c4d74fdf837a24226bfc60f051235fc89d860f051235fc7578c1b19923f6e2fc861f10724c0260dc60f051206f40be499f935e06f4633899e981f306c4cfcb6f16762d5462484eb133d0a266078289074a3f3e3588cc8981f0a241d2816d18fe06f47b78fcf01f23bd48d289a102d201dc04981eb2276187c9e08ee90be6152c6074fcf9ede148c47f8bb3257644ec2fb8f9b1f93187c2ed4289837a0a2407c8eed234a268430790e1110633240b480931f924e92144c60f05124384664428982da06f43078bb30a463dbc89d861f1e660a246124e4d9c921a347264fc98a962d5c7dd8e491ce53eee31f864124f9392634586891c913ece7f88fb29f6f34840cb8c6a9b4706cc05b8c82832b06640ca8d209ab337846ac81911b453956344868d1ca908e6065823901913e2e7c58df693cb192c8af8648937b26f44f24dd1995635640ce8da29b2739a473684851961336632481cf8c9618742da417382e6073c0bb818119b105ce6e88cfd02e6364a7d9d00320a13bf69b68587271d075e015802f03ae02aa761c459221d277e0398077239d268607c8dfe8c5318a429c8fb0930327944d089df130217c44df47e38a7619ec29f44978fc6113c761849697b3187c310853e8b9b2f6431e85cc920b05b45ab89050d1a37025c9c54b20622e4a20ecefd08393ec614280eb2602326c7994faf8396080215cc2b91091340e4b28f5080d33afc0344cdb99b6340a7d5cd9d14ad3e261288f889b5b192c324843d0c3a10723ddc7bb1b5913ce34684f29f3f092c82f4e0796ea29ac1a48aa49a470af44194cd7a27a28447034cc99992348c5aa4c09a36a335a0bfc17f181107ee107829d117e07ec39587469f37174c7e44f8b82ea30e27becff11d053db66a590d6981f2c1c5308a0d181e2d427b4c58b27b10fde10c83f69b2b3da473143239b2a0c8c6ab4f179e2e477a7b0cd071bbe06047254f179c9638ec6588c291933086c64c46f98df236826a3d1610701338e5ab8ce314c1336e66d8181262d34260a081391a112ff66a38a6097ab2f545fe4e9184f20a2c2ed4e8798523d846d54d7b9c96341c0bd8da09a333a3468a84b51d09337e68c8e91096a3a1a37ccd2918e6366437c8d90944b289c5128a4499af091c78b82908c03180c30092ba97f310cc2138e8a97e34cfc6ae4be18d1e4dca0bfc17f17c205d466f417f82fe05cc5fc4bd597e22f540ba8cd697e305fc0b98bf0839f073c6bd4f17a1a23c5415e4e4781d60ad49804ce799ce391a715c049008e315a6a3c387159933a602580471925300e6018d471ba1336e66d817719d1339e6558d590df238aa0e7c17b19cd072e0e581ce9bb3089478b4ce386922a6a215cce30855189656a83491505126e24d86249b3b2c341a48a908dd710cc3754a5994b22c72681cd9d1a0605cc6ec487581a621d27b0c1791a15226603988989eb311d4263479d841e1e727a5c0ed17793d1e0bc8d169e1b4c947864f3b9fe22c4279cc6cd1679365e10f920e85eb113417a8d970fa2)) (q (ReplayFast.packedGroup 6 0x93412449d180e640ea4cec99d13a12436486892913462bd2818cf9b05812cb635f8b2ca037504c51150099dba0b927fdc6a51c8d089611292e29fe7349c24d4b9b9c162e6a688c4ab212234443da85c3206d3f86029893a9fbf1a9456f43c1934e260c4c589b313560f044dd4ce5969e33945884fdb81ee465c18d4efb8bf23bea7e7d32527624bd418c4a35946a289c0d28a449f63058c33382f307121aac02088170b964332276c4ed12793e8e308901a9f2f25047b0c93b0d8a24f25dbcac3176e2c32770c915121e508c49b47f7a20e08dc3fb4633873e45b431949c180e608a477046339d7e44dc88145e5849e18cc2f249bf93821b144df4a798f221dcc50f921714f13d5608e8aa49e8f0474551435184363e8c1a84efd925a24c41e08938831f063c5884ec982c63b22747c15b236d3a061df8aa69c934d6448749199222427c48c499d933a2782473c34911cd15de0f18576930f0164724447da5a211f228dc15b0a351e661da90b88913056c4c34021888e008424e878f0f32122273fc5d30bae190a4f7cfd11369093e0b0824e9387270c4f74e7193762ee64da86c1137119669ac83d6821318542088109023a07dc32c8bb88337066c6a947a18f422cfa468c8d11f2539566538c95064e3162726c29b1fb6265a276c92509da246a4f5c93f13d625024a6c7db0f2a2532376c5f90dda235c9894bd997b226a2724c97f072e26e2723c9bb1b8b3e5c4db449f893e207a6c5c3c514893606125837e9afb39546c58e7e9ab739247268e709a8b207c682c7931ed5268e0ad89a299df0ef40b742ab9db2039c1554c8794720efc54a4c67965a040c53440bf81624bec03980be939b0f0c55240bfa46a02bc05882bd005602fa4e1c9c3093a2732607d2fb050a391a5ecc9b709d226aa5eac34307a52f1e47d83c312352e4e4dc839513092dee1e18a2696b318f44da4adf933e2502559cb31165e1d7e3608b2a874f2c4458786c116150e2e1c583a6802704c4009462784621d7a0ffc62703fd09be1378dc4818f492c06340e181c22b7a009c199002513be06a84ee86ab10a41aa4897876a225a47fc8ff1211041e21481068ee70ef43b9486d8cd621b24f5c6bf127927664ab896907e225124dec8fd12750036216800c933f24ec360893e930308b418c42d58c7a0b522f2c38b0bc9241630086ae8fc701b439f87e3120a138433e850e920b3c2448448f181f637fa39fc06d02e61cfc3f1861f11e2241498a837f037e02248d58e96920b1cfc3f1861f120a03ac85285f7244e46ac33d8fb0920b1f8c33d806d0fc61cfc33e8f6f0c3e3e6c95c8cf307f60b146f18b57159a2a6c4d78b59141a197484c48f182e601b4478861f0cfa2f64942888905c2449c23348f18c3e268418f888917b109f613e9192907f009403181108e7f01b439f817c8fc701b4740473f80da20fc5d980f90fc61cfc29b88f122b22762478d023011a40a40b4483f80da1aec3f1c6b1227501b60de806c8be3121455d449b8c3e279219ed069098107068c789e481234e3c77e924526d901b6036817303820cf45bd80911e1232d2048c1c11fe2024214dc15b02b22b2a048c17303820e7c036809113ba0a6c24d433d83823fc478c867b0679126e4cb89af12fe26942f889ac867b05cc0e0839f1e3201b4048833d06263c2424d8fcf1bba02c44ee82c5181e267a24dc6ad260e174424d8d7d0a4a3bc224dd1591e1221f44ee890518ce260219ec1c100da02448019159196a377405882c50a9e13045c941c19fd20704784829b80da34b435d8f188383024403681c109c232d46438fe883833c640368091075619f40b990fb0536326c3f1849b067a04a4095831d00ee01c49928029249e3b7c0e0883e8fc743ec664861f0bee176c12b8f5489370eac7f48cc911f2187c2fb8cee85373c640368091075619f487d849b067a04a4095807700e24c94014924f016220fc06181c18d762f5414d81c11b02257224dc06d01223fa443e910919690cb6675938e857f123c31092710c9101b60368f190a6a14e43f1406d82e63c6424d8f1900da0cb48f982be865b05cc78c832d09370e7c7f8816d0a6e400c8ac86790b5e126c5ae8e8e865b3c640368173021a2b9c15fccc90122387433c806d075603e460d861f26d60afc7f485f3012238746c2900d26ea402a15fc5372216276211ac23515a901b66a28f190cf205cc15f839f0d5a400c7f8915902da18042d785371fba27ac33e886700da18dc4de42bf9e32024415f92bb1a0a332215fc09107560ddc0b98d451e3219e47ee8cc91fd219f433d850f1b0a0afc4238e772076402c901920d0a6e212458a8f370be646bc91e8edd25ea1d54924807913d613042178c65178e06641968d5b1566100c7f042bf8c3e19f433c8ecf057e3b74806853710922c5447842bf8c92192c15f856b0eda40ec03a85b49e333c6489d4da38a960da26a2c09120f638747f892b30d5a17d43dd85370936219a3aac63f0ea926f655083b51379336e2f98f028ad315a432546298a9e40c21d1c5d70ba63512145c175183108e661c8f471b8102460b983a301220a041458cdb04710b2e19c83d2812306f40b983a3199205cc1d1839d04720b2c14182711b46187c16d862902e60e8c7848fe9012221f2314c0f90c51368e65a8cc90c3e3bbc0b642cb82e6) (q (ReplayFast.packedGroup 6 0x740dd80ab004a008c0288ed300aa214c08792230ce21c7a02ac6bb009d0146013801d0156439445d404f803a21e2013c025004605a4027801d00aa009c4e489dd1de21ab2013c01d015622ea00ec17f00ca01840128023004e019c42f801d1836400c2a9804d107e101c78d8850803b217c0bf873f00ca21040318061004a008c027805116da217488190e5021e3b4c00e485f82fe0194012802302d2154c42ec841009a20fc65a8ff123d5214e4208025004632d4428816882ff229c05588ca803b2df40bf801d09962f9a39fc04f00ca014439f887c90a321040278051109b32d45d983751b091cfe67b8527116502ae03088e901550b5e670819d19a502ae426884100c601840128023009e014416b81690e7e006c055885b1b0a0dd45d98111109f13fc2a942d785ae21e2426c04f00a221f442d473f85ae234c46c42d785ae018c420806103760144338873e85af19e446c88410a5614bc2988851114e218c42f885d10a621840b082d7109a380461e88650cee213a453c52b0a6214bc33c88a690a314ac298852f0cf219f446d88a7109f2144431885f10ba213c7068860914f018403181b9004600940b58b6d118a22cc20888a691b3456446c48cb9dae232a61ec24705b6188c7f348e19e7a467a46dc3cb11b51c7e46c871f119522ee45d88ca90f704cc43d48dba842236c9c948d391c21afc4694bd78c4640c25e9c0b7077e39525e5c3390631084e1098fa68bfb17f49c04b6d80aa013c0288c5a965b38d45884af5965a2cc2579c6cd15ad2b8e49e834912292a763668ad495031b345514a7994ba2a5c1a48b3c9473220c51c893e9497187c7744a399106206c1c489249037220c48a46a782c612bc17b83b510361a9c8dc49eda5d2100a4f4cb6114c60d2454e49d3837a1f8a4e4d1590cf6271633a87ba938726d41da8ad2937f19ec8894991926a25ae03686b089f313e402945758bda15d2466c0fb20f121ee10883271f411b9e21981410dcd162e025902c8b07053c82544918b0612448aa443d887a3da42c58a8090e70a346678e5d191d210e2fc8fec8fe335846ab47cd856a187c176475780623eca39ec5f51ea11cce43e837525e11c1e3398b6c8c130f5c46b82c08ae3399c9bf8e6c80bf13ec2a9401b80be1a4c2a9857100be19c433a86930dfe19dc2d3884301d21ccc00d814b098218242a146ff8bee113c3108ff9244e3ccc8d54609835a45d42fb8453212a14a4292924702ae4974018803322d24d6438393eb1b0e18241eb86ff07811cce2b880e911d11c1e31f8f328dff1bfc1508a4924d228ea37fcaa7152622b451345718ce24e0c2fb93310cea150a032c06300c206e202fc67700be192c6e6847f01d617dc23c86430c46019413e85710e0e1bfc1708b470d3605443f846ffa51a1bfc27f8407005a48fa13ec0eb04f91c1e32585f70c86188c6e6847f08f21c1c0548281005a4a3437f84ff22891c1e02f864b1b9a11fc0758ee50631019602f864b1b9a11fc07585f708f2019c01380650ae2101c27f8ee50d350196031806500ce328202fc64b1b9a11fc2fb84790aa6142427f85070e0e019401392f31942017a383c64b0aa614242838ced1b9a11fc2fb847909fe03ac5a382290ae2101c01691aa8dff1a6c98d85528d1738541e183b515b1194e4e481a5138918a64f681a513a518069138ed2854b058c25782a5089a1f3439e451f877e37ea16bc38f1d8e08ec329836f1e7e431210ed0631cd6032a0f8c23f03ee1d5a093c3451a45031e56a86c515b101368ac84ff09ee3fc43998a390d62049c1cf900322b213fc02686ad0c061ac47f886011d0602c488a862923ce153c5b78e650d1630f2026ca390d62049c1cf86ad0c06174c2e8900322b213f428084ff09ee15142a880c70a4a32d425e810f10e60e04018802f004a00a435d81f10a8604f498386ff009a21ec20f91630d021c1c31b8c42809b21cc37f848309262334439804d182d04f619c835c809b109c0269307027a087403e80c304160a647e180e11bad0876073854f1bae0b5c10e8eaa818f28e43588127073e1ab430185d31fe2400c8ac84fd0a0213fc27b8ae706ea3bd443389bf0a5214ac0b3925f19a200cc4b581f1009a109c5e9851f20463dd406280c705322f5c8f3821d1322038228fcd851796270c242851e937f14043588127073e3bd47f890031e6e497a093ca390d5a180c2e88ff12006456427e850109fe13dc09385290a4a14ac959916924be1544573840505461ccc43989bf15a6284c5b989b527322c6a4dfc9bf143226ec590809f093a27a24dfc60b0d8a28544db879115a91cce5858f2514f1049e27b86ad0c061ac47f8900322b2140427f816d0e6645d46ee80af01624454014854f024e320443e89b48e6728e427b86ad0c063fc48ac8733137e292c5858a7980a62c42525c16d013e292c5a48053169d292e5fd816102b6265a4dfca1300a62862399c6ad0c06456427f8f1d0d6a28e47f8915909fe26fc5b7860b14f22bd439949bf947213dc8ac86c5136a2b4c59d8b491892292a399c9bf16161ad46c1873294f3278453c8af28e671ccc5714af582da027c5fd91f10d8a268a314cddd1d0602c488a862895c307c401580ae94973ab41de93389473456427b8fe122b213fc7cb4a35948e2b8452586c11491093651a8a388493) (ReplayFast.packedGroup 6 0x24bc1f881dd08163a120eec07500f64ba405541d986163bd20e7c28120be1fa498e862319e506361dc844d02c63ae432a864f0cae4652051c6210bee39447fc409d85b6091c9d540418a2e01044a0816d13460272020c941039e0104040855b014618c40c641cf8082020428b824b24f2073c29f418d9662288c0c641cf8082020412592791662156c53f90e50036288c5bc85e70d56205c3e581cf09124c4453841cf8bce1aac4108713103a1eb42568103097213942a981ad0312056c7fd41c98036073c74b418d96f2327459040ffa22e47842a9404181022cc4536804101462dcc2ef84ad12822de41ca905707d21a7c93a8b2081473fc4040404181023fc450c804114da028c40a82e727720ebc71d40a3922625dc4be8d7112324a6c174404181023fc453680a3166212b404080ff15f62bf42ef818d0392181449493e90206411c82b804110420fa4226871308fa2bb20e4cafd095a1a84501909f03ba20742c88ad10d02384c547418d8a2e243207fca6d1662020407f8b790bce07240c6840f15bd063625681d912a2040c823839520ae208402083e90e2611140c68f31012e45ba0ecc44d27ce01020e4cb790bce03fc5368b3103b2055c12081c9143909060ab85e703b60e4c84f8041103e20742268fb90e9e2e3c4428b8d0d020c220eccb3116f2179c07f8a6d0ab629fc87981d90d5620743a7824103b6090c184cab105e240744a8424394da2cc45bc85e703b21a7a120c5e703b21a7c50e41d9872628620e4d3111e7e20840e44119a1e64bbc0ab8383008103fe5368b3101fe046456084ad0d42384c3e789f5219225f208cc6a1166212b453680ff0102046484f881d1c262a9a08cc1190bba433c25686a113fe0724709881c8393411c48c40ffa74e0202051c9bb06ca145c0b68163013b02044a08ff114aa12c2040cb3116220fc425680810146145c04e89290cde24349a687a8813b2c441f8844b095a1724051866d049603fc3e887cf1e7e3ee43d68821100a020c25d83051f8e02744be40ff9d762c4204ec3a10c063ffa040c59d014602742af80ff0f5202045bf8949010712b4337408181fe1ea43c7859d013a157c05181d90aba00ec17985c904b219b42258b31095a43bc33788a5039212dc23480db060a10dc42586e50de202040508083252503fe59880a301fe04063e58eba81ff3adc3e58b7f129241c42e58100813b17a42e5809d0f9603fc5bf8949020312b49b740ff8b7a2cc204ec5e90482090c2e080a305e6167433687dd0e221d34397856719ea20141f783ed12b223b40b0838713aa0c34184810101fe087c369809d0db117a605185e9095a2c044ac816120e21dc479f8f208bd317a405187dd0e5e20144ac91871f0641c2397c74d05e62dfc4a48387203917a60518eb720e225240518eb720e216f44ac45c99282028c5888b311d8228622cecb1116620fc425680a30f7a1f943d8866f1281096e0fc872f106907768ab909e814729bc05185c8839312b41f888a5027612da051c5450bd229dc1f8844b1126225475d886f207a16f43e887cf043210dc3c987ad08d243bc45280db02761b9402e87250fae07240518f8f17ea3e542ce41c98392096c0ee45c994f629dc2e48a6e90db4ba4881804d10d6052c3ab810e90d7013426048639e4a2c4239cc04d0aa5198e60d92e48c773fc4580426584ca45645954633a64a4b72132d0e504c911be12592ff22da27040f742b5856a0f5a132c26520062ca208cc44f023109962ef8b251fe22c04225863304ca281c4978a5b013e26a427487d11f721e4c2f5863b08dd09965808a07125e296c04f839103b626a4132873909d1198633086630cbe29ca274c15b1e41074e338886315ae2b54435867d200613244cb8a83124a04740e9886522b22b4c36889910a5605b414d8d2883a72494567899708c62b1c25584e9176225d4565886d0b1e14ac8b481d3037a3e44204942a90c71a9443c852b10c521e6565886b0cfa21e44cb811d150521e64358feb0f9e1edc3e887ef15aa21e42648f5d0d1219e4562487995aa2bcc43c853110c521e62988af890d721e44358ac913922b5a43cc86310d714bc5644865828642242604863953a2b32430c15b12e1217e02691168c5b26dc1de8ad4818318b4060485da18e14742258b0090b722dc7da89ba84931b0c4d7401d803a0922376c01d0dd9214e00e8dd486b300741ac4851803a344a420c01d19d920fe00e88ae836f00740db4803803a4b223e9c01d1995178e00e85e28e7f0074435471f803a494224bc01d2819116e00e8be488a300745e143ff803a1f4a0ddc01d243105fe00e8f64815700745dd40a9803a2d1a03ec01d15c9019e00e880280cb007422d4063803a266a030c01d11dd015600e8f04806b007401a404f803a01f2012c04f073a187c33e85f70c92190c118802501da0b945de83cb21f619c493c867924ce49ac8408fe5058d0096012804f073a42a430f85f70c86110c3248231224619f433892490d7619e42da8d47090215b48a38846804b154c027867b19360092028c67100d9013e013867b0d760dec1be86790ce243a433e8093262646ac8d485f7092e00747e7932507fe4bd4210831b08a2363a012c61f0bee176c9b58025004f187c74b402586e6095c0548d4680471bfc24b401d90b6009c027806300c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae415f8db91a56209c6eb80dd0dc618f402b8f8e83d3053c0f44147842e086c0a380111bad09b671983231aca0c9c7294125824a003c615817526ce37b2100c28b1b9d0496091817d024a183c1c085d30d5a4afa09ad02b0052039c11780c3254643cc3074125824605f400782fb062e0c4c9838135028e085c0928f090275051e6e38175182504ee5f781751a7104d67848d2c825f110c56d412581ea0c94099834d1185048e9b3800e817730640bc8cfa801f003c65a80b900b603940dc92e902a608e490681230a4a02ea091c12f196902ee65a80e50372054c11c81bd202610cc77292e50d1a003c05c805b0a8a03d409a815b017619d459940bb801e32d40de85450172016c07a80e50372054c11c901308663b94972868d026a056c5a5405b99a605e45f7400f996a03940dc8cb5037a04b465a81451a5233845fd800f01e604ec091870f0f92054c11c815125ca0614743805b0176049209dccb502a608e40a28d2900f204be26484cb0e522aea05dc0770436085c6cc80bb1b19016e2a2805b09e504960968cb5028a34a46708bfb001e03cc0a98239006e3e842198dbc817709ec961932522b24fba007c0fd012e05e409d800e817303948f1400f81fa025c65a800f24a608e2007c17901fa025c65a80b9001e051c6948125099202ea092c17901fa025c65a80b9001e051c69480f302a2061474383210ff6363440880cf022e202438590fd1b8608cc809908108661a1c2a381348177139407e80971022045c09284cb01762aec2419053104a131c2409013096a11945804125825e05e407e8097196a02e40a881851d0e0c843fd8d8d1022033c02386fd0df6049411c901308664b748b282152615049607e8097196a061474381790072404c77280ed261e4c2c34c82d126ca370a05cc179012e03f49728cb5001e04948f18d29064e3644408811706424ba492a81b9037a054c11c82010dfa02e2100c179064e36440678047022e0c8404b80fd00721c249438809106e0fb2092c09701fa4b9409c8cb5030a3a1c007881100fe033c0238117064205e401c807500e603b4136930b2026151416882011b221be414e911308c2132437e81250dd208e421384db1575080607e809702f20614743800f06420b4480981391022033c0238117007202e437e86fb0dd21c141f99135084e370c69482391576136c77340b9812e404c408807f019e02e49108299157608041eb80330b250fce09c80cf008e045c1908179012e03f401c87090dd21c14404842707db0fdc6e1426d812e03f4634400f81fa025c408826d012e03f44f38117064206147438cb502f205440dc8097196a03b444c930b20260bec188829f1b1a085412f800f27f509b604b80fd13ce045c4088cb525ca09b4076930b202618f464c426d81fa025c65a817925ca0c948f18d28822f025c07e826d1022033c08b426d81fa025c0bc813b996a0394190925503723b940a292e51a520c9c1928d9113ce0aec463411781fa025c65a8c69022e154411c411781fa025c0bc832118d21514408807f008e32d41f9840f024a34a4809811700ba4c2a092c0fd012e32d4974813b02f200e40a28147024a4b74972803120264c2c10d8be107da1bac6e186f1096612d441284032292118c1368d8c881f32d4408832113ce067c1e191130a5a404c26f852f1b6e121459043f389920c8408e91131a51045e07e80971022011c06d81851d0e32d40bc803901da4b7477281bd025a05140a992e50a8a34a40cf823908661a341a787c5023a045a1a7c211042e36446c682ad04f64e5208bc047007247647c9876502060d3a02ec09701fa05e44088117033e10cc06d812f0072012402e8d9107e6103c19a92e504361b9c3468ff4881f05e402e8d91012e03f431e82c9196a061474381bd0a8a036c079812f00722a84168864b237a3e841fbcabb09923b9a1f9c09701fa05e465a81851d0e06f42a29255025e00e40248321023a0b443e286870d1a420497242d1996a086c10a92e5229e363202ec09701fa033c65a812f053a083c01c8049037a15142a89013047218f4219805d05a21e9c04f81d4841b08a46a08259044635241178d570502357417f82311aee01dc1f98cd3027235bc21a820d01aa47d462f43f381f20c640874147828e01cc77243ef8ad644ba1f6c13b007210cc9fc43db87b610941f9427582aa0d6428941cd839a09d48974393845a15b493d9148866312f490043098aa21432158ccdd1375087e76e82ee836306f46f689af01ee06c410f8a9b023a19d459a421f935e2fac8ba8d3483630c2407b81bd1aca01244d789351bda0cc404b8037036206bc73c821f1f9646948a3869309660c5c73a80431c520fdc708421fa452394c0d880f90d0e39f4219821f23ba0bec18b8f11042e384210fce7d035e06c434384b3097e3e4c10d8211043e085c71e8e331c520ac47084331812e472c731430b825e00e4024842927c90c266d889af126a0c240de895d01ee37b40c8817517d50c260de89af22ea0c245ca8934861303dca0088f885d3477c4088e8703422fec0c28ce084870764120862f15bd090648381d983b224b41988b17127a111c6cd852f126215f433c893883bb06f42a541d98d5a19c447e86b10ce217ec19881dd0cea13fc26085530296150c4ee92e903b23eca0eec93708c6) (ReplayFast.packedGroup 6 0x17945a28b25135a1b747568eb708d506465618b05204a2692063c17500ae1ac41cf8ff1242e14ac0638a0515862c446c189a4818f1ac41cf80571fe207048019169081214ac90b80c7141e28045038a1912fe0fc41de86c51cea064450a40c78d620e7c02b81750d5a149c7f881c1200645a4204852b0bea0e0c06381910cee071c5988b65154e0fc43458e74838f182c0e381f103aa2b3c0ec899683e326ac59b81d99c364d720eac23b09561e444d88bb51315071e0ea8ac6818f031c0e38b3116ca2ddc5a093c31079071e30581d5038e1e444d841d58f2226a20e3c60b013e1b74362846b0c5a22d20e0c1b5242e3fc43568057009a071c0ba85f5200607040ea86750cf619fc2d78b5d10c6027c61d41d583823fc4358839f00ae05d41c18e4d03aa26945618b0516060764588853126b62bfc85e860d0fe90766305902483ab05d4358839f00ae39340e08ff1009a05b490b81c7013e2fea0e3c0b101d2154a0e0c17500ae1ac41c1839f1fe2485c5028a01141625fc0e08a091ba61f547c0907d1ffa27f433e8a188383485c29786830cea385a0dac6b1073e015c8b4804d1f660686974855282eb1ab42fa893b00ae1ab42ee86b107060e7c7f89217200605d4495890f126e24940ec823b0a62250430581a10cee246a0d0c5551e461dbc1228529126505d635685f51ec2015c7f8892b128214c40ec40578d5a17d40d0893500ae05d20d0c6b100da015e02b86b1073e23aa0c8c67707a5015e35685f500ae19dc33e87ba80af1ab42fa86b100ae19c40368dba82eb31dc49d40578d5a17d44de86ad0bea1eec3588057073e05d44c7868b18c105d6358839f02ea4cd463f92171fe24aec0de86ad0bea1eec0c886750b9e3f7407c81690ce602342a0857f10a5015e358839f1fe2485c02b41918d5a17d43dd86b1073e3fc490b81dd00af24d40de817518ea4aec02b41758d6206f40ba867d0ce219ec03688fb126a34b4844854a82eb1ab42fa89dd138a14f20a3c695246504f619c831a827703243108826826b17b42258ec8809705440254131877e07c2010c60d004104967228b4c80d3485c03441239bd22eca06bc49501ad04860018810802b393400a411f8cc21c9a089c0d911c902462ec809081eb113c23d40dfa472070206ec6a11bdd036e1c38c7c81af039c48540c58a061414027405783623f72025c1530e6100f6191826c8027417c6794011800636ac0d08cb0801f17cc9388d9e801735740bb8d38800745d400793670016003c7848d2917f636240be801105f60c5c1898d8d1b4200f4001804b1bae097c0098db1057622a41908dbd042e035c0988049006e483c21980571b81012e1578ed8800700f4005800f02fa00441898da1062e363410b82fb1b123c246948bfb1b7a012c0018dc100ae36640738223055e030c903802b0d02047a02bc21701ae04c4024803704be483c0098427086a36c46db8dc30576136421e404b801636f401e800f02fa00441898da1062e363410b82fb17f6362406b8f091a5204c4024803706420c946d882bb009600ac01781c5018601c407381111bae12cc12f80571002370439284bd0fda36d2025c00b1b7a36245fd8037023e413c6eb8dc314ea097c21a91d2807b002c007817d00220c4c6d083171b1a0bec5fd8d891e1234a409880491b220c9c01e8dc11b7a012c2118427085a36dc6da84d907c248ac0f4404b842e035c01b920e807b34a46c88327042e2fec6c480d7026201240018dbd038e085c219825b0ab20a6476c8d9880072fec6c480d71a52120c001804a8023002c5fd8d8901ae05f40078f091a5200dc01e802d005240ac08781131b4201e40a784b31b82004406d8f091a5204c40248dbd0a921bac1aa84c9083636da008c211042e086c6c88d8d0022366201ec00b17f6362406b800f1e1234a401b803d2056043c0898da100e2053c25980c50186370406d8211043636441578d9881b736f402bc54906aa012e2498db6807b05f40058d89001e3c246de804b1b8215242a989af007a34b2025c00b1b7a00c45fd8d8901ae003c26a9117096612f46da842d08ca012c6db83db0f021e8c2a681d5094a36642418f74809710ec904400b801e0494091817d1e1204ec005814d06261df48158029027a1a5c34a84bf026a19dc14a867301ba082c91d8f8b0966012c8ff82010a96015c1aa404b8cea01b48f3852d0189002e091800b02fa049401ec06d0d7619d42a0853d091e1492005c123024a012c2e8800b0d76154c29284d50a85002e29684930246012c983800f1e1204ec09987030a6214a424180490a8a0494100842701ea132c7c5812101b605d40c880df185a06d401e872100161c146eb8c3b01ce0acc31340dba60e05f4605803701b621c497681470e1904860a785d30b9e10fc25e93b31ded03d6091800f1e1204ec09980f5024a0ec4090815b1665048621389db13ae048438587830ece105c1ee83df20921e52100cdf302ea30c2025c1250d76048c983804b0aa6048c38181251396375c10d800f1e1204ec09980dd09aa150c35685250c7a1754675821d05320aec16982010e8e0c9c24c8aa102b219dc1e3928a8097048c983817d024a012c29882b9188a2122025c1230aa6120c2a28123024a003c1a086770d021a0c1a182010276012c108813303d21c0c2478493092a)) (q (ReplayFast.packedGroup 6 0x4426084bf029648b48c2817f25ba1494019916901ca3bd418a82051a060732008c2d10d3616b433a86710a8619dc88985a322aa169c8ac801b0d0e02ec008800119d649842928fe5062a499c5eb803d054228aa008cb012312151407f82b900220eb4920852324ce1d544d488f5066e041c1d789e326b2321c0214107a74a07cc3b08d4b1a1639bc6ae830b1cd1004658083d31472183c7368e67020e398c23289a90022490461442b99f3647a40768bbd069e26a205dc2d10d36169c00d91890b5a19d433885430cee444c2d19159017603fc1cf83ad2482148c93382b91e961d521d6cf63257e19641d7439f9472183c86b434f87a628e4307838a85733e6c15c83a913c63e2410381cd807a0a8451340bb85a219c433b8675000233ac7cd91130d36168c2a192610a4a3f9418a9267007a0a8440c8a26808b26c44dc89a90fd62692006c68b1315000633a82d10d36444c2d192dd02963f9418d85a7063a07343aa804518c609ec9d8802f070603b400d863f214a04b48c486870002163c2a2862f22b20eac9068c1b07020ec405d800d11f614a4497834f171625cc4b08fa3128d0d3e4b6894910de258a006c39f001a34644a58e88801b0d3c6628bd1189a003465f434f869e35ac0ce8db6869f121449640bb98361514331901302422aec5fc80d5090a3e3c10880bb069d0e7e47d901302422aec24289a68717398c6ae81a319610d3619c83d6867b0edc49242d18aa60cf407682d0867b3b942a9432380ce4c6c94682c6820f342c7378d5d1cd2435c08342d3809230fa0a6c553029a1a5496e864a85a31a5432542bf9b52369469084ef18d50aee4a08efd12250ae69d28f6c852b02c423b860085173a1c91f890884eb24cc1458295126a0abc7f882750a8219d44bc42af8dfe4e3214ac9330516425c1fe90591d5e4e0c942925b00e60722145cff112662b7c13ac5350ce209d429588fb0a6e3abc229828b0bee425c8ac861f149642141fc927d0e7e1ebc1d68169074603ec19e92f0851709d4338828b0a6a416447d852b0a6e0abc26087bf19a2327c14a42af851614d482c88fb0a6e3abc8d291d5097e414c14ac67d055d0a2e29a90590a5624d4757862f00a6130477a826b0cf24d144b389ce84eb19c429585351d5e09d425f84c5058a496c5e242758a6a41641458eaf0cfa143c47d852b0a6e0ff48298295058a09d428a831b055e09b68ac826c855f247c4a7895b12d219e4940811d12de4fcc6b642958a6a4164757867d0a1e14ac49a88fb0982042c14a891f12b62dbc4b4867925020474275896f27e635d214ac5f70c3e00949e0428b8a563fc46f8426d875600941d742698d9e24ea0f2c6cd1279007683f81e5003a042c26041e58c0a0a3c14981e5014e116a12dc68d2121008e2fb8022849f1b0c49a421d8bf23f5469d854284032fcc17341c78c76031e8dd846300ae031c0d686b1038e080495d8f7d04d245645ac8af08403031c0d686b1038e080410e84c1009a26bc2a68866843b080435881c700ae25fc4c290271351080606381ad04021ac40e381f1035a26bc2a687028403031c0d686b1038e015c8d282010a9626ba100c0c7035a07c20e3c0c7036606b423180572006071c95d8f7d04d22bc431e915916aa284c5338b5f0aa63b040268b2a838f071c06381b3035a015c1008fa9024606647a992250aa613045068a61204e2c9a100c1c7018e06cc0d68057200607c45068a6116a2027c76081db164e08045a1815b1826430c5fd42018d5a17d402b9003132227740b28ef515ba01dc53e889a83e3015c42f8552838f015c1d2417597da30cc2658c2e818f118c02b9003018e025c04f8a0f02ea071c0de92e903e247842058d3f037a281c0f8c0570d6221b430741d99b3218f46de41c782ea031c23181c700ae09ac04f8097200606f4974840b0aa2456496f88f51426281c0eac63d1a31071e02b81b584d621ac0de4175818e027c02b8175036a1ac41c19361038e475477691a51a72377c6fb83250d1a27f433b8a14838f071c35685f5018e027c8018a0f1426075450a85970d8a37e49408a1883ab130427f84f9141a1b2450c41c7818e027c0da805723ba3a5467841b580ae031c04f8097000632d48ea887d12fd05d602b8dc8818f118c02b9159018e05d40da41c180ae043c3ab8114836b302c134863d1be905d688a92df183e18f461a40c788c6015c80180c700ae400c5338a1303b62d7a063c0c7222a49540f98c12818f302c5708dc680af031c0ba80570d5a17d43588383073e3fc490b900316162d7c5098ad303822d242958b73136a06d4756879116561dbc2e18d0483832b4c509824f03822dcc30b8b1b0a5a2b4c59d8cef136907062aa86710cfa14bc5b78aa1167626d432f8896818f1ac41cf8ff10382071c0ea80c703a62b62063d2171fe21ac41cf805702ea070406381c703aa07645928a0716620e2c2978b2283b3485c7f886b1073e0e0c0ba81c1018e071c0ea81d9169e19f490b8ff10d620e7c1c181750382031c0e381d503b2282c04f9003168a1b742358eb704762a6472687de83b3223c9a48a190faa19f47c089fd20fa25fa0eacb110cfa19c45db41c7a006485c7f886b1073e0e0c0ba81c1018e182c0c881c71402282c812897e838f393404f81c7158e2b3c565889f26121f2c23541c7813e) (ReplayFast.packedGroup 6 0x70a031c00b19a6018c6a78f6306f2317c6ae80f11a72041c5f7828d0a66333c0c2939d039903c66698f6318be05946ae8bf1122a0c1460d8d41039a0f2c950809992821ac44cf400b813235747b1801d1a72018c7768d571dea01c41bc8c5f002e245448d800b05fe2b8c8a08d410ce6333c2d480f0813343848698677002e27aa031cd4f18be3d8c031801d020a34e419c89010131018e7b1831f03be1aec031813d242e005c1eb92a115bd041690b8f63003a005c005893f0dda1aec7ef40f19aba353c5f7828d03062f6c8c08d48802f35746a78f6303fe2fbc1078d39035e2fc462f8017228201c494b8ef521c203c409f89011ae60ce434b930e81e3026437686bb19ae213c66a4099867203c46ab401784b22fc46a78f6306f2181410a828f0ffa355c480809907ae005c078c25905f6041204ccbf11ec61ff46ab821b1202085422982591aba034c1bc836505324bbc95082cf0e8a1dd400b82fb180a0e6c3438a110131005e5f88f630ffa2404069801701e1085635e92ac841f029492e810719a507ee7b18d5d22ea2fbc0fd81ff830a060c669801d1a7107ee6ae8f631a9e45d45f7826106f2243c62e93a503f324ec49582430a52128c6b741f39ec635740f98d4f00fe45d45f78261121e036698991a910e6274462a407f9aba353c47d8f6302ce0d9462f8d8501b2071403f41f391f63d8c0f98d85014a03b477281c283e73d8c6b280e72076402c9778537178e25020e1cd571aba070c66941c59aba09741308d41038a2fba0e6c91323020a8a0e2cf6324b601c428b92bb04ea450c6ae925d00e623ec0428d85038a072e6a58ebf03e507167b183790636241435d834d12821e2c4cf41af9ec6353c6ae817704c22fbc95d8d6f24b601c4039807524ba34e412e8d4118be0b4c5f883970ffa450c48086b320b207b478182551a920a7452388d50f1607fc3e385b31aed05de7b1816706ca353c62f8d5d00fe34e40bb890f035e25fa0bbcd5d18be353c1b28f6302ce01fc69c82d302ee072c487407f81a6029491f8cd317de061403f8bdb0142352437b877b07320bec18291ad1a8105de7b181671aba355c0bb80a5247e334c18d8bef0602061448a41779a72243c6ab8f6318be353c0698d5d17e2060c5f7925b257601d40398071252e3bd482c82fb063207b478181c5235235240fd86bb020a0a742bc81771809072e5f887fd1a8200ec10a8d6f0c7a4744219842d1ae6451c6b441778d0e1a142da84d51aee1a3c6b9410586420d047798d490eca1d2445f40f18ffa355c77a91a51e5a01e403b8d73202a07bc78781c51a9207ec14e8579180a1a1c34785b51aed005e3fe8d5704360bec77a91a51e5a01dc6b99015096607bc78781c51a920a7445f87470e561f0c0fc834909ea35ba005c6050016092c14992a71aba005c69c8c5f1a9e23ec69a80f119a604dc08281cd05f6072c6ab40f191f6092c3028d390ffa1cec48092ad0d7a097c1e38913053a02dc6a4892d1d86088200bcd391a5221f40bb88fa8017181469c801717e2002c0788d28802f181469c8d5d11f634d443e816d01e2334c09b81cd002e355c19a82cc81e303e44d088dc802f05b422993350c0a35746a78c5f04b235241078bdb053a22fc3918bef12261d1c3a18545014e37fc4d090cf048e4e4477193970e0215040788cd32462107418384c9007235ac6ab8875084a005c1158d691aee19d474d42cd859a3bac1e741cb8c0a23ec43e8d391a6a317c6a783790526029c15c82d5039637647678f0f08ea16841ae42d591f621f469c8d3506f2353c62f82591a92083c14e87231226151470490cf0582097c29f42b9878e0cd448982a3853a352212fc6051a72096478a8d49041e0a7439189130a8a4e5c3578fdf0ed104166ae80fd17e218140e68d571a9e04dc12c891520ba097c1b283990eee1de43808749020a22fc0788d49090e0cd46ec425f81fa2fc448a813d0d760f4a0e6c0fd068e070e180831b1229041e6a78c5f01a60b4c01c8d5d04b203a48a68d5702720c0410d9255020e4714907887505320c847d78d48820f108c38f8d73086635ba06ccd5d04b2353c62f80d3014a334c6b2829f01b203a48a68d5702720c0410d82cf0e8e1d8c7798321007a072c92a941a81b3317c6a78d65053e35745f78ccf030a434448940a5829603e4135801d014a312c083931302d24b740468d4f051a03643fe8d56820f052c8b8801d014a35749fa8d4f18962fbc1308d6518be0a7c4fb91b520521abc1fd40d9803a359462f829f18962fbc05282d51ab9029600e80a518962fba052c14b25ba353c06c826b062e350412f83131aae085c0dc8d6f01ca029415c82ce803b09ac07c814b25ba353c00e8d5d06260c5c3fc8375039a355c3b08d4117de0a8c14c825f1ade1ae405293fa803b052c96e8d4f070600745f782611ade18f40dc81bd24aa03942a881070ffa0ce4146912705a2284a00ec14b25ba09ac90081c324ba49042a8801c85ab086c62f80d304c20b3c0528d6e8573317c14c829f1aca07340838d5c839b0dd483d81bd02ff14ac1ea41079aae317c0678d6f0436098416a80a58e8a1bc43a5803718be0b4c05286e71ad20cc46b940ff837a154426340bb965a2c3a040c05714ad010e0408b8080230b4434d85ab0b5a168c33a85a7003619dc33891130a86))) (q (q (ReplayFast.packedGroup 6 0x3c1c6fe87cf0f5a12dc3388bd880d30e0c18d8b9280c7447c8f682b30bf20fd201bd2dd037201a401b80491fe2400c063854f19022c2a024c03700d24ba492a92dd19d6192c7cd8785200616d2023c0b7148900e601c80b714921afc523403996421afc58f4037a5ba06e403480e1016a4ba492a81bb0092036c66b8ceb234200e402380631c3e00dc32581bd0a8a154468b8e8d020e390c11c8185043639bc8de83af1d164ae47f185f9092236b42938f36808f335c723868d14d22dd45bb8b0d013e3a9c50a881725724d64749861d022a1e5a01cc063008e391c70f80cd037a15142a88be3186a307c61c8107007210cc10d9021016e3e3a072cb211c462c7a031ccd719d6039406681bd035a468480f8e471c3e1514346814114d2049c5ba8b0d013e3a9c6268ca3102e05e40898062824f05043468bc1179e2f2401c8103043610cc46841159b162dda089cb7707860d4206dc0e51952309c66b8ceb2342341c72d92e51f36192c0c28e4b1c6e0ebc4f193ab25724d64729861d053e001c9a38a368093038403492e9037a049c72392e9037a049c8ea826b01fa038403481b924aa06ec05a92dd022a0ec409b8cd719d61494694812519ae3e6c70f81ad0092288c5368b7901b6062456c871106fe1f2c1d791b71fc62c82024c0491b32368409981bd035a36f45fd90e7006e1c442a881891b8210cc089413782b6335c6758525024b04945a7412790be070208ac26b23aa06e4072819e81c34ba40de80e11fe215440e090030982102c05a80c716024b64034867d1f5503860de85310a5e14ac2a88069037203949749255037602d496e81ad01c20454093815702da3cdc94f8ae70cfa164c09b8d7f1c0e297c74f90c70faa1c5409c813f070631546a5413f8312040c3468a4f1116297209cca6918ce0e540c441379aae396472d8ca91cbe12142658b1281c306f42a880e10981049e972867d1afe297c094815b1b7a366402d823881c306f4297852b0aa201a49749255016a4b7413580e11f3608741d78d4b06fe00546d540e181c238fc64040e196de19e435d85b7257e0ea44418d5a8183031c58540698ce206e407292e924aa06ec05a92dd0cee494c070826b23aa043c01780690cea19cc10281c11e6a03041eb4069805e419c1e980691c76049c3398204824f049c6e88ce680d3220c034838481c3494c33b81b901ca4ba492a81bb016a4b7409c813707a60f5c09f82990d62419c4668d4b1c96271c71d8e2b1a12086c7378e6d0866038209fc251051a333c299939c826f1ac409b82e9119a0e2c6a59061110504e696e80b525d206f492a81b90376039433b925302720ea41d7824b0d3604fc33a8673278a17fc148857b01820f5c0a340c187520ebc12580e51812030416089e30a8617542924147854228d209fcfe3002104e634d867322b2400c9e24137972639c43178f16820f050409c8d1680bb4e0494f8802803b39c451a805d016e0072082c5cf1abd017673890c11469016e090805d033a016a02ecbfb19c2017469440b5a4aa0d8c33b80b481eb03d420140f1803a2c6a06cc3c516e5034616882970c95033e0398224816b49541ad40a582da14a493340a19a0233ec14e8c4c81331b04536407f954a2de44dc8b3f0c1649a2031c717034d007658f86c11641005e3148ad080173d8c005801712aa07ea00bc00b1ec6005c8149282802f3594005917517de3d8c6ae8d4f01b2098400b8cd3030a23ec1bd902920c6244c29b83c51221005e7b1800b22ea2fbc6ae80a51a72060c0f9400b8016005c03f9061035d005e7b1800b1aba00740528d391b0a23ec0c18016803b002c6698f631aba07cc0c2801797de4184942400b98be0b4c7b181651aba0de4005801719a600e400e928517de033c0c281c301424fdc69c81371836018c05a82e70796026205ac7550be635dc6b78f03086a15341098d4880c7306c6ae888d0402235c09e86af1a950076005801719a63d8c6ae801d1a724b740769255037a05446ab81c306360c040ff8bef050a45046928f3317e61f340828f6f0036406a00ec00b002e334c7b1837918be05945f880d1026e23ec60d80a104fe2fcc4898063003902866698d5d1a820c7c1828914803b070c47d82591ec6041448990f517de02d40508d6f0de6007447b92f4803b334c01c813d066a051c6a48d77086a162a00bc00b1ec60de40b38d5d003a34e400b81ff17de4a1407582851a4a2fcc078810581d6083417640f19112350401d92851e6603ac62f82d30c5e25ec3aa861d1ade3c6c6bb91470b0a08646b991331ad5005e62f8f63003a34e4068800b05a6059460d801711f63d8c00e8d5d01e208bc3fe8eed17964aac87086750ce21a5c65d814d15bd03c612c801d1a7203441bc83651aae03c417d8467073222243bc8bef0dea4ffa078c9151dea0bfc03b80711a8209fc5f982ed1226018e4bd80b71259005e7b1801d1a7235749428bef121e098c6a082290ffa355c48081cb02ca306c00b928517de00dc1bc82fb0d760f5c031814f0b6235cc3aa835280c70ab46a48211250a2fbc01b801d1a72145c8a1827500c60bbc027873d084624fc78886cd1f4d018e16f81f8802f4a145f7803706f20c841e382e7264a1d5477a8d6f1aee0bec21a8d968017005c0058d4f038a05da005cd4f18be002c03180170572) (ReplayFast.packedGroup 6 0xd433a8fcb00cb154c031c671026d00d60ae84d5006a051c0ae814f01b642a41628ebd1b9a44ec30f90e91df60b9201ac15f028e05740a780db09aa07a40bb837b006a00ac7dd8fcb275a13f40bc804e806b051c0ae84d503d2057c01a857701b605dc1bd80632152053435d831903be346c3aa8fcb03d2489407c814f09fa46ac0b58851090214a41eb879b0d0227ac7398e470176305c5d3813f26e100d606d817706f6135407c80350306117403286bb0a85060e06d817706f613540f4814f0eaa4eb40bc84f107cd05e606d82df05c63f3c0f68bca82ef135407c85d904ae09545de8e7f00ea3f1407e8587084214a489f415f81b642a41be837f177a03ac0be86bb13d505762a9854b0fc624d20a3c1470cfa036c18d8119177a19c49874147863e0c6c06d90a9028e4c4c1bd9029264a0b942eb8e7f04de01d42b1918f0ada0d84110868302ba1314967415d8aa644ea0a3c14702ba154c33a84c11b45057626a81478636036c0a3814d86721a5c92441478aa604da09fc6bf142a0e5c9784139801604e435f8f47167904e67aa8b3e826f06f465d412783da4aaa089d0a92275041e15d891a820308cc4c040fd821612f43e940db845e1eca05ed2552101025e4a0833d1235008e33a86711975006605e89b500d200148ac8dc4800b001433a89aa800b01a400280bd136a19cc4d98611003226b42578023134e3e7420887d105ea1fbc4d78f710b1e0382011c4c9017a26d43398023134a04e400c89ad017a26d403480050ce626cc2578fa51e7e20bc3ca87d10fde1f3c35086c3135e041c07086771362163c4c58665101a0ca484e4069937600fe01f852f135619c44db8019135a14c44d38e0100d100fe00281dd135d001601f89b9000a26bc7f486c30ce226ea002c9b909ca001427b84ff0a0213f44d58e4701b6025c4d240dd90824ae204bc019135a12bc7f587cf0f6e133404b8531134d036e05e89b50c3e00644d680051d2e3d6c4208851046225fc4c182e50a6217bc11b80eb134e129c30d89b10aaa037205ec62f007e39c405e8671136d02f601f8fcc815321b40de4019803219c400c852b177e006429589af22b204fa04bc41100d319e44d9401980320116738803f824e3fc44d2401982723fec0029159137200644d389bb007e12fc33a86770ce621944d59053131626cc20886c3135e0b446b58e59064e0c94464403f89fe092200cc5291a3a26ba002c1411372000401f8005135a14dc68e40059352000402289ab09ce006400281411372025c4d286c3137640f436a89b0808b00fc000814113721b0c29c89ba807f00640028001012e26944d489a7007e1b544d881a90dbe26b429a89aa807f00040a082b0803300042a28141026d001600081411a3d00060a08001007e391a000c097134a26a400289b107e226bc0a089b90cce006433a89ab095600042c78975008a1ef427287e505a21ec4a0388fb01fa01a2000c9a9012e26944d780051362006400089a701c21394294903d135900063398675007e120c0008677078100fe04b89a5135200144d883f1135e050406d89b88003025c4d289a9000a26c40a089b900022614458897f26b20062000c097134a26a400289b1028226e43338001134e111c00c935912fe23ec6a290008033025c4d289a9000a26c41f889af028226e406d8e70800326bc0a085311ce226bc298935912fe006416e82df015219dc00085528033001404b81411372192c2c7803f008900164d78005135a00640a0852b1c8d006633a8005135a14ac4d581410225001604b89a5028226e44d48005003202f485583830202369c12581198d760dea080c14113720064002907707d2036a05ec097134a26a40808816803325fc0a089b9003200fe1cb88fa8033145c04b8141198d001604b89a5089605044dc85ed0d3a26a44dd80191306186405e899710b608fc002897f110e405c2398f42800b025c0a089b9017a265c00c8983134a17b442d803f130a39c40a080051c8d02f64dd8097134a05044dc89a90cce23ec05e864d13561afc33a89b6803326ec04b89a5089605044dc85ed13520a6447d81470232262c00c80bd930e2e4a00cc9a9095a025c4d28141137217b4333869d10b22154326857521561a7c4d5815702be057440f881d102e4cf44d380030fde0be41f586d700321bf43c680bd08262eb46608807083226cc27193a30656317a0a3c141094226a40a089b91376025c4d285ed2156207440f86670aea112c256869d132e051c4d986810ce621a20a3c5570c220d9c3f940b582a202d20a0c097024e269209bcea31369025e7f88137012e26bc09fc6711a3d04de4dd8137136a025c4d786c3027345644dc4137980e025e4d48ff11372199c09b89bb0272269c295852f01b626b44d583e91bfa1f3c3ea8f3f0f5a1c54410813f132e22ac4bf8097136a2f7447d40978036187c74b8481136e025c140933b11f6128400a816d183a062a09fc139134e3fc44dc89a9026e26ec29589ad1bfa1f3c3f0852f0cce04fc4da801b004a436433e89b717b235fc2c78690827f3fc409b89bb0ce23f4209cc1370a6226ea09bcff10d6a2ee400d8e46824f031c47d41139ce226e472381078b4e3ef415b80e107d2269c27284ff0ce626a44d9906d21623b32070c2d10d35036e4d486670a5614c429789ad134e)) (q (ReplayFast.packedGroup 6 0x2ea400640418082005408d411f8a6e010402b801514c229b48ac8d4c823705cc48a40c5823603145408019023e04c417b811b01b61b3463784d3030504c608d81e4823f046c3668eb0823719c406d40d387660bdc11f86e10eba0a9c795832f0666034c10d88e281b703141dd836505320f6436186a501b600642a2906f037a4f546f040dba7c60e0c33a8aa700322d04098870680df1b3c361806f16e5031e3b8811d02b206cc8be406f8ce201ba062c67d0a8a1a9433b913a81830e3c1dc823f1fed02a617983bd06d5010e2ab8611048901068ac80a90082005405480431fe203040638b0681833fc406386c9162102a68ac8015137a010e338804305f624f400a8172810719c40a64053829a2b4a021c687029a010a026c1471a5e31e40d18dda8087380c00a868705f605ca00acff100a61544029801524aa4ba402b86712656010c02691e1200614c48ac840b03e6020a04dcfc50aa5014e39c80528107255c1218b0080a73fc402b900300860054295855309ca14bc298805322b203144ab894513b2245c7c34043a2b2010a025c9990ca62632021c041029a19c400a40419fe2030200acff1009a026c02585170106005413280da802b012c00a80412006010a041c0830096013402b80150082145c80180a900873dbc02140a984ca296c1c38ac68107010449e892b0096013449790031f2a24da00ac383009a010402b804b0a2e400c00a83a104ca02a475d87d11f723b840418a0f03f2298a041c7cf0f5a1f443c9844b07e23dac04189f8815312b408f892b161a295c5028b090206076c0a0851b0fa21f3c7dc87ad0e9e4f1c2f540158706013404d804b0152005456140a98096015c04d804d01b612b428b90030152294c567892507e239349818f77010502a6025809b009a005628b80150151036e563892f02c202a60548140813701048ac81fa809b015c0264043829a2dbc5858f9516bd010602b804d1fe20104021892a8083010c4979003008624dc025900300ae0104021809b21ca245406d890e8137012c02b80050cd6155425686a11d7616f43e78f3f0ce619dc3d6882f0cb6386c452879505fa2992020c04116c9010e8ac805720063fc4343804b0086031c00c815b14ae2c0444e88a116122c2c33683910206076c42e87d10f9e1f5439b87150136046c0c4404380ae3fc402585172006031c0218a0516164394870860b07060642054cffd1f062172026c04d0152154a025c04b1fe224cc0638b0481531ac430781b50151012e8ac804b03fd02c69968e568103053c2a9404b9fe246ec040804b041e07c410081c70206031c58580570d620e9400c8213010a02c495d80af01162df4038852724c9084e00c80c7024605341e186771521083e7f8820e8097400c7f8820100ae4ba492a91e10816012c107c529041b083449d404b80ae071c05a803702a607cc339804a83e716e40f940819fe2015c48a80c701010836121892a8403015c02689dd098206d40f841ff9282031c79d41fb829a2dca0fcc09f020622f400c41f3a5b2337c0a6940a83bf2bd459741dd846649220e5c1cb039b2d3c3608b4c83972e8c7028ba0838b2b643608ad68387053463641c1a2aa192a0dfc2331fe61daa0ddc7ff1f06467a0d7cbaf11bd06a61de816306e1046e0ed87870e9e17ac187830d0b361664178811a8317408c001417982b640644b8414d829a05e4368818b1321066e97492550b6d062e0a6818b0336031c29882408337062c0a6862f018e3e5a0c5c14d00ae05340c58ff11255062e0a6818b1fe2218a0c5c179029a1b444c8818b1fe2403a0c5c14d200605e43628069029a1b444c8818b0336056c2268ff114ae281458483911bd61f743f387cb0ea619f4297919f0ae62a5a0cdc52b1fe22c120c5d1bb0299060e58e8537169505e60a6893d018e3fc4586414d8c5e335c664814d0d9605e42988b1c82f318bc6648cd70a5e00640a6862f19ae33240bc814d0d962cf40c18aa3023a18bc66b818b0cf22da20c5c44d095e178434e841106be1ee426841838c5e19f466b41798a56184a0a6c62f19ae05342978cc8829b18bc6648cd70a6218bc66b86790c5e332466b852b1fa205345ba41778d7e2a8a0afcf85083d057617b83b5095e171c85e84af279105365b585950f41051e6208197033504fe784917f108d04e642288fa820b188c323877f19b6041209bcde507a504661e28e8082272dec52440db83b616f2062c9430486257a032d3bb0639018e2a98da2806b00d40318553022500d601a8f9b0231018e03180350c96349c062814f027e01cc03286790935019601a864b018a053c7cd837f0b0603e403190a900ca02340b584d51d7a14a481192ef003204e49f14065806a192c69380c5029e04fc032806301b603ba089c0630225036e7cd837f010e12f40a7864b19d6135475e80db0a52425c09b81bf01fa17e482e413f809e125c4c041378b0e1cd206dc64b0a863cdc8b1832c818b00d47cd837b027a00d4325876d0636018c9244065806a349c031864b00ca0c6c26a924280cb053c26a851080c700d432586930cea019201ac035026e19d442780db027e0314031413f85be04fc73f837b006a19dc47b413f806a04dc0a681470216190431f85a7027e22341bd4137806a04dc0a6c37f0bae39fc2b1813f84de1a5418c4137828e) (q (ReplayFast.packedGroup 6 0x359c3448d6280a319f4028867115360b3433c813f01b2081c765864a81b319c406c413f80a2086433c867116a607dc09f421980a226bc33886bb16ae009433e867b1536047405183bf027f28f406cc33121d1028e6a184d7232e38c43468e2080a31aec33882cd027e009433e867904322a8c5b480d9014614dc58e810900a22912051c671142a062c2f7867916d2155c012867b0a762d2c1998a45014608dc5868feb18021f42199c67100a343a4028893c8433009433e86790cf61b3412f8219066643a41bd837d0a1e09149eb81f70a3e0062199c051045104fe338813f0d764184036832f83ca08a209fc6bb0ce20cc48304025804a19c433d813f064a4d64504413f8d7604fa194cb8303ee2aa209fc0250cfa19ec09f8a090cfa19c433d931306ba29e4729413f935628ec1df8a96804b19ec338832f064a187c33e8679152e2ce451d8237004a00641df813e804b19e433d8b39065e28ec11b81fb0bde1a741948b350cfa2a5c01280191606308c2988b12827f2cf454b8a7914ba0bc4473813f1efe163c1649237166d0cc60368934865f43ec0ab90e90706096419486710cf62cd40fd8b3d0cba14ac5998d33160609b419243298ce219ec79c867b03f50c5618a80348617000c1858cb4826704cc03a814b065215442894329865213fc0de432b9ade23cc6b44329826601d418441338aa247ba004cc4f1aba399c7368c291c9604cc004425d813e2bdc12e8c28864b053459d430f8a524834805852481bf12cc06f430d9e1236120aac44302aa013a185cf0910f90c1e1e9842f07ad04fe30a92b6802b005409f41c5802a0712072c01501c903c600a80f0860b00541d340bb802a02ea03fc01500fd0bfe00a881a85fb005451c42fb802a381a17cc01514690bde00a89ee85eb00547c642ef802a288a176c01515650b9e00a89ea85cb005456f42d5802a267a169c0151a950b3e00a8882859b005466442c5802a0fea160c015174d0aee00a86068573005439642b3802a37c2158c015205d0ab600a8e1c854f005474e42a3802a278a14fc015108d0a5e00a94128527005466b428f802a446213ac0151f31099600a876884c700541d54261802a285a12fc0151549095e00a8a8c84ab005455c4249802a2ad2122c015148d090e00a8aea848300545c24239802a2e4211ac01513e108ae00a8aee8453005449f4225802a2e5a10dc015173d086600a8b6a842b00545574213802a2eaa107c0151579083600a8a4c8403005456b41ff802a2e620fdc015167d07ce00a8b7883bf00545b841db802a0eba0e6c01514d5072e73e8e75096a343a0d7cf5f0701069600a81c515a5062e00a8b7482df005424088f5074d049e29583210cce12cc09380191d3218d2093c1270a622b5430f83cb21f643a4128867926b2055c1c1816f13c22e245ce8a1f17ee410c80b416f8eb6431c50d8a210fa2113424541278a5e2cf2092c125099212cc2a2850b0cce044c9b48383071229a47ed801909ce04740d74113932a044c093838f1241049e0938a8116ad049e2958531156e2ab47fb85c10d3d049655183b50031044e33384b31e32044c092823505ee2654490838f02de05643d28ab710521f6c2948aac824b037c33384ab022608d40928921071e35e2092c113046a42e42764113957e27cc3cc892281bf1afc9f180df0d9a14ac1b440df834a199c255814d154218d406f838d13fa262c44893590499037e3d5863481133e6c044908281b300547f44017802e264a05ec7331b090126641887d18e63c247944047a046418c1c0401d802a007433a8049039a1384297852d0a4e04947fd815b031607cc0d68e251d1e1f5438e8039034e0ec405e4039802a00e402340bd8a5a01240e6852f0cea062c65c8ffb017a1a0c08940bd8d06046200ec01500921384297852d0a4e39c466b80f1039628d400e815b09f63a3c02f87d103be1e7c1d880d9211e361431e93051945016e02d901280bf44442a9404983b6017c2a881cd09c214b429384c90a8a19d49ac81f905a607ec0b6929f24ba4ba492a81ff25de02f406f8049107607ac135812d196239b47258e6f1c1e271c06a868d0866085c3e240dfa5de4d6431190f9024e052c42880de83ff00540b692e904a24a7c9ac862320f60ebc21882c710a24fdc0a58683063a3f948c793b083f70054296805f0a4e14bc0e6867503f2071c7fd815b18e636f426e8db7090a03920fcd2670005017e0e684e10a5e14b4293805f0cea07cc00184d503ad07ce00a8ffb1b0a21f483d816d006a4bc41ca901a80bf0054297805f19ad07c6001887c83bf1f5438e93db034d073634180150a5e2de40ed86750a5a2c7c30b8527024a391c0ad89cd0d6e33e441688290ca212b47dc8f3d165e13a427b80bb039a4044523935916c6188c08f8a171eb60fa42c7856083b70054297867519ad075e9338552839b4f6c45641c7802a04920dac0150399064600a81de823f188c2fb8f0b1d2e120423c82df25b5028e2fb86210145015e66a801580ae0052020c6750a79005602086750082005408f81898ce214f2051cff90aca028a0c1c24705823b3c14889df03ae08120b0c13d21f1047e00a811f031205840c141898ce2060e7f8811f22b2083400a896a82c319d42a041478232044a0a0cbfd126904c64e18aa082373acc5a0400d8d16) (ReplayFast.packedGroup 6 0x78c08580611e9d05ee75492690e32170c470417181f6493c1a2415da34a154a05fc0bf0ce2006433b8146817f02fc09cc67100ad02fe09c867126b219dc0068251017e1e2c93c853e817f2d6c00c93d5037a25040c780bf181504e600c83c30272355435a8f1882731b0c363818b00321b0c1e1867704bd019e03384308257398c687817b1b6104a64fb83c51431035e06b82aa81433be405083011952389c14e8e36823f141c6938292821b390410041098296054c03c84c10952041e86b819081ff052c038862101fe004c74340ff820e0b240a98529029601e479b82af0952052c0a990d701fe2c047368f1f2685041e0a9852902963f547fc91151d0e3cdc2b490d701fe27ec61440db8c6600d206cc85109fa154a069c5d9279503268f28fd500ce34dc2a940c5a6b20a4a060c27b1b0102ce2d685ab0b4e006c42780ed177a49ac3aa922d0985029e34c82d081470f24004409798a236bc7db408f9d4a100408f827d090101f6173831505c901ee2a8803480d3274c02fc32f1269015632583ef0c91014e01f89308087010c0de805300aa13542a54055841e14f2029c369126a07c427081888087010c029820f0a82116429240538cea01b2021c055045224d498a86cd04d224bc4a0893d0a6a1b541368537126224dc49586df125900fe02984c9124a08a44a0803f122608fc02f890f0bde0b9c16a80db126a19dc33980430a52041a02fc25900a6250401f89130c32249411487c1105220c4750880b0d7e0b9c36086730cee24e448d81f701a500fe02982e500a600fc114892526b2243c02f823b0bde0b9c021c0531266250400d892b0ce63fac49c80430fa1017e4a08055849e08a201fc053128208a4127805305ca014c4a0892500aa006c49586770ce6025c49c85570c2214a449687db007e20b202ac2e700a7014c02a852b1269014e4998053126a0156114867103c9014e029822911f624943518009079a19c448d80551279014e11488fb124a244c11f83b900be24cc02989350a6224b40c686a90431014e029892480bf244c11489250a56031449a40558cba0572029c0c50451012e168869906ae141c03e864a807f4a547244025814e013a00bc3cb00130094338867d0096070c004801703410026298803f0cfa19c4012801700964d6402f82dd10a2002416f852b0aa626fc0a5816d04c60b144098e87033e23ea004d13903ae3dd41558553005a00ac22a85f30c8226fc0a5908108064ec413182c51d0e435c004404b8096015402f805280ab00fc33e862b0cf214c403a807b011e3432029c67d0ce205345508b6f0a5e219400b80250cf204c417b832500aa047481c8d630d1a354a025c0170cfa12fc29788650ce2053401286790096014c76d8055829a2a845b7813105ee0c9408e80d880a72dbc03d84410aa642040988d7c8097005c01f867d098212fc2978865004a14ac315867105be012c03c93d280970b7c16e935910a201540a5810d070a183c14a816d032a04e200bc67d002e14bc8448551004a14ac35a823500d1005e029803f004a19f4295862b0ce219e429785310146349c27e82ab0bba03044ce8017118202cc02540c180a6028c33e853100ea402c29790890aa234b2051c03f0a6244e433e852f2112154402f900d10a2053c65a8d2d11f5017e01f862b0ce219e4324849b0c96089c4b240538cfa14bc012852b0ce20534550832505ee2d240a680530d4e077a01fc67d0a6214bc33c8083007e1ad41098068807f028c33c85310ce200fc064805e807f028c01286710a5e00fc094812b10ca01dc92782a1049900fe08481970a6214bc33c86710a56009401f88f902e2082406041978a6214bc33c86710a56009401f81090146465c11a805f037e192a084c6b500d219c4051864b021219e4103852f222614c4888852b018104261199080814719e42978531014600fc33e86710a564e6c8898ecb1db20306060803d0445030651d8a9717a62c4a051c52b0cfa19c410786790a5e14c401f80a3018228b45148a31145e380451940c1841e00fc4c485310a5e19e4338867d0a56028c76c82350a1e050c5ca891281473b2c76c82c90212065c1dc80c103760ee405183291c65028e1dc86a7023a2e245c381f7014503060ff8aab018224720ffc3b9037702dc65c419795a2065c5438a89150a38045454197877e07dc6e58c95032e02dc0518ae8821306ec56882570486042411541bb847e0ee40dd8249042a0a9412a41bb837608940ff880f048106ee1dc820d023a028c0fb82bb0436058c0dd42398cfa2a8211bc52b041e05b211ac16d11f1086625785208427086459d420f8d76009209fc375006a3bd2064c0c900e63fca028cf9b05d639fa012c051004a19f433c86710a6204fc1078213046a053410c82f6846b0e0412585d70ba618cc324421380a219f4107813f0a62011c35a806911f2135c2a9420f8cf619f428780510a6204fc02382370ce21ad473b80691dca3612106c20f042608d41068109047108de09f867100a214c4012867d0cf219ec35a80470a1e01a42958b150446082411b851f17a607dc58c4237807a289a111ca9f15262a8c7008a9884332a845218b6702122c6a09fc0510a6219e4315825121f614ac09f808d20164b540398b15120504fe028852b162a094431586791e5e0b1c111890281b3))))) (q (q (q (ReplayFast.packedGroup 6 0x338c3668a8115aa1a9c00c4027819e29e40a680df05f604c40638fab004e023c4f485e7027235fa06fc11d00c214bc0858a5f0356037a085c11d0a56018206fc1f5029a04746bf8e9f05f60d947f782f30216297c29a8a7901be04946718009016e0ec40938112823b0bec9f186bf15460a5c78c8d7f029a3a7c178823d14be04740aa8a5885e30bec9f18297072a0b9a0fac6251fdd06ae0678134823b0bc417d81310d3a0f0c856882b10521d643db8f3d1bfa297c29380b714f2063c255811d1c2642747b984d116c22da40fa840d03561632000d1c90001036e06d80008193032400040ff81fe0002059c0b30001019e033800081b3036400040a7814e0002047c08f00010146028800080ab0154000431593a60002183c307000104fe09f80008097012c000407b80f60002093c127000105be317816e8113022400043058c5e4c120cdc62f033507060e08000820b0414000430199b20002068c0d1000109b6136800081e318bc07842ff8c5e0c1217ccfc900010bde304800085a30b4400040118022000201ac035000103860708000855f0abc00040dd81ba000209dc13b0001009e0138000801f003c000421d843a000210fc62f043d0bb631792de85d74eac00041c98392000204ec09d00010b9677d80008037006c00042e3865a0002170c83900010b7e31782f885bb2f5c00042db88fe000216cc62f05d90b5631782e4859b15a400042c99a06000215dc84300010ade3aa800085574e0c000409181220002152c9e500010a766ac8000852b1f8c00042939f120002147cf9b0001004e009800084fb10c40004269a71e000212dc78b00010966675800084af3d5c000425592f60002126c8410001092669d8000848b18bc26742438ac60002120c471000108fe15b80008477178c000423990ae000211ac8d7000108ce8528000845f425c000422b9d2e0002113cc25000108969ac800084471604000421b9b3e000210cc451000108568468000842743dc000420d9ea20002104cee9000107f60fe8000840f4a8400042018fb200020ffd279000107de317929083cb48e400041dfa33a00020eed18f0001075e7e0800083a73f8c00041cf9faa00020e1c741000106fe7df80008377204c00041ab8b3e00020d2c5a7000106862d280008333168c00041978c8200020cac63f0001063e3118000831b1884000418b8c3a00020c4c5f90001061e2fb8000830717cc000417b85c600020bcc2db000105de170800082c7192400041198c860002065c64b000102de2948a59144a35fc29583d70232058c05b80cb204632f205bc2fd016e183c65541638a4e29e46bf8a250a564f8c883882f0e3629641eb8119016e0bec0d78157035604740bb41558a523c62098c65d026104d609a8297041e4f8a09ac20f026904e60bc8f78826b05340008a7905f619a43268d9d0a2e215c2a140cf94f212bc6bf80cf02720a5c09a93e30f6a14c479e8f9d14b104e617d83951ef1033e067820f1e31031e10780c6826b29a412d8a4e826319a453440c7818e033e17d82ff07121892063c00907620bec6bf813503a501be70c824480d3398c6ae838b0332499c6f34005a53e07ba000c005000219c41664001800a19c4002852f064a00041078ad28003000400c81df000a1a9c11c406180d20b32008c0110aa5015e11780ce808b03ac0e7403f8d320772012c23302a9002e67281f2800b2dcc01f86b505ca0a3c00081df00322a840ad86bf16de018433a8e0b02f606b44274001800a00041664005800a077c0008612800b00042958292800301bc5a480010272002c0d78f630ce614942ea85d1000a14ac0b1832107ae3abc27f84c103b6154c9b3926b05b2060a005c13909fe13040028ef504d60202002c001041e015c00080051692083c0b18321030e2194005839d1426011401292b3030e058c0ef82e5060a027c5f7811d1735011600584ff09820c4c25f86730d3611042d992550aa5002e5a48001030e058c190800510ca083c022811d001501160c38b9b03bd00065698187167626d40ef80011692058c19081870a5604c40638b548003058c190898f030e00040ef83d305da0114432934b1735031e02980c71101061e5a4853503be2dcc361852716a9058e5a48aa102c614ac5aa81df0d9a19dc5b7406f80022caa030c0010ebe077a00bcea7088e127a000c1df00de077c5aa8001002e2dcc030818703122a84702823d182a34441c18ad309ca419c0ab93db02f501860308b3b002e2dcc0ef8a110cee24ec000801716e612ac0ef8a110cce062c5508a6705e242bc3398b668317077c0008aa1023a005c5b9806103162d54333818d2002284c1ce8fdb0015063655088171d2642b42948b1a8317062c00b8b7300c200040ef8667077a014c1c781590f4a20a435b85c50b763dec1b6418b802e06920c4c01702c72dcc01fc1df0cee284200bcb5521fe2d5400483b1000212b40c3803f0146005c2988b1b12762a84521844d016e056c451403f8002061c5aa80090762077c01f88611e7e20845698667071e058a0c3c0611675058e86a84488217058c7d8838905e617042df836f1f064b5a030cb55003a24ea000c4b3000100968bb9005004a110c80a40259d4a0184802822d080212fc0a78025094d01860308ea5200a08b420084bf029e061a030d1771d4a) (ReplayFast.packedGroup 6 0x2d601c8caa813b444ca01814525ba02741a1838101630534147409d828a06e407480b925ba444ca0181430032014c04e82e9029a098c12c85250439027633e8bd480930dd41ce8189002e092c8ba81130baa012409d9283204601cc0f282eb04ae0012024c179013a08540f28f0e802f083c024801707ae0534112405988ea026a024c04900b2005c013835d02e6006400480c51ca602a60048146809b016400b835d004e01240b9801d015202c40268dde816300640c99175260d013602680191dea03e403887f1061e442a026c0191cc239948ba804d188e0dd40c08d50815347542878e6481373d9c84a85428093083c17340178cfa0b9c00b80a90cfa037a01cc0b501c9005e33e82e70cfa01640249253006e052c04d8297002e040c2608190802f005c1e380a9003219f407280390092016401b91110296313204dc04900b200dc92980190cfa005c05480e5078e00e4888814b0982049c6264049802e0f1c05480190cfa039401c806f029a02c40248527055608bc10980e303d2013c2888149012b02f46418181189901260588017078e02a400c867d01ca00e403783b100b201248d2812322820254293809a8093006406380e30091031e18580188163154c03740a9849602a40a6825681530534037852d0cfa006402c824b0312095415d818d03fe212424680a926564ba42a880dd03a6052c0a293010162031c43f82e7038e2aec972815b0d1a4ff469440b1849606244248255091a02a4037818d25d203740a28c850232163c0ff81d32602052c09681630aa2016499581ad08ae11142a28483002e0f1c1d8867d00323bdc5ef82e7038e02ec0c8815b0a3a02c468c87d10faa2fe43f7871d034e03547c78217042204741ba846f02120774177880d277e290208ec0c11b1902a6125818900de07fc0c68017076219f402c81cf03a6154c0549301222e048c17340c782d603e4260406f8cfa3c6200bc06f0532047412583810cfa006402c80c701ca011c01c812514da04bc00b91dd0322040c6264017803229b414c80e50c3600e40f980e5029a062478c80df1dde062c08d801701760254155412f803a3c62093d3a1032104961e28cb880df19f409280c500dd031e33e80c51e320534125838100b2031c12b8b14824b19f4524867d0189047633e82e68227092c12a8207008d03be125839d06f64c5410783d702d603e409e405980b20e7407792e924aa042c0a680fe82174fdc96e814b063503fe0c4830081df0e74064c14d006902d62418038815b0624112813a815313f4280824c8133092c13b89a1063e007a04ac04f0aa603a493584c0809f149c27e84ff0a02026402780950152037412680cb044e062c2eb8491045a16d4003917903c2079c26240a989fe053204cc5510a0213fc27e85290132140427f84fd0a4a17540a680dc8133148c0a680dd0312081c12680cb0bae408c0db40958aa2006429585292272013c14392251b0a1fe4151906b01f20ce418e404f8a0213fc27e85251d5e117c0a685d504b2037405640258a4e14049328525004a01cc00c855109fe01e4077804f05c2089c05b818b000e04fc262404f809e062c11592ba809f13fc8e68f4f2575009600c85510a5614a428084ff09fa149c012830f009e04bc674820b034208b411880e50382096416e8ba50072499463d8c93195e322462b8cad194a0f9401d83270236109c13a86bf1e25023e04c81cc80f344048038078803f007c0de8095011e05b40bf808f003e029406480950c1e0b3c01b80a902da14ac1e986770682053416e40a985524cd40b6852b07a619dc0a6825b02110256047801f0192183c1678037028a06f40b680190a5201a200fc01f0c1e032416780a91bcd007e047816d003e183c0648529059e057400c8bb311e201a203cd19b1a61007e047801f22ea032416788f10c1e4bc400c406187aa0f4c19f8000803f03243078bb3011e03e406482cf0c1e05a404a91dd1dea01dc8d283a3266a31fc6f1801f03d601842a980c9059e183c0548c031419018604a807100ee254c15b889b0aa6018200fc07700f238bc05a80ff003e146482840ff84fe1d4435e8db2816b333c146851903dd025e00c8dbf0091023e307808f05fa032400c817d121247548ba8096811f183c0de80ff00121af429582fd019200742a88545016a0064974803700e205140a58e871af645d404783cd02260c14085411397fe3a1c0448013046606242318f5908ea176c86b8f01164a056c15f40ff837a0bf40648019022600dc038814b1d0e03fc0a68225037503fe2a8811d044a03fc008411d838a05646d5411385fa0f5442d8e628217308431e8bfe81bf14fc00e85428153032400c81b304ca03240b98671159a03240a08a6116b600640ac8669077a02a47c08823106228fa064c0df00bf0324029852f00bd037e06482e6819f0acc29782d4819319d402940b78a4614ac05b40c78312073c064821902ee05c205bc20707a9023e33880278032023c9f1802714be3c642948a590c2e0bec35f8aa3029a02dc0c78297215a20a436d82e70ee63a9c71c80bb04a20822047c061004e14ac52f4027811e009c78c852d011e4f8c17d86bf154635fc1e18a590fb620a479e8e8f05cd023e013852f00c1009e53c80cf026a009c9f1810d052e06a400c4027819e04d453c82fb004e)) (q (ReplayFast.packedGroup 6 0x6409e8068809f018407f8677002e007c341804f00bf45fc784831a809f01b407f806f0cee005c0b680610aa6013c0a68fcb044a02dc02f8d9480db03fc33b814d00d901be33b806e81ff19f40308d810cee006407f8159021903fe07f83d510b636c207fc1310449018633b80cf0cee04c4030806d002e05b4089822507aa1a0c00c85290aa6408c90e8d8480db005c0b68113003e08941ea868318fe4954974809d0d02080c1a28ee527ee03a40714061826219dc00b801900da00740628061013a08941ea80ef8006067a030c1310cee01b4062801d002e006418581f10006025c1408279028601845ca40e383120a3c75a80fe81a3320406540cf829a0c52056c18f0549029e05082c4808b1a5402280ca8143081c1e8407d8d360c740d2826f056d01ee1c9831c80bf00641d88bb323ea3612029c50f07010016114805f049e033c0ae805300fa005c00d824b031201ec00c805f044a244c05083c50476074c15d8255047e073c0eb81c30a1202b40778457080a00140538553122a47f40a58145016630444978375023901f602f86b505ce01ec49980cf0036057402980d104a2017c0b4892b1fd63cfc410882f00fa24dc33b823f0ce62f1c4a6407d82ba014c02f86b5119e0e0c41d837f00fa0dea068c15d019e244c0b0801b01a224c400c805f220e20a479e8feb1255034603d89328143017c0ae807b0d6a150a03dc0a102ba014c0aa838301c624d4294805f0d6a033c41d807b00220b9a050c15d00a605541c180e3126a3d8c0b281670a52033c0c48017049608940ef801b0022244c81191fd0a12141c03d8221021e093448a80d10141055602f824f02aa14a40b080cf003605dc489818f0ce624e40b98243126d05ce0ae805304a2033c0c7892d1256111c4988665119e05cc40f83b1091505de02f892d1256111c30b85ef00321a741e287f70c9e05ca0aac155121e14a40ae8053019e005c00d8171262a06bc48a83b10cd205ce02f892d1256185c2f6826682e3005c12581890a520064777818f0022408c28384ff0612487405e416982ba24c20b0c93d0d7e017a0aec05f0d6a19d41734155926a038e361805f9282017c1078940819f033c07180528293113c21c846c8203040407c8c1b003a14a47a68695063219cc210940503c615b43e94141803e0d6415c40f3827603cc03fc07f019504ee2a9884f1f9503ce07980190aa6489499486390d2639ea079d1751fae18f47ec407f8d26154a026c6c100fd010600f837906ea031406f81ff00820b4c00b8189047e11ba020c01f06f207fc0c6801d06ea3cdc020821d25760134135925302c60b3426390d70ae22c02026c01f06f207fc00e8041043a4aec1d8815d0245010600f837501aa0104026817b02ee02aa020d285008205745d9404182e619c402040d581aa042c00f902920c218ca06ac0ed1dca49ac18d92dd02a606f4076926b24aa4ba48f18ee5003e0de409d869b09820354079820f011e0b5416c81031a1503ce00f801b03120694019846e81ab1a6c076926b12aa091492e8f410cea0adc4e38eff1c9639b46588d5d1a1639bc7168e690866035407984cb10f504ee00f80ed1dca255400b814d1e8218cc0df8135804e392a083d2ab17960dea072c1db1765008606980e52482149ca0192010a52499c0338551003214ac09a82ff01e20b541f49053093a1bbc0108d6f1cda068c1ba864481cb034c900852900ce15442958135266a27b2069d2e9020e019c2a880190a4e14ac294925501ca444c09a814b22d649849b392dd005e17341eb80d3040a1624640413585fe03c416c849d1a3104c633b814c81cb19dc0a680678066019c29485510022005c00c85270a5604c49749115013a041c0c880e50e520472083c3e30a49039617380e5202617c409040678a521544008852b00ce007c8b4813125d24ccc2018263058a041a033c0670a521544008852b0321019e03381318296498496e825880cf00cc294855100220064293805322d2102404e81f9023900ce900852924ce154400885270a56050400b925525d204d401980e500ce0b4c6c940678276019c32240338a5214ac29385510022050492a92e9026a005c29192412806480493380190262076c0a384a9081600cc0c181dd041a1a149668633064210ac7728311019a149ca0192010a52499c0d680190a56039401c903f1986325c6518c910c8a3034219879c828f06440e580bb0656068c6468d18826b005c90090530836108409a803303ba1a0489b81ed21020a7a0a0d169240215440a092e90951050692092010a52499c2a880110032149c29580e501760434974801f083604ec3228c17001a0ef4340811a80cf4ba400c831b00ce4fdc147837b116d04ee098816082733b743b680ca826b076c169810682630ab41ba822507a90306001801906162fec5e89113033a2fba002c177000a0302097d3e315461afc12f40c58cfa0312092c2c51d0d0316107852f0012044c02983cf018a0894162816d00320a6c6d5411d823a0492089c52b022504b60fe92ba8227083c089853500a5049e768828e824b35a46da819d197d047643f84b519a631340ce8ce08233174406b8258822719c418a40b9817249540a292dd222641e41eb802f04a2000433f820482130d0c26b40e3841e0b5206ecc5305b503161318225079d) (ReplayFast.packedGroup 6 0x2402880ed02c5014600a805103b6098c128900900bb175c2e9800902c5014602d805d00b200540288e8680bb03a482f405b801202240634059819e002400380c500b6419400480c500b2176400a800707a2029c129828a80b717640048007002e028202cc00706e60f44123826280ab175c2e9801500122e54095925502c603b41388bbd04c500c6062818700b10056018800701ee0052018c00701ee00c4026c01d0012031400c800701de000c065828f04b2149406f82e31dce0bda018c00701ee00649fa81f0804b48047c2922a8017007c15c831a8013009400c8007029a002400580f7009a07c4012814d0012002c0268019003a45ac0a5803125ba3b549b392e90106019424080d300a90136900813a806f0194240400b801200940058037009a016c65a404d806e002c004802500b624240268d3c80b73abc010404d81d60a0410f81da806f002404182d9001605340128019036a056c67081d91b7a040c31b808f1b8608c401b80eb03ee3f4c055403780160094004808305b206d4001801902b6338406f801d000e05245fd82ff022e06142ba825e8017009411b802502ae0024003800b02da31fc09b800d0a52148c01b804d014a008402d85d70126458491f8e9101310136012801d000e143c00c8fdd22ea017a01bc009029a009401b8fdd05ea365201bc01f25d24fdc17680ed00420c6c0a08e2e8017009400e8007006e002c0759285050a0a041399141013611d415a9060801700dc012801d000e143c0a680190016154c5d9884d0a0e1424806848f092a3d2407383ff1f5a0a7a005c03700120b640128157003a001c0d692e905da013403083830506035c02e8065090200840054065880e100c07a85fd01bd01760188f3700ba0082030c0d502160bba01bc00905b2009400e800702ae053401b837501e606b40268c810d2a0c6c04782ef020633f431e8d14806f002416c8025003a001c2878019006e45d4043805f01d249747728f9f26260dec0478edf0206345431e8cff199a068c181405f80d618f443b4037829a320434980251902002416c814d0aa600dc0a8805f00c2023c0818c7080c34c4c03d405f83aa05ba01bc019000e00dc8b893130d2a19cc18e8fe507260af405481ca8013053401284ff0012130202ac1b502b60762004c009004a0534427814b25ba001c00e911309fe006492a92e91daa4d9c01b8c810b9a020c1e9931520ce19cc0af94051d8a0bfc02a86c104c207ec04f81750c7a2fa202ac025003a001c50c809f01810026012800700aa0024107813680ab00940a6884f01f2055c0a592dd00aa05b42b78c7f074614a402dc1ad004a006400e800724aa01341e981c501e222e4161911b05bd0156012814d109e3b5402d9367000e06b400e8157009a4ba492a826b01f2306c0a592dd09fe19cc0af80550a5203c40809405073a17f450c82ff013e127461a405b804a0534427814b25ba320202ac007253e037c102928907ae0a8416f4025804a0532028c37d0589013e4848019176645d461b92f0804b19c415340078cee001c0674015837a0092003c677029a001c00a804f00aa052c96e92e924aa031412c852501be0634037404f809e076c00f803725de0dfc0a6807100a101560278007002a018402a85510032000c43f805f00b64c2a030d3f70c660c6c879826280bf001c00a814d018a013c88a923f055e00ac014883f01bd015600a801d01390056003804f002a32d40428055012e2e54084855280ab001c012c1f1003100560038019003a050c0f84007829a0094051800701be4a7c79b801d009e006411c805f00aa01840ed8377002a01a4424910b030603e492f8065081210546328123051202ea034c04f003a001c94f80250146037c02a806106ee00541c1805f031a08e479b806924aa4ba42a8806d00df1a04152406da5d20064076926b09823bdc0a34069817a0062030c04f25de0dec89f828f01f218cc47f4055809e0094051801d000e037c02f818d04724a7c79b8375078e010406d81cf00aa0b3403080bb04ba286450a86bf04c1018647a80ba802b2b9c07d801500ee08640c181ec80bf3cdc04292bb250a02440ff4007800e14a401281650146013c00c805f03b60ab434080610aa6484c0a681391b0a4034023811f015901860278681000e49542a8925d0982008415582450336320202fc0070a520094051804f00324bbc95a805f0c66053401c828f06f604f41698cb080bf14a401292ef256a001c0b280a30032154c90980390129001e00e8025009e017c003855301924692003c04f004a007402f85510296480496e84bf0d02018400380d080c309ac0a592dd24aa02c4083405f9e1214a429180a30032076c156831706261a0402f92e924ce154492e814b240249ac96e84b3019a053401dc5290842151413e803900c2322c65b8cb318b2329c01d821706a9018601c8129022a2f3416086bf0235017e0ed8681062e0e0c784852902ce00642a98fcb1c9e03f40e89023017900960b6852b009e0b1400f82630d06017c00c806101f215bc29483a300d20c64036807907aa148c2a98fcb029e053406c8025019501b64d0816d058a31fc13192550aa2035490081ed097e17f40a68789019501a6162826300320b2c19d807906460af442d80b480c3007c027826302da1a0c02f8529058a))) (q (q (ReplayFast.packedGroup 5 0xd41bb931300060a5433a80010012000c14e818725760a5400380bf1fba39e46f6854d0361000e000800301f2001c07b800f002a15bc015cd85003100560078001000603e400a813b0059005600c800f061a000a007c00707a6000c0008009010204fa001c0010012001c001800f003619d400c850f002a21346c292bb004f08941eb4015800200248ba8bb30092076c2a981390a0e1424493807e801f000c0008009000e005c007930f24b62ecc15683770056402c06e808d018614a442480571e6e060c924925f00c5003e00180270002005c00a831b06ee0ab414f8009000e00ac00e802d005e059406f8685031a123c249800f225e3c0c111402d803a00040468009000e05ac60d8529201a011c34280cb0b120b22015c019000e21342708052804f000c00b8015063600041568007010a496c03880191e4e361200ac00706ba004e01381db05a6392a001c0010012001c1e9800d02da00746ca8fdd0a46098c0058e91008a062c342400180020024112801300060004004802b262a031400a402b8002004c98a800900060314003801d0032444c11283d901dd004e0048003018a0144003801f00260f5c1c04003837a000a00ac015000e00aa001c003002a24240008015050232d2015c83307a22e52001c009052a000c000818900a200a633a829c8027002411280008007000400482488003004c00a8c690052098c02882b103b600640098001002a002400380c50cea000c65a855125d2012c05c869b0022016402682b70166115c07a811d1529004e000802900a2002400382b1046a004c03880eb0696013400480070052014415882350002098c00980eb03ca01cc03a81db00320054021867500aa02bc016802b080a07b4263803f063901560048007193609b4183403f807e032a022c00900890006014805100020ac402a802904c600c402882b10002002400380cf003a02e409780598032005400380c10242045c16b4001802a32d400080318012016a000cf19010a00a40ed8051056200540048007003a08d41eb80130062303c000930f26ee0c740c18f02805301441bf8015024a01440048059222a061c91f808b05f2001c0149079010a00641bf82c5060e00346e84059802a242202ac009000e03a411a801280a3002404480c700a200542ec85d70ba6002402c82e5003e015402f805d1da20c6a02fc00904e20a3a02cc5d90bae174c02f805500b2098c00482511e1a0a3a02fc5d70ba6002400f82510c66058a02cc5d90bae174c0048055024e0c6a02ac00902c6012c2a8807c80a31764004800700b201540288017040e20cc02dc0c5019d014602d85d70ba6) (ReplayFast.packedGroup 4 0x7743424015803a06f2007d2530012001c0de925505a24202005c00b00060004135931301f2052c08884b31896001c466800900324fd460d9171037a4954974926b24a60a4c062801d21020334065828f06f60c5c00780df007604bc01c80a90b123952007c00724aa420400481bd018a00044668269087a00f4097400b8002052c004867502664fd48b881bd25d2004401282e280070054007801500160004004800302da14a42a88010802b0004004811302d9003e0de800c80170024007800b018a06f2005c00f24a6001c000800f119a007c004800b01f2052c90091710966033c60d801d00323b549fa925525d205b499a83d324d612fc16d80e301964204066921b230a086c01d400b801e00040048007037a4954974816d266a029429390810982002c01b8032801f00c400180ce801b001c00783d3001e000400680f90ade001c07b802a801b003c0018009000e0a5400a800d1b2a3f741318279031200a200ac00707a6003e0048007001e009c0018f19001200040078375006a000c00a91a5004500560048001001e0dd401a82d3000e08d4000837507620024027812d0245003e0018f190cea00540078001000600242a0853d055e059c10080af01c90056001800f1e32000400491a50cea150429e8cbb0402076a007c0010012)) (q (ReplayFast.packedGroup 3 0x6e004818f0006005c0038b1503da060c0ee8f450bb604641634019802600040ed82d301a9005600980ed001e002c0038001119a000c004801b00324b7492a92e902a62ef4070837b056e06540cb819901660f8c0108b1527d6035c163803d0c6602a4989827b039630445284013801e002c00180010012032c0de80130036090400a9313063a1e24897929f0066494c25f4015800200240de801300364904120801524aa0a3c001837b0706076c0c4829102e22c540f74013801e001c00180170026000c00b92e924aa06f400480cb001e002c000831d003a44bc0e4929f0066494c260401d802a00240de80c5000e) (q (ReplayFast.packedGroup 2 0x1c00481bd018a009a008c0150006000400582d3037a494c00783750012001c2948011026900560048001001601040de4013800600040058007001206f406283d706ea042c06a817905a5002e0de80030002002c0078015002e006418d8377001204e418e801301da402492e92dd02a6006c15584c100cd) (ReplayFast.packedGroup 1 0x14000800d041e000a000c00300020024003800b06ea0de40de800f018a0f5c009801500220c6c18c9367020a15ec17b40158016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29405 : (runProg 6 (evenMask 217) (s29405,get4 s29405 0) p29405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29405 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,(R (R Z5102 u32 32) u96 96),Z964,Z964⟩,⟨Z1755,Z6782,Z1755,Z1755⟩,⟨(R u117 Z2787 117),Z7501,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4238,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,Z5417,Z1116,Z1116⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6940 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u123 (R u121 Z3040 121) 123),(R (R Z7792 u46 46) u110 110),(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨Z452,(R (R Z4742 u78 78) u79 79),Z452,Z452⟩,⟨Z1300,(R (R Z5588 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2281,(R (R Z7114 u46 46) u110 110),Z2281,Z2281⟩,Z3415⟩,⟨⟨Z664,(R Z4917 u79 79),Z664,Z664⟩,⟨(R (R Z1499 u89 89) u125 125),Z5697,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2639 u59 59),Z7298,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z5184,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z6827,Z1816,Z1816⟩,⟨(R u117 Z2835 117),Z7579,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z249,(R (R Z4423 u32 32) u96 96),Z249,Z249⟩,⟨Z1146,(R (R Z5439 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2038,(R Z6976 u104 104),Z2038,Z2038⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z515,(R Z4810 u78 78),Z515,Z515⟩,⟨Z1341,(R (R Z5607 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2321 u47 47),Z7178,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3471⟩,⟨⟨Z719,(R Z4975 u79 79),Z719,Z719⟩,⟨Z1535,Z5833,Z1535,Z1535⟩,⟨Z2694,(R (R Z7349 u46 46) u110 110),Z2694,Z2694⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5242 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z6886,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2898,(R (R (R Z7674 u46 46) u104 104) u110 110),Z2898,Z2898⟩⟩,⟨⟨Z317,(R (R Z4449 u32 32) u96 96),Z317,Z317⟩,⟨Z1178,Z5508,Z1178,Z1178⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R Z7018 u46 46) u110 110),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u123 Z1385 123),(R (R Z5624 u32 32) u96 96),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z7211 u46 46) u110 110),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3543⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4999 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1571,Z6713,Z1571,Z1571⟩,⟨(R u53 Z2725 53),(R (R Z7388 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4092 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z5345 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1919,Z6915,Z1919,Z1919⟩,⟨(R u57 Z2949 57),(R (R Z7728 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4468 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,Z5529,Z1221,Z1221⟩,⟨(R u123 (R u111 Z2234 111) 123),(R (R Z7064 u46 46) u110 110),(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,Z3339⟩,⟨⟨Z609,(R Z4881 u78 78),Z609,Z609⟩,⟨(R Z1445 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2581,(R Z7259 u104 104),Z2581,Z2581⟩,Z3582⟩,⟨⟨Z897,(R Z5033 u79 79),Z897,Z897⟩,⟨(R u65 Z1689 65),Z6743,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2755 53),Z7444,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z5118 u32 32) u96 96),Z969,Z969⟩,⟨Z1763,Z6788,Z1763,Z1763⟩,⟨Z2806,Z7510,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),Z4266,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,Z5423,Z1121,Z1121⟩,⟨(R Z2001 u47 47),Z6949,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u64 Z3069 64),(R (R (R Z7819 u46 46) u104 104) u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z466,(R (R Z4748 u78 78) u79 79),Z466,Z466⟩,⟨Z1310,(R (R Z5592 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2287,Z7132,Z2287,Z2287⟩,Z3425⟩,⟨⟨(R Z675 u46 46),(R Z4952 u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1507,Z5729,Z1507,Z1507⟩,⟨(R u123 Z2648 123),(R (R Z7303 u46 46) u110 110),(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5211,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R Z6844 u46 46) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2846 117),Z7586,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4429 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1157,Z5455,Z1157,Z1157⟩,⟨Z2056,(R (R Z6988 u46 46) u110 110),Z2056,Z2056⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z544 u79 79),(R Z4825 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1352,(R (R Z5611 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u111 Z2429 111),(R (R Z7184 u46 46) u110 110),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3498⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4981 u32 32) u79 79) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5860,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2704,Z7357,Z2704,Z2704⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),Z6892,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7692,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4454 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1182,(R (R Z5512 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2189,Z7037,Z2189,Z2189⟩,(R u64 Z3272 64)⟩,⟨⟨(R u68 Z581 68),(R Z4848 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R (R Z5628 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2472,(R (R Z7223 u46 46) u110 110),Z2472,Z2472⟩,Z3548⟩,⟨⟨(R u1 Z817 1),(R Z5009 u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1592,Z6719,Z1592,Z1592⟩,⟨(R u53 Z2732 53),Z7412,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4122,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R (R Z5349 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z1945 u46 46),Z6921,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z7750 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4502,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1231,Z5539,Z1231,Z1231⟩,⟨Z2245,Z7071,Z2245,Z2245⟩,Z3353⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4890 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1469,(R (R Z5644 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2598,(R (R Z7268 u46 46) u110 110),Z2598,Z2598⟩,Z3589⟩,⟨⟨Z908,(R Z5042 u79 79),Z908,Z908⟩,⟨Z1712,Z6752,Z1712,Z1712⟩,⟨(R u53 Z2759 53),Z7451,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z5122 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6798,Z1782,Z1782⟩,⟨(R u53 Z2817 53),(R (R Z7535 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4302,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R (R Z5431 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u111 Z2020 111),(R (R Z6955 u46 46) u110 110),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z3076 u59 59),(R (R Z7844 u46 46) u110 110),(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4767 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1325,(R (R Z5597 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2292,(R (R Z7148 u46 46) u110 110),Z2292,Z2292⟩,Z3451⟩,⟨⟨Z706,(R Z4958 u79 79),Z706,Z706⟩,⟨Z1517,Z5750,Z1517,Z1517⟩,⟨Z2667,(R (R Z7328 u46 46) u110 110),Z2667,Z2667⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5217,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R (R Z6865 u46 46) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2865,Z7600,Z2865,Z2865⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4434 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1162,Z5463,Z1162,Z1162⟩,⟨(R u57 Z2100 57),(R (R Z6997 u46 46) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1365 u59 59),(R (R Z5616 u32 32) u96 96),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u111 Z2435 111),Z7192,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3524⟩,⟨⟨Z760,(R (R (R Z4985 u32 32) u79 79) u96 96),Z760,Z760⟩,⟨Z1553,Z6273,Z1553,Z1553⟩,⟨Z2714,(R (R Z7366 u46 46) u110 110),Z2714,Z2714⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4064 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5317,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6902,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2917 57),Z7700,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4459 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R (R Z5516 u32 32) u96 96),Z1205,Z1205⟩,⟨(R (R Z2215 u47 47) u59 59),Z7044,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u68 Z589 68),(R Z4858 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R Z5632 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2487 111),Z7238,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3568⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5013 u79 79),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1601 u96 96),(R (R Z6727 u46 46) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2740 117),Z7424,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4142,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,Z5372,Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R Z6926 u104 104),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7761,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5559,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2266,(R (R Z7078 u46 46) u110 110),Z2266,Z2266⟩,Z3373⟩,⟨⟨(R Z650 u78 78),(R Z4895 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1473,(R (R Z5648 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7281 u104 104),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3595⟩,⟨⟨Z915,(R Z5054 u79 79),Z915,Z915⟩,⟨Z1729,Z6766,Z1729,Z1729⟩,⟨(R u53 Z2763 53),(R (R Z7464 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z5126 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R Z6814 u46 46) u110 110),Z1808,Z1808⟩,⟨(R u53 Z2821 53),Z7567,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z237,(R (R Z4369 u32 32) u96 96),Z237,Z237⟩,⟨Z1129,(R (R Z5435 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2031,Z6971,Z2031,Z2031⟩,Z3098⟩,⟨⟨Z500,(R Z4798 u78 78),Z500,Z500⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5603 u32 32) u96 96),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7168 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3462⟩,⟨⟨Z711,(R Z4968 u79 79),Z711,Z711⟩,⟨(R Z1521 u32 32),Z5809,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2678,(R (R Z7339 u46 46) u110 110),Z2678,Z2678⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5237 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1848 68),(R (R Z6874 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2877 64),Z7641,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z302,(R (R Z4442 u32 32) u96 96),Z302,Z302⟩,⟨Z1169,Z5486,Z1169,Z1169⟩,⟨(R Z2159 u46 46),(R (R Z7005 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u123 (R u111 Z3254 111) 123)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u123 Z1374 123),(R (R Z5620 u32 32) u96 96),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨(R u111 Z2444 111),(R (R Z7198 u46 46) u110 110),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3534⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4989 u32 32) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1567,(R (R Z6517 u46 46) u110 110),Z1567,Z1567⟩,⟨Z2718,Z7381,Z2718,Z2718⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1076,(R (R Z5341 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6908,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2928 57),(R (R Z7714 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4464 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R Z5520 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u123 Z2223 123),Z7056,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3327⟩,⟨⟨Z602,(R Z4867 u78 78),Z602,Z602⟩,⟨Z1436,(R (R Z5636 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7248,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩,⟨⟨Z879,(R Z5026 u79 79),Z879,Z879⟩,⟨(R Z1605 u79 79),Z6737,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u117 Z2751 117),Z7434,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4178,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,Z5394,Z1110,Z1110⟩,⟨(R (R Z1971 u104 104) u110 110),Z6935,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u123 (R u121 Z3036 121) 123),(R (R (R Z7783 u46 46) u104 104) u110 110),(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4736 u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),Z5570,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2271,Z7098,Z2271,Z2271⟩,Z3380⟩,⟨⟨Z657,(R Z4901 u78 78),Z657,Z657⟩,⟨Z1487,(R (R Z5652 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2613,Z7294,Z2613,Z2613⟩,Z3602⟩,⟨⟨Z938,(R (R Z5075 u32 32) u96 96),Z938,Z938⟩,⟨Z1743,Z6774,Z1743,Z1743⟩,⟨(R u117 Z2783 117),(R (R Z7484 u46 46) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z5114,Z966,Z966⟩,⟨Z1760,Z6783,Z1760,Z1760⟩,⟨(R u117 Z2788 117),Z7504,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4242,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1117,(R (R Z5418 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1977,(R (R Z6942 u46 46) u110 110),Z1977,Z1977⟩,⟨(R u123 (R u121 Z3041 121) 123),(R (R Z7799 u46 46) u110 110),(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨Z459,(R (R Z4743 u78 78) u79 79),Z459,Z459⟩,⟨Z1302,(R (R Z5589 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2282,Z7118,Z2282,Z2282⟩,Z3417⟩,⟨⟨Z666,(R (R (R Z4924 u32 32) u79 79) u96 96),Z666,Z666⟩,⟨Z1500,Z5720,Z1500,Z1500⟩,⟨Z2645,Z7300,Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6830,Z1818,Z1818⟩,⟨(R u117 Z2836 117),Z7580,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z250,(R (R Z4425 u32 32) u96 96),Z250,Z250⟩,⟨Z1151,(R (R Z5440 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2044,(R (R Z6978 u46 46) u110 110),Z2044,Z2044⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z517,(R Z4812 u78 78),Z517,Z517⟩,⟨Z1346,(R (R Z5608 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2336 111),Z7179,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3472⟩,⟨⟨Z722,(R Z4978 u79 79),Z722,Z722⟩,⟨Z1544,Z5834,Z1544,Z1544⟩,⟨Z2697,Z7353,Z2697,Z2697⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z6888,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7678 u46 46) u110 110),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4450 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1179,(R (R Z5509 u32 32) u96 96),Z1179,Z1179⟩,⟨(R (R Z2186 u105 105) u122 122),(R (R (R Z7023 u46 46) u104 104) u110 110),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z574 68),(R Z4841 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u123 Z1386 123),(R (R Z5625 u32 32) u96 96),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7218,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3545⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5001 u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1572,Z6715,Z1572,Z1572⟩,⟨(R u53 Z2728 53),(R (R Z7393 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4104 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R Z5346 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1924,Z6917,Z1924,Z1924⟩,⟨(R u57 Z2950 57),(R (R Z7737 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4474,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,Z5531,Z1224,Z1224⟩,⟨(R u123 Z2235 123),Z7066,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3341⟩,⟨⟨Z615,(R Z4882 u78 78),Z615,Z615⟩,⟨(R Z1446 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2582,Z7260,Z2582,Z2582⟩,Z3583⟩,⟨⟨Z899,(R Z5035 u79 79),Z899,Z899⟩,⟨(R u65 Z1692 65),(R (R Z6744 u46 46) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2756 53),(R Z7447 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R (R Z5119 u32 32) u96 96),Z970,Z970⟩,⟨Z1764,(R (R Z6789 u46 46) u110 110),Z1764,Z1764⟩,⟨(R u53 Z2808 53),(R (R Z7518 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4274,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,Z5428,Z1122,Z1122⟩,⟨(R Z2003 u47 47),Z6950,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u64 Z3070 64),(R (R Z7823 u46 46) u110 110),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z476,(R (R Z4749 u78 78) u79 79),Z476,Z476⟩,⟨Z1311,(R (R Z5594 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2289,(R (R Z7133 u46 46) u110 110),Z2289,Z2289⟩,Z3427⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4953 u32 32) u79 79) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1508,Z5745,Z1508,Z1508⟩,⟨Z2649,Z7305,Z2649,Z2649⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5212,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R Z6852 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2847 117),Z7588,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4430 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,Z5456,Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z6992,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1355,(R (R Z5613 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u111 Z2430 111),Z7186,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3501⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4982 u32 32) u79 79) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5866,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2709,(R (R Z7358 u46 46) u110 110),Z2709,Z2709⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4047 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z5309,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R Z6895 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7693 u46 46) u110 110),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4456 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1186,(R (R Z5513 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,(R u64 Z3275 64)⟩,⟨⟨(R u68 Z583 68),(R Z4849 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1404,(R (R Z5629 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u64 Z2473 64),Z7228,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3550⟩,⟨⟨(R u65 Z840 65),(R Z5010 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z6722,Z1594,Z1594⟩,⟨(R u53 Z2735 53),Z7414,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R (R Z5350 u32 32) u96 96),Z1101,Z1101⟩,⟨(R Z1946 u46 46),Z6922,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7754 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4566,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1232 u96 96),Z5540,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2248,Z7073,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4891 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1470,(R (R Z5645 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2599,(R (R Z7274 u46 46) u110 110),Z2599,Z2599⟩,Z3591⟩,⟨⟨Z911,(R Z5044 u79 79),Z911,Z911⟩,⟨Z1717,Z6755,Z1717,Z1717⟩,⟨(R u53 Z2760 53),(R Z7455 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5123 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R (R Z6802 u46 46) u110 110),Z1787,Z1787⟩,⟨(R u53 Z2818 53),(R (R Z7542 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4309,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z5432 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u111 Z2021 111),Z6961,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u123 Z3086 123)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1326,(R (R Z5599 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2293,(R (R Z7154 u46 46) u110 110),Z2293,Z2293⟩,Z3456⟩,⟨⟨Z707,(R Z4961 u79 79),Z707,Z707⟩,⟨Z1518,Z5770,Z1518,Z1518⟩,⟨Z2668,Z7333,Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3922 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5219,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z6869 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2868 64),(R (R Z7601 u46 46) u110 110),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z281,(R (R Z4436 u32 32) u96 96),Z281,Z281⟩,⟨Z1163,Z5475,Z1163,Z1163⟩,⟨Z2136,Z7002,Z2136,Z2136⟩,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1367 u59 59),(R (R Z5617 u32 32) u96 96),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u111 Z2438 111),Z7193,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3527⟩,⟨⟨Z762,(R (R (R Z4986 u32 32) u79 79) u96 96),Z762,Z762⟩,⟨Z1564,Z6329,Z1564,Z1564⟩,⟨Z2715,Z7368,Z2715,Z2715⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4068 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6905,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2918 57),(R (R Z7701 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4460 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2220 111),(R (R Z7049 u46 46) u110 110),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3317⟩,⟨⟨(R u68 Z590 68),(R Z4859 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7239,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3570⟩,⟨⟨Z864,(R Z5016 u79 79),Z864,Z864⟩,⟨(R (R Z1602 u79 79) u96 96),Z6734,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2741 117),Z7425,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4150,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R (R Z6928 u46 46) u110 110),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u123 (R u121 Z3027 121) 123),(R (R Z7764 u46 46) u110 110),(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R u1 Z389 1),Z4658,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,Z7080,Z2267,Z2267⟩,Z3375⟩,⟨⟨Z653,(R Z4896 u78 78),Z653,Z653⟩,⟨Z1475,(R (R Z5649 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2609 u113 113),(R (R Z7283 u46 46) u110 110),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3596⟩,⟨⟨Z916,(R Z5055 u79 79),Z916,Z916⟩,⟨Z1734,Z6767,Z1734,Z1734⟩,⟨(R u117 Z2780 117),(R (R Z7470 u46 46) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5145,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z6821,Z1813,Z1813⟩,⟨(R u53 Z2822 53),Z7570,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z242,(R (R Z4370 u32 32) u96 96),Z242,Z242⟩,⟨Z1134,(R (R Z5436 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2032,Z6972,Z2032,Z2032⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z506,(R (R (R Z4800 u32 32) u78 78) u96 96),Z506,Z506⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5604 u32 32) u96 96),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7173,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3465⟩,⟨⟨Z713,(R Z4970 u79 79),Z713,Z713⟩,⟨(R Z1522 u32 32),Z5813,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2679,Z7341,Z2679,Z2679⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z6879 u46 46) u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,(R (R Z7648 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨Z303,(R (R Z4444 u32 32) u96 96),Z303,Z303⟩,⟨Z1172,Z5492,Z1172,Z1172⟩,⟨(R Z2161 u46 46),Z7007,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u123 Z1376 123),(R (R Z5621 u32 32) u96 96),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7200,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3536⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4990 u32 32) u79 79) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1568,(R (R Z6519 u46 46) u110 110),Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7383 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,(R (R Z5342 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1913 117),Z6910,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u57 Z2929 57) u59 59),(R (R (R Z7719 u46 46) u104 104) u110 110),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4465 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,Z5521,Z1212,Z1212⟩,⟨Z2224,Z7057,Z2224,Z2224⟩,Z3331⟩,⟨⟨Z603,(R Z4872 u78 78),Z603,Z603⟩,⟨(R Z1441 u96 96),(R (R Z5637 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2560,(R Z7251 u104 104),Z2560,Z2560⟩,Z3577⟩,⟨⟨Z882,(R Z5028 u79 79),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6738,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7435,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4202 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z5402,Z1113,Z1113⟩,⟨(R (R Z1972 u104 104) u110 110),Z6936,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u123 (R u121 Z3037 121) 123),(R Z7785 u104 104),(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5583,Z1288,Z1288⟩,⟨Z2274,(R (R Z7103 u46 46) u110 110),Z2274,Z2274⟩,Z3382⟩,⟨⟨Z658,(R Z4902 u78 78),Z658,Z658⟩,⟨(R (R Z1495 u89 89) u125 125),Z5657,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2623,Z7295,Z2623,Z2623⟩,Z3603⟩,⟨⟨Z940,Z5087,Z940,Z940⟩,⟨Z1744,(R (R Z6775 u46 46) u110 110),Z1744,Z1744⟩,⟨(R u117 Z2784 117),Z7490,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R (R Z5115 u32 32) u96 96),Z967,Z967⟩,⟨Z1761,Z6784,Z1761,Z1761⟩,⟨(R u117 Z2789 117),(R Z7506 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4261 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,Z5420,Z1118,Z1118⟩,⟨Z1984,Z6944,Z1984,Z1984⟩,⟨(R u123 Z3050 123),(R (R (R Z7804 u46 46) u104 104) u110 110),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z461,(R (R Z4744 u78 78) u79 79),Z461,Z461⟩,⟨Z1305,(R (R Z5590 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2284,Z7119,Z2284,Z2284⟩,Z3422⟩,⟨⟨Z669,(R (R (R Z4939 u32 32) u79 79) u96 96),Z669,Z669⟩,⟨Z1505,Z5723,Z1505,Z1505⟩,⟨Z2646,(R Z7301 u104 104),Z2646,Z2646⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),(R Z7582 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z251,(R (R Z4426 u32 32) u96 96),Z251,Z251⟩,⟨Z1153,(R (R Z5441 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2052,Z6982,Z2052,Z2052⟩,Z3158⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1347,(R (R Z5609 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7181,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3489⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5838,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2699,Z7355,Z2699,Z2699⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4010 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1044,(R (R Z5244 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,⟨(R Z2907 u128 128),(R (R Z7683 u46 46) u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4452 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1180,(R (R Z5510 u32 32) u96 96),Z1180,Z1180⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z7027 u46 46) u110 110),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u68 Z577 68),(R Z4845 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1388 u89 89),(R (R Z5626 u32 32) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z3546⟩,⟨⟨Z811,(R Z5002 u79 79),Z811,Z811⟩,⟨Z1573,Z6716,Z1573,Z1573⟩,⟨(R u53 Z2729 53),Z7401,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4112 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R Z5347 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,⟨(R u57 Z2951 57),Z7739,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4486,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),Z5535,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2242,Z7069,Z2242,Z2242⟩,Z3351⟩,⟨⟨Z644,(R Z4887 u78 78),Z644,Z644⟩,⟨Z1447,(R (R Z5642 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2583,(R (R Z7261 u46 46) u110 110),Z2583,Z2583⟩,Z3585⟩,⟨⟨Z901,(R Z5038 u79 79),Z901,Z901⟩,⟨(R u65 Z1698 65),Z6748,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2757 53),Z7448,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5120 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,⟨(R u53 Z2809 53),Z7520,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4286,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,Z5429,Z1123,Z1123⟩,⟨(R u111 Z2014 111),Z6952,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u64 Z3071 64),(R (R (R Z7833 u46 46) u104 104) u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z482,(R (R Z4750 u78 78) u79 79),Z482,Z482⟩,⟨Z1313,(R (R Z5595 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2290,Z7135,Z2290,Z2290⟩,Z3428⟩,⟨⟨(R Z677 u46 46),(R Z4955 u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1509,Z5746,Z1509,Z1509⟩,⟨(R Z2662 u113 113),(R (R Z7316 u46 46) u110 110),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5213,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R Z6859 u46 46) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2848 117),(R (R Z7593 u46 46) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z277,(R (R Z4432 u32 32) u96 96),Z277,Z277⟩,⟨Z1160,Z5461,Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z6994,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z546,(R (R (R Z4827 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1358,(R (R Z5614 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2432 111),Z7190,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3503⟩,⟨⟨Z758,(R (R (R Z4983 u32 32) u79 79) u96 96),Z758,Z758⟩,⟨(R Z1551 u78 78),(R (R Z6085 u46 46) u110 110),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2710,Z7360,Z2710,Z2710⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4052 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5310,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z6897 u46 46) u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2911 u104 104) u128 128),Z7695,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4457 u32 32) u96 96),Z334,Z334⟩,⟨Z1198,(R (R Z5514 u32 32) u96 96),Z1198,Z1198⟩,⟨(R (R Z2210 u47 47) u59 59),Z7041,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u68 Z586 68),(R Z4854 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u64 Z2474 64),Z7229,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3563⟩,⟨⟨(R u65 Z843 65),(R Z5011 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1597,Z6724,Z1597,Z1597⟩,⟨(R u53 Z2736 53),(R Z7417 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4137 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1102,(R (R Z5351 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1947,Z6923,Z1947,Z1947⟩,⟨(R u57 Z2955 57),(R (R (R Z7755 u46 46) u104 104) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4587,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),Z5541,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2254,(R Z7076 u104 104),Z2254,Z2254⟩,Z3357⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4893 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1471,(R (R Z5646 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2602,Z7276,Z2602,Z2602⟩,Z3593⟩,⟨⟨Z913,(R Z5048 u79 79),Z913,Z913⟩,⟨Z1718,(R Z6758 u104 104),Z1718,Z1718⟩,⟨(R u53 Z2761 53),(R (R Z7457 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z5124 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z6809,Z1789,Z1789⟩,⟨(R u53 Z2819 53),(R (R Z7548 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4311,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R (R Z5433 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u111 Z2023 111),Z6962,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u123 Z3087 123)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1328,(R (R Z5600 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2294,(R (R (R Z7159 u46 46) u104 104) u110 110),Z2294,Z2294⟩,Z3458⟩,⟨⟨Z708,(R Z4963 u79 79),Z708,Z708⟩,⟨Z1519,Z5776,Z1519,Z1519⟩,⟨Z2671,Z7334,Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3978 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5222 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R (R (R Z6870 u46 46) u104 104) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2869,Z7638,Z2869,Z2869⟩⟩,⟨⟨Z295,(R (R Z4437 u32 32) u96 96),Z295,Z295⟩,⟨Z1164,Z5479,Z1164,Z1164⟩,⟨Z2151,(R Z7003 u104 104),Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1372,(R (R Z5618 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u111 Z2439 111),Z7195,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3530⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4987 u32 32) u79 79) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1565,Z6513,Z1565,Z1565⟩,⟨Z2716,(R (R Z7373 u46 46) u110 110),Z2716,Z2716⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5339,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6906,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2926 57),Z7703,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4461 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u123 (R u111 Z2221 111) 123),Z7053,(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,Z3319⟩,⟨⟨(R u68 Z592 68),(R Z4863 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1424,(R (R Z5634 u32 32) u96 96),Z1424,Z1424⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7242 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3572⟩,⟨⟨Z871,(R Z5020 u79 79),Z871,Z871⟩,⟨(R (R Z1603 u79 79) u96 96),Z6735,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u117 Z2744 117),(R Z7428 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4162,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,Z5379,Z1107,Z1107⟩,⟨Z1957,Z6930,Z1957,Z1957⟩,⟨(R u123 (R u121 Z3028 121) 123),(R (R Z7772 u46 46) u110 110),(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R u1 Z398 1),Z4682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5565,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2268,Z7083,Z2268,Z2268⟩,Z3376⟩,⟨⟨Z654,(R Z4898 u78 78),Z654,Z654⟩,⟨Z1476,(R (R Z5650 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2610 u113 113) u122 122),Z7285,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3599⟩,⟨⟨Z917,(R Z5056 u79 79),Z917,Z917⟩,⟨Z1736,Z6768,Z1736,Z1736⟩,⟨(R u117 Z2781 117),(R (R (R Z7475 u46 46) u104 104) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z5147,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R Z6823 u104 104),Z1814,Z1814⟩,⟨(R u117 Z2833 117),(R (R Z7574 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z243,(R (R Z4421 u32 32) u96 96),Z243,Z243⟩,⟨Z1135,(R (R Z5437 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2033,Z6973,Z2033,Z2033⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z512,(R Z4802 u78 78),Z512,Z512⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5605 u32 32) u96 96),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7176,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3467⟩,⟨⟨Z716,(R Z4971 u79 79),Z716,Z716⟩,⟨Z1531,Z5829,Z1531,Z1531⟩,⟨Z2691,Z7343,Z2691,Z2691⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5240 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),Z6884,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2879 64),(R (R Z7656 u46 46) u110 110),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z307,(R (R Z4445 u32 32) u96 96),Z307,Z307⟩,⟨Z1176,Z5506,Z1176,Z1176⟩,⟨Z2177,(R Z7010 u104 104),Z2177,Z2177⟩,(R u111 Z3257 111)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u123 Z1377 123),(R (R Z5622 u32 32) u96 96),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7202,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3538⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4991 u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1569,Z6581,Z1569,Z1569⟩,⟨(R u53 Z2722 53),(R (R (R Z7384 u46 46) u104 104) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4080 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R (R Z5343 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1914 117),(R Z6911 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2947 57),(R Z7721 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4466 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1215,Z5525,Z1215,Z1215⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7059,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,Z3333⟩,⟨⟨Z606,(R Z4876 u78 78),Z606,Z606⟩,⟨(R Z1442 u96 96),(R (R Z5638 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2573,(R (R Z7253 u46 46) u110 110),Z2573,Z2573⟩,Z3579⟩,⟨⟨Z885,(R Z5029 u79 79),Z885,Z885⟩,⟨(R u1 Z1672 1),Z6739,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2753,(R Z7438 u104 104),Z2753,Z2753⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z6937,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u123 (R u121 Z3038 121) 123),(R (R Z7787 u46 46) u110 110),(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨Z440,(R (R Z4739 u78 78) u79 79),Z440,Z440⟩,⟨Z1296,Z5586,Z1296,Z1296⟩,⟨Z2279,Z7108,Z2279,Z2279⟩,Z3385⟩,⟨⟨Z660,(R Z4903 u78 78),Z660,Z660⟩,⟨(R (R Z1496 u89 89) u125 125),Z5660,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2634 u59 59),Z7296,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3613⟩,⟨⟨Z954,(R (R Z5089 u32 32) u96 96),Z954,Z954⟩,⟨Z1749,Z6780,Z1749,Z1749⟩,⟨(R u117 Z2785 117),Z7492,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R (R Z5117 u32 32) u96 96),Z968,Z968⟩,⟨Z1762,(R Z6787 u104 104),Z1762,Z1762⟩,⟨Z2805,(R (R Z7508 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4262 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,Z5422,Z1119,Z1119⟩,⟨(R Z1998 u47 47),Z6947,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3052,(R (R Z7813 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z462,(R (R Z4746 u78 78) u79 79),Z462,Z462⟩,⟨Z1308,(R (R Z5591 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2285,(R (R Z7124 u46 46) u110 110),Z2285,Z2285⟩,Z3424⟩,⟨⟨(R Z674 u46 46),(R Z4951 u79 79),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1506,Z5727,Z1506,Z1506⟩,⟨(R u123 Z2647 123),Z7302,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R (R Z6835 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2845 117),(R (R Z7584 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z270,(R (R Z4428 u32 32) u96 96),Z270,Z270⟩,⟨Z1155,(R (R Z5442 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2055,Z6983,Z2055,Z2055⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z541 u79 79),(R Z4819 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1349,(R (R Z5610 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2428 111),(R Z7182 u104 104),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3491⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4980 u32 32) u79 79) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1548 u96 96),Z5855,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2703,(R Z7356 u104 104),Z2703,Z2703⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z6890,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2908 u104 104),Z7688,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z330,(R (R Z4453 u32 32) u96 96),Z330,Z330⟩,⟨Z1181,(R (R Z5511 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7032 u46 46) u110 110),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u68 Z580 68),(R Z4847 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R (R Z5627 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u64 Z2471 64),(R Z7221 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3547⟩,⟨⟨(R u1 Z814 1),(R Z5008 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,Z6718,Z1590,Z1590⟩,⟨(R u53 Z2731 53),(R (R Z7407 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4116 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5348 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1943,Z6920,Z1943,Z1943⟩,⟨(R u57 Z2952 57),(R (R Z7744 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4490,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1230 u96 96),Z5538,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2243,Z7070,Z2243,Z2243⟩,Z3352⟩,⟨⟨Z645,(R Z4889 u78 78),Z645,Z645⟩,⟨Z1464,(R (R Z5643 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2585,Z7263,Z2585,Z2585⟩,Z3586⟩,⟨⟨Z903,(R Z5040 u79 79),Z903,Z903⟩,⟨(R (R Z1706 u105 105) u113 113),Z6749,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u53 Z2758 53),(R (R Z7449 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z5121 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1777,Z6796,Z1777,Z1777⟩,⟨(R u53 Z2810 53),(R (R Z7527 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4290,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z5430,Z1124,Z1124⟩,⟨(R u111 Z2018 111),(R Z6953 u104 104),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3072,(R (R (R Z7838 u46 46) u104 104) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1314,(R (R Z5596 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2291,(R (R Z7141 u46 46) u110 110),Z2291,Z2291⟩,Z3430⟩,⟨⟨(R Z678 u46 46),(R Z4957 u79 79),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1510,Z5749,Z1510,Z1510⟩,⟨Z2666,Z7323,Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5214,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z6863 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2859,(R Z7599 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4433 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1161,Z5462,Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z6995 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1363 u59 59),(R (R Z5615 u32 32) u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u111 Z2433 111),Z7191,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3505⟩,⟨⟨Z759,(R (R (R Z4984 u32 32) u79 79) u96 96),Z759,Z759⟩,⟨(R (R Z1552 u78 78) u96 96),Z6213,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2713,(R Z7364 u104 104),Z2713,Z2713⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4056 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6901,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2916 57),(R Z7699 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4458 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2212 u47 47) u59 59),Z7042,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u68 Z587 68),(R Z4855 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,(R (R Z5631 u32 32) u96 96),Z1418,Z1418⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7234 u46 46) u110 110),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3566⟩,⟨⟨(R u65 Z849 65),(R Z5012 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6725 u104 104),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u117 Z2737 117),(R (R Z7419 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4138 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,Z5362,Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z6925,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z7759 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z384 u104 104),Z4638,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1234 u96 96),Z5557,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2264,Z7077,Z2264,Z2264⟩,Z3359⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4894 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1472,(R (R Z5647 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R (R Z7279 u46 46) u104 104) u110 110),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3594⟩,⟨⟨Z914,(R Z5053 u79 79),Z914,Z914⟩,⟨Z1724,(R (R Z6760 u46 46) u110 110),Z1724,Z1724⟩,⟨(R u53 Z2762 53),Z7459,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z5125 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,Z6810,Z1790,Z1790⟩,⟨(R u53 Z2820 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,(R (R Z4318 u32 32) u96 96),Z228,Z228⟩,⟨Z1128,(R (R Z5434 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z2026 u104 104),(R (R Z6967 u46 46) u110 110),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u123 Z3088 123)⟩,⟨⟨Z493,(R Z4793 u78 78),Z493,Z493⟩,⟨Z1331,(R (R Z5601 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2295,(R (R Z7163 u46 46) u110 110),Z2295,Z2295⟩,Z3460⟩,⟨⟨Z710,(R (R (R Z4966 u32 32) u79 79) u96 96),Z710,Z710⟩,⟨Z1520,Z5794,Z1520,Z1520⟩,⟨Z2677,(R Z7337 u104 104),Z2677,Z2677⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R Z6872 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2876 64),(R (R Z7639 u46 46) u110 110),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z301,(R (R Z4438 u32 32) u96 96),Z301,Z301⟩,⟨Z1165,Z5485,Z1165,Z1165⟩,⟨(R Z2157 u46 46),Z7004,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1373,(R (R Z5619 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u111 Z2441 111),(R Z7196 u104 104),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3531⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1566,Z6515,Z1566,Z1566⟩,⟨Z2717,(R (R Z7379 u46 46) u110 110),Z2717,Z2717⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6907,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2927 57),(R (R Z7708 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4462 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,(R (R Z5519 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u111 Z2222 111),Z7055,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3321⟩,⟨⟨Z599,(R Z4864 u78 78),Z599,Z599⟩,⟨Z1435,(R (R Z5635 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7244 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3574⟩,⟨⟨Z877,(R Z5021 u79 79),Z877,Z877⟩,⟨(R (R Z1604 u79 79) u96 96),Z6736,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u117 Z2745 117),(R (R Z7430 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4166,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨Z1969,Z6934,Z1969,Z1969⟩,⟨(R u123 (R u121 Z3029 121) 123),(R (R Z7778 u46 46) u110 110),(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨(R u65 Z415 65),Z4726,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5568,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z7085,Z2269,Z2269⟩,Z3378⟩,⟨⟨Z655,(R Z4900 u78 78),Z655,Z655⟩,⟨Z1481,(R (R Z5651 u32 32) u96 96),Z1481,Z1481⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7288 u46 46) u110 110),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3601⟩,⟨⟨Z935,(R (R Z5060 u32 32) u96 96),Z935,Z935⟩,⟨Z1738,Z6770,Z1738,Z1738⟩,⟨(R u117 Z2782 117),(R (R Z7479 u46 46) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z5169,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z6825 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u117 Z2834 117),Z7576,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z248,(R (R Z4422 u32 32) u96 96),Z248,Z248⟩,⟨Z1137,(R (R Z5438 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2034,Z6975,Z2034,Z2034⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z514,(R Z4809 u78 78),Z514,Z514⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5606 u32 32) u96 96),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R Z2320 u46 46),Z7177,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3470⟩,⟨⟨Z717,(R Z4972 u79 79),Z717,Z717⟩,⟨Z1533,Z5830,Z1533,Z1533⟩,⟨Z2693,Z7344,Z2693,Z2693⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z6885,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2892,(R (R Z7663 u46 46) u110 110),Z2892,Z2892⟩⟩,⟨⟨Z310,(R (R Z4446 u32 32) u96 96),Z310,Z310⟩,⟨Z1177,Z5507,Z1177,Z1177⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R Z7012 u46 46) u110 110),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1384,(R (R Z5623 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7208,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3540⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4998 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1570,(R (R Z6673 u46 46) u110 110),Z1570,Z1570⟩,⟨(R u53 Z2724 53),(R Z7386 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4088 u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R Z5344 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R (R Z6913 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2948 57),(R (R Z7723 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4467 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1218,Z5528,Z1218,Z1218⟩,⟨(R u111 Z2233 111),Z7063,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3337⟩,⟨⟨Z608,(R Z4879 u78 78),Z608,Z608⟩,⟨(R Z1443 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2576,Z7255,Z2576,Z2576⟩,Z3581⟩,⟨⟨Z895,(R Z5032 u79 79),Z895,Z895⟩,⟨(R u1 Z1674 1),Z6740,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2754 53),(R (R Z7440 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4226,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,Z5407,Z1115,Z1115⟩,⟨(R (R Z1974 u104 104) u110 110),Z6939,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7789,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z446,(R (R Z4740 u78 78) u79 79),Z446,Z446⟩,⟨Z1299,(R (R Z5587 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2280,Z7109,Z2280,Z2280⟩,Z3413⟩,⟨⟨Z663,(R (R (R Z4908 u32 32) u79 79) u96 96),Z663,Z663⟩,⟨(R (R Z1498 u89 89) u125 125),Z5671,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2635 u59 59),Z7297,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3620⟩,⟨⟨Z956,Z5101,Z956,Z956⟩,⟨Z1750,Z6781,Z1750,Z1750⟩,⟨(R u117 Z2786 117),Z7493,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29405 ok29405)
