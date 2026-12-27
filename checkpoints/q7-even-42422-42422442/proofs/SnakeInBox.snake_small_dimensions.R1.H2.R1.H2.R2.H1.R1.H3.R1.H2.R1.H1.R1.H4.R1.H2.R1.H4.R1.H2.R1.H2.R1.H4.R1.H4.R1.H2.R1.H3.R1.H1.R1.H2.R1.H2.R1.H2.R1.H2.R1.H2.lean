import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s41653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852630077) (lf 1153055656032239652) (lf 57349)) (node (lf 8633913990596238000266) (lf 1116999920173121560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 614467) (lf 7379535382582227583000) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3522841) (lf 140749300006960) (lf 110511187370117)) (node (lf 105564995944616) (lf 918841539252813888) (lf 105564995944616) (lf 105564995944616)) (node (lf 13893214411) (lf 8265006123018195828766) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 17180647484) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10330573011789929414664) (lf 3391829) (lf 1071971067906097212) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 94569274638376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 1116994970222805038) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 1153051256106614792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1035927981128999074) (lf 10939990040) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4094124077) (lf 113263120072776) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 8855355995265201438784) (lf 15101272265) (lf 15101272265)) (node (lf 136355885498596) (lf 104457765879828) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 1597579) (lf 141304358953199) (lf 1044926379994873894) (lf 1597579)) (node (lf 11611234469) (lf 1144021518340046878) (lf 11611234469) (lf 11611234469)) (node (lf 7822338331541218279556) (lf 9371864807339775852568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1004403883113906214) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3326247) (lf 7010591508201761865778) (lf 13624270987)) (node (lf 3825623077) (lf 1144024269602144328) (lf 3825623077) (lf 3825623077)) (node (lf 13758980293) (lf 9150593953745941037086) (lf 13758980293) (lf 13758980293)) (node (lf 15906726059) (lf 140753863868499) (lf 15906726059) (lf 15906726059))) (node (node (lf 34636696870927) (lf 3490145) (lf 1153055657777070142) (lf 34636696870927)) (node (lf 66524279136281) (lf 105564659515436) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 1080980466318344238) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1153018271159943182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 26940786647049) (lf 13087719478) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576148527) (lf 139651802185806) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 9150539933640156676168) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 6567788577942053109796) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221798021) (lf 141304358772929) (lf 1153022671085568042) (lf 13221798021)) (node (lf 61027123601455) (lf 123156241842222) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 9150341752166807830558) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 950363986791481392) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 3506487) (lf 1044936275599523896) (lf 113810124955783)) (node (lf 7852236837) (lf 1117024662070427760) (lf 7852236837) (lf 7852236837)) (node (lf 114912858300559) (lf 9371765736944066543656) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1153011673687425032) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1843353) (lf 3309933) (lf 1153055660998295662) (lf 1843353)) (node (lf 136901614297241) (lf 15033172014) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 8265060179407863906358) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 1153025967741452302) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101716168335497) (lf 14228676692) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866527) (lf 7526983234382605828120) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 9372026969911710318676) (lf 2089183) (lf 2089183)) (node (lf 136905775554793) (lf 792723698397610020) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 801737494722134064) (lf 11208417415)) (node (lf 62125695688749) (lf 900827140340645946) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906181) (lf 7379517371482252951582) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487591464) (lf 1098994319904112696) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2080579607) (lf 3178821) (lf 1153055657374416952) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 136349643374616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843434573) (lf 7600878308063751618604) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 828737102253850632) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (node (lf 94905178124558541550665754) (lf 112162668904506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 8855337977568157040698) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 91263491948564) (lf 16443662515) (lf 16443662515))) (node (node (lf 8560118005452542083208) (lf 107212584632344) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1441187619047702576) (lf 9150359763266782461976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 1062972117136277518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302006923448) (lf 855774093315112996) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711434935858593852) (lf 792724797909237798) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 107212987285534) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 9371783742546483036184) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004399484933111844) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3473695) (lf 9002893910262034235440) (lf 900812293645844612)) (node (lf 1466419) (lf 1080971125838446656) (lf 1466419) (lf 1466419)) (node (lf 13893197963) (lf 8265042151815214858270) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1098994320306765886) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893321) (lf 3539285) (lf 1071984262045827132) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 105564391079976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823360118984) (lf 1116998268757737518) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144045712696983758) (lf 6567779558648170446862) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1384489) (lf 10603749406) (lf 1384489) (lf 1384489)) (node (lf 499757) (lf 136352864600136) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 8265069192104676802624) (lf 14564270233) (lf 14564270233)) (node (lf 136355885383892) (lf 130849266171924) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 1089541) (lf 140204578824383) (lf 1153025969352065062) (lf 1089541)) (node (lf 130304007577765) (lf 1008913530189774888) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 8855392002071987912728) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1062965521677123622) (lf 15369543845) (lf 15369543845))) (node (node (lf 1417349) (lf 3309867) (lf 855781789896507442) (lf 1417349)) (node (lf 4094058517) (lf 1117004870861127756) (lf 4094058517) (lf 4094058517)) (node (lf 15906480325) (lf 9372062969021915398174) (lf 15906480325) (lf 15906480325)) (node (lf 16846250155) (lf 738665108095533064) (lf 16846250155) (lf 16846250155))) (node (node (lf 10551960982613777367054) (lf 3195235) (lf 9003074065242245660740) (lf 10551960982613777367054)) (node (lf 3825541145) (lf 116559775957036) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 7084387493895012302902) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 7010591488410552565774) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 57727112224777) (lf 12886237248) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705583) (lf 139652204838996) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321749) (lf 9371954905720602493000) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 1153012775078117412) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 1157564758855909600) (lf 1044928579018129450) (lf 2617319431)) (node (lf 61026049810471) (lf 139651063988270) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745161) (lf 9371720695450234617886) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1062972119417978928) (lf 16577781927) (lf 16577781927))) (node (node (lf 113260302033030) (lf 3440955) (lf 140749836877880) (lf 113260302033030)) (node (lf 1499191) (lf 92369177608216) (lf 1499191) (lf 1499191)) (node (lf 131405532717255) (lf 7822320299542938452008) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 319523) (lf 3244399) (lf 319523) (lf 319523)) (node (lf 136901614182553) (lf 102266795671606) (lf 136901614182553) (lf 136901614182553)) (node (lf 1777863) (lf 8265096208204882935862) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 765702099425329172) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97318121808009) (lf 16107044931) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588751548574) (lf 9150296712871999160344) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738600517712) (lf 9372063005305799114848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283609) (lf 6789203550022498926628) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 40133852209159) (lf 3227913) (lf 7674674293757002055728) (lf 40133852209159)) (node (lf 35737416605737) (lf 954865386523361338) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311039013001) (lf 9371765731446508404766) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404841) (lf 116011630624828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671562903) (lf 3342661) (lf 1062953972912341052) (lf 10671562903)) (node (lf 135802102669491) (lf 10603577374) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395977) (lf 8265096202707324796972) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 936823494652952584) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1026913085091496068) (lf 3416479) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001528610987) (lf 131953878499386) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 9371864826031473524794) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 140748897206292) (lf 2007157) (lf 2007157))) (node (node (lf 32438747504683) (lf 900827138058944536) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953575609) (lf 1008889885857529880) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 116009482878996) (lf 1876163) (lf 1876163)) (node (lf 1007731) (lf 1062939679261163556) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 801731997163995174) (lf 1335429)) (node (lf 59927477723179) (lf 954852741804097566) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681115943859833552900) (lf 9371810764144247308312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 122606552842276) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3195173) (lf 8781587024572645507120) (lf 1138699)) (node (lf 133603213631667) (lf 1144021520621748288) (lf 133603213631667) (lf 133603213631667)) (node (lf 59928551710789) (lf 8265060166213724373022) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 1062977069569114216) (lf 1925227) (lf 1925227))) (node (node (lf 14563877001) (lf 3359067) (lf 1099008059235991612) (lf 14563877001)) (node (lf 3825655849) (lf 116559507521576) (lf 3825655849) (lf 3825655849)) (node (lf 696403) (lf 1008916274136809518) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 747675607495917582) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 57727112241189) (lf 13087637548) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 123158993305676) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 8855392024062220468288) (lf 761883) (lf 761883)) (node (lf 8121147495) (lf 140751447654420) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483200005) (lf 9445881521099197104318) (lf 8707655929791062081578) (lf 2483200005)) (node (lf 26941189349415) (lf 1116987276527599660) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512007) (lf 9150593950447406153752) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 950360687853895722) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3211569) (lf 1098976173398392882) (lf 1171471)) (node (lf 7852154901) (lf 1080980471888609364) (lf 7852154901) (lf 7852154901)) (node (lf 43435743043599) (lf 927833887449923624) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742797) (lf 6125057697579801018376) (lf 7315742797) (lf 7315742797))) (node (node (lf 12819095695) (lf 3178857) (lf 8781713142954398154832) (lf 12819095695)) (node (lf 66524816023593) (lf 139649520484396) (lf 66524816023593) (lf 66524816023593)) (node (lf 134154714497220) (lf 7822284278442500816950) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192074449) (lf 936826793187835918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 57728185999369) (lf 13422362691) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216672799) (lf 136355548954736) (lf 69823216672799) (lf 69823216672799)) (node (lf 761941) (lf 8855446073854818779212) (lf 761941) (lf 761941)) (node (lf 66528440393833) (lf 765702100633337892) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4765048839) (lf 9482770504547611443392) (lf 140748897353770) (lf 4765048839)) (node (lf 34637770711055) (lf 900819985864613942) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614661) (lf 900806791724908574) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 140752455073840) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 115460667523219) (lf 3350935) (lf 9002866893062316474424) (lf 115460667523219)) (node (lf 31339772698647) (lf 102264782405656) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092566125297862) (lf 9150593959243499175976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 1153014972222357512) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1368227) (lf 3539313) (lf 1368227) (lf 1368227)) (node (lf 1116994424628641944) (lf 113261912113206) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2023635) (lf 9371954895824997842998) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014896) (lf 90163980304404) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 128104447385737) (lf 16643981379) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 7084306412609045069848) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 116007604027400) (lf 15101272273) (lf 15101272273)) (node (lf 141303956185305) (lf 9002812838871671652388) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9740205152082650513412) (lf 3211535) (lf 1153022671488221232) (lf 9740205152082650513412)) (node (lf 91882494649641645491191848) (lf 1080966176089964602) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7969930299079227113608) (lf 7600896314765679738910) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 129756532932668) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12282159251) (lf 3539273) (lf 936856480001851452) (lf 12282159251)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901350691461298487368) (lf 954863182198259758) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140203907735787) (lf 140746615652360) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88858040197222780681601030) (lf 3359103) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 137451705688234) (lf 112163071557696) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510288921) (lf 9150593969139103825978) (lf 6510288921) (lf 6510288921)) (node (lf 991349) (lf 828760191729549332) (lf 991349) (lf 991349))) (node (node (lf 90068884532266470469812234) (lf 954852741401444376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 17248559295) (lf 6863008534118911098904) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 116010422517780) (lf 1892547) (lf 1892547)) (node (lf 8523833403) (lf 8707718976887310499876) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1153022670817132582) (lf 1335431)) (node (lf 59927477723173) (lf 1080953531370700830) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111478853765) (lf 9150485864056349065240) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1062972118612672548) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3162407) (lf 9003074054247129382960) (lf 1171595)) (node (lf 1089971177395601554) (lf 1080973874818842696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12249124504285802504266) (lf 8855392005370522796062) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7181262891) (lf 1099008066416705644) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080595987) (lf 3375457) (lf 140753863868476) (lf 2080595987)) (node (lf 35737953558553) (lf 139649252048936) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 1008918473160097838) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 7010528438015769264142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31338833174537) (lf 1597486) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956087) (lf 116562057658446) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 9150666030031676768320) (lf 1007643) (lf 1007643)) (node (lf 8523800679) (lf 140753461166100) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11074084997) (lf 141304358969569) (lf 8707664936990316838954) (lf 11074084997)) (node (lf 34637904994343) (lf 107215269134382) (lf 34637904994343) (lf 34637904994343)) (node (lf 8486430125394151096454) (lf 756691601904173086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 1062972119015325738) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 3506485) (lf 1153051258925187122) (lf 9961593105863866925062)) (node (lf 3825508373) (lf 1144030866671910996) (lf 3825508373) (lf 3825508373)) (node (lf 100949364644900102929432590) (lf 1144006672784932904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 738665109706276872) (lf 7315693645) (lf 7315693645))) (node (node (lf 1843359) (lf 3342697) (lf 8781713156148537688168) (lf 1843359)) (node (lf 106115288719513) (lf 13422362670) (lf 106115288719513) (lf 106115288719513)) (node (lf 679959) (lf 9371810780636921724982) (lf 679959) (lf 679959)) (node (lf 132507191877809) (lf 1098956382189092878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 128104447402149) (lf 13825064995) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117051) (lf 6715326495137909162008) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 9372026966613175435342) (lf 1040479) (lf 1040479)) (node (lf 13872496543863466033208) (lf 8707628904894762926116) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 8781713122063677227050) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 1008906383028650038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614601) (lf 1116979577059917854) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 122607895019576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677893637) (lf 3473729) (lf 8707908139066776682552) (lf 1677893637)) (node (lf 34638307581975) (lf 113259898847256) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092016033906830) (lf 900814488306303020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 8707655911099364409352) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3020201989) (lf 3408249) (lf 3020201989) (lf 3020201989)) (node (lf 34638710399027) (lf 136351656640566) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 8265006138411358617658) (lf 1826967) (lf 1826967)) (node (lf 9445818463007429755056) (lf 1071946878649925652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 128105521160329) (lf 17046683715) (lf 128105521160329) (lf 128105521160329)) (node (lf 35738222010417) (lf 8264898033328603856920) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 1004392886386851854) (lf 843877) (lf 843877)) (node (lf 9445854497302812360920) (lf 8560118002699601379364) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 92919001325703) (lf 3375385) (lf 1044931877553012784) (lf 92919001325703)) (node (lf 106114751766697) (lf 1116994970222878778) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443753096) (lf 9371783745845017919518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 134154579509308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6715326495144419672198) (lf 3457359) (lf 1098986069003108412) (lf 6715326495144419672198)) (node (lf 135802505322675) (lf 123155906297886) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573321) (lf 900822184887795758) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 8560226073697495678984) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100616656707719) (lf 3473791) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026797) (lf 131954281152576) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 8265042170506912530496) (lf 15101272277) (lf 15101272277)) (node (lf 958549) (lf 140749434142740) (lf 958549) (lf 958549))) (node (node (lf 129204227498123) (lf 1008913529116033048) (lf 129204227498123) (lf 129204227498123)) (node (lf 17248559281) (lf 8855256894083166552088) (lf 17248559281) (lf 17248559281)) (node (lf 1925283) (lf 127557509644308) (lf 1925283) (lf 1925283)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90117) (lf 1711434936395595868) (lf 765703200144965670) (lf 90117)) (node (lf 1053944578863022218) (lf 1144003925751349272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1614019) (lf 8264979098121896673304) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 950352990869733412) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3359007) (lf 8707718983484380266544) (lf 110512261243017)) (node (lf 131953275011240) (lf 954868685058244672) (lf 131953275011240) (lf 131953275011240)) (node (lf 15772262603) (lf 9150449838557864919070) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 17181696060) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10330573028832560988180) (lf 3424597) (lf 1098992666072973372) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 11274666024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 900825483422728238) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 1153055654153191432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1035920284480454790) (lf 10201096216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 9150503900445091135552) (lf 16711950553) (lf 16711950553)) (node (lf 136355885498580) (lf 107756703416340) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 1335443) (lf 141304358953151) (lf 1062940778772791334) (lf 1335443)) (node (lf 130303739125925) (lf 878304193193394216) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 9150512885654113337368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 116009617293350) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3162411) (lf 8707691962986127622194) (lf 13624500363)) (node (lf 3825623061) (lf 1080976073842098252) (lf 3825623061) (lf 3825623061)) (node (lf 15906480331) (lf 9371954882630858309662) (lf 15906480331) (lf 15906480331)) (node (lf 16846282987) (lf 140753864646772) (lf 16846282987) (lf 16846282987))) (node (node (lf 10551960965571011592206) (lf 3514795) (lf 9002947964452679057476) (lf 10551960965571011592206)) (node (lf 4362543145) (lf 109962706092076) (lf 4362543145) (lf 4362543145)) (node (lf 102762974726248130400632900) (lf 1117015860944044078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 801718803024461838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 57727649128485) (lf 12483584058) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148511) (lf 123159530176596) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 9371900862525073948744) (lf 2056403) (lf 2056403)) (node (lf 16712130743) (lf 6789149506826970382372) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1105927) (lf 141303956250849) (lf 855777391849996330) (lf 1105927)) (node (lf 61026184060943) (lf 123158389325870) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745221) (lf 9371702681051725103134) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 950367285326413872) (lf 16577847527) (lf 16577847527))) (node (node (lf 86871016292486) (lf 3522871) (lf 1062950674377441336) (lf 86871016292486)) (node (lf 7852236821) (lf 1144046259834699888) (lf 7852236821) (lf 7852236821)) (node (lf 131405666967751) (lf 8264979106917989695528) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 6494001586253917896712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1843393) (lf 3342701) (lf 1843393) (lf 1843393)) (node (lf 106115288604825) (lf 16107044910) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038938879508502) (lf 7822347328837284118582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347121) (lf 8781713106670514438158) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 128105521160359) (lf 15033720928) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833759) (lf 7822131139562495524888) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 9372062998708729348180) (lf 1826975) (lf 1826975)) (node (lf 141303956299961) (lf 8560081973902582349860) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1153019372953288752) (lf 13356032135)) (node (lf 35737416622121) (lf 918836589504331834) (lf 35737416622121) (lf 35737416622121)) (node (lf 119310502109321) (lf 7822239229252087496734) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205353373736) (lf 140751649833016) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3691192343) (lf 3195205) (lf 882809985133166652) (lf 3691192343)) (node (lf 105015777091763) (lf 139648178307096) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750412361) (lf 8264979109117012951084) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 7674674271766769500168) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 774711505958748292) (lf 3219847) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 94905178124558541550600218) (lf 113262180548666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 9150485882748046737466) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 792726996127137812) (lf 16577880243) (lf 16577880243))) (node (node (lf 8560118009301034123400) (lf 819744752580083736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1441187619047669808) (lf 837753097467314200) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1071972719321268238) (lf 1892581) (lf 1892581)) (node (lf 9445854496202495295672) (lf 882795691481989156) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1106053) (lf 1711431637323710524) (lf 7010555472807673069606) (lf 1106053)) (node (lf 59926672416811) (lf 819744752982736926) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734412161093) (lf 7527136356769936703512) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 950357388916310052) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 1153029268558086192) (lf 7379454317793297612932)) (node (lf 3959873587) (lf 1116998271643877440) (lf 3959873587) (lf 3959873587)) (node (lf 8634004080183119200394) (lf 8855337962174994251806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 1062965523690389572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393367) (lf 3359063) (lf 1099005860212703292) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 1144019866924613678) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 738668408241160206) (lf 1974385) (lf 1974385))) (node (node (lf 26940786663461) (lf 13087522846) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 9150512907644345892928) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 134148203708436) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 140204310388927) (lf 1153055656166457382) (lf 1409359877)) (node (lf 15906250925) (lf 1144021519011135528) (lf 15906250925) (lf 15906250925)) (node (lf 5302198343) (lf 9150539907251877609496) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 1098994318696153126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1679493) (lf 3326251) (lf 1044932977064640562) (lf 1679493)) (node (lf 7852236851) (lf 1144026468625399884) (lf 7852236851) (lf 7852236851)) (node (lf 1062963875027697860) (lf 774711497971826728) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 801715503818244104) (lf 15772246187) (lf 15772246187))) (node (node (lf 86441664369572064459407374) (lf 3228003) (lf 1153055658179723332) (lf 86441664369572064459407374)) (node (lf 8120639529) (lf 123156845821996) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 7822257256844736544822) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107217) (lf 1153022669206519822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31339370061833) (lf 12885450816) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216705567) (lf 131956428636256) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 9150512914241415659596) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 6494019616045590200356) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764803079) (lf 1157564758855909568) (lf 1062942977796046890) (lf 4764803079)) (node (lf 34637770743823) (lf 837769597188259894) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485877828) (lf 819741997224280094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1098994319367241776) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 3506491) (lf 7231979461982978293816) (lf 927828394254614662)) (node (lf 34638441930803) (lf 94568200896536) (lf 34638441930803) (lf 34638441930803)) (node (lf 113813078204559) (lf 8265060171711282511912) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 765686707470549000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 352291) (lf 3342703) (lf 352291) (lf 352291)) (node (lf 864792845495894168) (lf 105565330604086) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023641) (lf 8855392018564662329398) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 792723697592205332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 128104984289445) (lf 16107724912) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019871287689374) (lf 9371657641756916432920) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 1004392885984198664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956283577) (lf 801730897652367396) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 40133852209157) (lf 3293449) (lf 8560118009296671146032) (lf 40133852209157)) (node (lf 62125695672361) (lf 954870335869190202) (lf 62125695672361) (lf 62125695672361)) (node (lf 128107132035209) (lf 7084387480700872769566) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 116012436029500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893319) (lf 3375433) (lf 1071961172301299772) (lf 10268893319)) (node (lf 105015777091751) (lf 100066161770526) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 8855446056262632734764) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1044909887320457224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1026915284114751620) (lf 3441021) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 138001260109995) (lf 136351925076026) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 9371873833230728282170) (lf 5973385241) (lf 5973385241)) (node (lf 66528306159701) (lf 96761050169364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 90067113590792198824411146) (lf 918823944382414872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 141300197744825) (lf 1080947480969199640) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 122606552645652) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 1071946878650122276) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 1153019372282200102) (lf 1597573)) (node (lf 33538393350181) (lf 954870333990141982) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 7527172385566955733016) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3227941) (lf 8707908134668730171440) (lf 2885804043)) (node (lf 133603213598867) (lf 918844288233209928) (lf 133603213598867) (lf 133603213598867)) (node (lf 59928820162629) (lf 9150503881753393463326) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1062977070374420584) (lf 7449976939) (lf 7449976939))) (node (node (lf 14564139161) (lf 3391835) (lf 140753326932028) (lf 14564139161)) (node (lf 3825655833) (lf 123156577386536) (lf 3825655833) (lf 3825655833)) (node (lf 680003) (lf 1080973869248479278) (lf 680003) (lf 680003)) (node (lf 62129856913489) (lf 7010510423617259749390) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31339370061863) (lf 376867) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956091) (lf 131955086458956) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 9150539929242110165056) (lf 679963) (lf 679963)) (node (lf 8121147447) (lf 140753058463764) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630683653) (lf 9445881518900173848766) (lf 9002803834970951778346) (lf 4630683653)) (node (lf 34637904994347) (lf 100066497314862) (lf 34637904994347) (lf 34637904994347)) (node (lf 15503843527) (lf 9371954879332323426328) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 116009885728810) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3244337) (lf 140749434224690) (lf 25840603750407)) (node (lf 4094107685) (lf 1117009266760155220) (lf 4094107685) (lf 4094107685)) (node (lf 100949364644900102929465414) (lf 1008898681950552104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 6272631650169745866760) (lf 7584194637) (lf 7584194637))) (node (node (lf 999903581552427150) (lf 3211625) (lf 9003074071839315427408) (lf 999903581552427150)) (node (lf 66524816023577) (lf 12214255662) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 1044913185855340558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97318121824421) (lf 13423370312) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216607263) (lf 139654083887216) (lf 69823216607263) (lf 69823216607263)) (node (lf 761933) (lf 9150593979034708475980) (lf 761933) (lf 761933)) (node (lf 66528306077753) (lf 7010528450110397169700) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9597689991) (lf 1157561459784024256) (lf 8707718980185845383210) (lf 9597689991)) (node (lf 61027123585063) (lf 900827140072210486) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147973) (lf 918821190502826014) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 116010422599730) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1677893651) (lf 3375425) (lf 8560226100085774745656) (lf 1677893651)) (node (lf 65424767508519) (lf 105563317338136) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191291231262545068174) (lf 9371954888128416448552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 792708305234821128) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1400995) (lf 3359091) (lf 1400995) (lf 1400995)) (node (lf 9150449853405433495704) (lf 116560447045686) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728663) (lf 7379562422871689527354) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 936838887815544852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101716705222793) (lf 16644595832) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356260921) (lf 7379454317788934766616) (lf 35738356260921) (lf 35738356260921)) (node (lf 17248821465) (lf 1044957718224109576) (lf 17248821465) (lf 17248821465)) (node (lf 141303956185273) (lf 1153019372147982372) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 79791760605869319544422404) (lf 3244303) (lf 855780690384879664) (lf 79791760605869319544422404)) (node (lf 11216124826914795126824) (lf 1080971125435793466) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8560226109437932765320) (lf 7822257243650597011486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 129757338239036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546503) (lf 3391821) (lf 1044942872669356092) (lf 10671546503)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858317001) (lf 1008906378532012078) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 7674701293364533772296) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88859811120685952419553314) (lf 3383707) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 137451504287914) (lf 113262583201856) (lf 137451504287914) (lf 137451504287914)) (node (lf 8120901705) (lf 9371954898024021098554) (lf 8120901705) (lf 8120901705)) (node (lf 66528306045013) (lf 97860561813524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 90068884532267569981440010) (lf 954846689523949592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12953526449) (lf 7379517368183718068248) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 122607894986772) (lf 1892515) (lf 1892515)) (node (lf 17114816755) (lf 1153025969217847332) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597575) (lf 141304358985975) (lf 855775192826740774) (lf 1597575)) (node (lf 97318390292645) (lf 1080971123556745246) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 9371846792941266337816) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 140751649669156) (lf 15638241477) (lf 15638241477))) (node (node (lf 1400971) (lf 3211559) (lf 1153051258790969392) (lf 1400971)) (node (lf 1089973376418857106) (lf 1117002666804314147) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12249124504285802504260) (lf 9150539910550412492830) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040960235) (lf 140753327775852) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080595979) (lf 3408225) (lf 9002893917958615629886) (lf 2080595979)) (node (lf 66524816023607) (lf 11543101484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990867) (lf 1117004865827602478) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8707628892800135020558) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 57728185999399) (lf 12214255651) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356146207) (lf 123159127523406) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 9372062987713613070400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 140753863868436) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221568645) (lf 141304358969537) (lf 1153019372550635562) (lf 13221568645)) (node (lf 26941189316623) (lf 109955994992675) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 6715371534432717832222) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1004403883784994864) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105864873598986) (lf 3359031) (lf 1153055656971763762) (lf 9961593105864873598986)) (node (lf 7852204069) (lf 1080987066810892384) (lf 7852204069) (lf 7852204069)) (node (lf 100949364644899552838074382) (lf 7084369471799921393704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 7674584199774221926408) (lf 7315693613) (lf 7315693613))) (node (node (lf 12953313433) (lf 3178861) (lf 1153051262549065832) (lf 12953313433)) (node (lf 136902151184567) (lf 13690830894) (lf 136902151184567) (lf 136902151184567)) (node (lf 778263) (lf 7822320307239519846454) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 140747018305550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101716705222823) (lf 13825065027) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117047) (lf 6862900447727854010392) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 9150593983432754987092) (lf 778271) (lf 778271)) (node (lf 13872496543862660726840) (lf 8781415881189735350308) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 9003074050948594499626) (lf 10134610055)) (node (lf 1450033) (lf 1008913531129298998) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 1144001175226794014) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 1004407182856798264) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 46730922074117) (lf 3506497) (lf 9003056044246666379320) (lf 46730922074117)) (node (lf 93694038668630720082395158) (lf 116558433779736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 918828887084220460) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1153018270757289992) (lf 1957999) (lf 1957999))) (node (node (lf 6778363941) (lf 3424633) (lf 6778363941) (lf 6778363941)) (node (lf 34638710399019) (lf 139650191573046) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 9150449853951027707962) (lf 2023623) (lf 2023623)) (node (lf 111830139851395719213236274) (lf 1098968476816801812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6789194545579406164104) (lf 17047249022) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806208975238779568176) (lf 9150341748868272947224) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 950357387439915022) (lf 876645) (lf 876645)) (node (lf 9445854497302812360888) (lf 8707691955289546227748) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 110511187370119) (lf 3408153) (lf 1062946276330930224) (lf 110511187370119)) (node (lf 132503030833321) (lf 1116999922454822970) (lf 132503030833321) (lf 132503030833321)) (node (lf 1663051) (lf 7379562407478526738462) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 134155384815676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 3539279) (lf 140750642249788) (lf 1253401)) (node (lf 100617327796375) (lf 131951999451166) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178595529) (lf 918836583665713198) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 8707800026287440527368) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 127005875314855) (lf 3506559) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575931) (lf 136352327729216) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 9150485886046581620800) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 101159096746004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 837764100167843978) (lf 1080953530968047640) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1153027620231119024) (lf 9150404799263056248856) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 129756532932628) (lf 1990851) (lf 1990851)) (node (lf 16846250171) (lf 8781713118765142343716) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 90119) (lf 1711434936395595836) (lf 8707628905994274553894) (lf 90119)) (node (lf 1417261) (lf 756694358199435294) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 8855274908481676066840) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1004396186398179364) (lf 7315726437) (lf 7315726437))) (node (node (lf 756688309476966532) (lf 3408159) (lf 9002866888664269963312) (lf 756688309476966532)) (node (lf 131954281685164) (lf 954870336271843392) (lf 131954281685164) (lf 131954281685164)) (node (lf 13758980235) (lf 9371810767442782191646) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1004417078864248894) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10330573028832560988168) (lf 3473749) (lf 140751447654460) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 100066832859176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 1008911876090232878) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 78069352267790) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 8486322021408760414342) (lf 13087473688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532541) (lf 123158724870216) (lf 532541) (lf 532541)) (node (lf 15101272217) (lf 9371864829330008408128) (lf 15101272217) (lf 15101272217)) (node (lf 1117027414004498644) (lf 114354578489364) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1597587) (lf 141304358887615) (lf 1071947978161750054) (lf 1597587)) (node (lf 15906218155) (lf 878307491728326696) (lf 15906218155) (lf 15906218155)) (node (lf 8412670170696942895236) (lf 9371873814539030609944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 122606687060006) (lf 16443547845) (lf 16443547845))) (node (node (lf 1417355) (lf 3195179) (lf 9002839868166017318962) (lf 1417355)) (node (lf 7852204083) (lf 1117004865827602467) (lf 7852204083) (lf 7852204083)) (node (lf 14027432133) (lf 9150666011339979096094) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 6272532570977943535624) (lf 16040943819) (lf 16040943819))) (node (node (lf 10551960982613777399830) (lf 3539297) (lf 1153035866970128452) (lf 10551960982613777399830)) (node (lf 4362543129) (lf 112161729380396) (lf 4362543129) (lf 4362543129)) (node (lf 102762089264516544363790356) (lf 1144037459110920238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 7010564466812788293646) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31338833158153) (lf 12482797626) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705591) (lf 131955623329876) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 8855446071655795523656) (lf 2056395) (lf 2056395)) (node (lf 17114783987) (lf 747687702123823140) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 141303956250817) (lf 882798990016872490) (lf 1006706695)) (node (lf 34637770743847) (lf 136350381572142) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259970569) (lf 774706000413687838) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1044957720908464176) (lf 16040911047) (lf 16040911047))) (node (node (lf 113259295359110) (lf 3359035) (lf 1071957873766400056) (lf 113259295359110)) (node (lf 7852040213) (lf 1144050657881211000) (lf 7852040213) (lf 7852040213)) (node (lf 114912858267791) (lf 9371783751342576058408) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 747672308961034248) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 123158188507288) (lf 3162479) (lf 123158188507288) (lf 123158188507288)) (node (lf 136902151184553) (lf 16643981358) (lf 136902151184553) (lf 136902151184553)) (node (lf 1777875) (lf 9150512902146787754038) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 1153055654555844622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 128104447402121) (lf 15033172035) (lf 128104447402121) (lf 128104447402121)) (node (lf 864796144299327646) (lf 8264852997332330070040) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 8707655926492527198244) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 828759092486406192) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 918841538850160698) (lf 62125695688745) (lf 62125695688745)) (node (lf 128106595131529) (lf 8264961087021922041886) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 116011227922492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3691241495) (lf 3227973) (lf 936853181466918972) (lf 3691241495)) (node (lf 101717107957927) (lf 92369580261406) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843434569) (lf 8265060173910305767468) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438094895) (lf 1153022668803866632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1026915284316102818) (lf 3375485) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911276715) (lf 116560715481146) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 9371846811632964010042) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 93462515236884) (lf 16846315699) (lf 16846315699))) (node (node (lf 8560118009301034107016) (lf 837759151089598488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1441187618913452080) (lf 900803493190025240) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 1071979316391034894) (lf 1925349) (lf 1925349)) (node (lf 2056315) (lf 936838887815741476) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 8560081975002093977638) (lf 1138821)) (node (lf 33538124898341) (lf 878301993499017246) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 8265006119719660945432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1004403882979688484) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294652502150) (lf 3522847) (lf 8560226095687728234544) (lf 900812294652502150)) (node (lf 92487031319406406267060242) (lf 1116999922857476160) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1679437) (lf 9150485867354883948574) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 140751649931332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 101715094462601) (lf 3424599) (lf 140753058463804) (lf 101715094462601)) (node (lf 1515577) (lf 112161460944936) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 918844280247222318) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 8707601871202370748430) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31338833174565) (lf 11274838056) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244535) (lf 113263388508236) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 9371873836529263165504) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 17180360724) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483101701) (lf 9445881521099734106334) (lf 792726996932493354) (lf 2483101701)) (node (lf 15906218149) (lf 918841537910636588) (lf 15906218149) (lf 15906218149)) (node (lf 13893181639) (lf 9371900836136794882072) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 1004399485335765034) (lf 1892455) (lf 1892455))) (node (node (lf 1679533) (lf 3359023) (lf 1062947375842558002) (lf 1679533)) (node (lf 3422855189) (lf 1008922875703066708) (lf 3422855189) (lf 3422855189)) (node (lf 1695823) (lf 819747494782418984) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 74770817384456) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546511) (lf 3309923) (lf 8707908152260916215888) (lf 10671546511)) (node (lf 8120639513) (lf 131952938975276) (lf 8120639513) (lf 8120639513)) (node (lf 118761551708356) (lf 8264979114614571089974) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507192107185) (lf 855761998687207438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 57728186064937) (lf 13087801408) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638307647519) (lf 136354475212896) (lf 34638307647519) (lf 34638307647519)) (node (lf 794717) (lf 8265096220299510841420) (lf 794717) (lf 794717)) (node (lf 16577781943) (lf 6567806592340562624548) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 1157564758855778496) (lf 1071950177185005610) (lf 2617368583)) (node (lf 61027123585067) (lf 864791194952532022) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135164195684672269221896) (lf 837756396002197534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1099000916437008432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3522875) (lf 8560145035292481929272) (lf 1204243)) (node (lf 31339772796967) (lf 10200924184) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405532717199) (lf 8855364989270316662824) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 7674611221371986198536) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 417827) (lf 3457393) (lf 417827) (lf 417827)) (node (lf 1116998273120780456) (lf 109963377180726) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777815) (lf 9371900852629469298742) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 801730896981164052) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101716168319113) (lf 16643981347) (lf 101716168319113) (lf 101716168319113)) (node (lf 1144019871287656606) (lf 6715371531134182948888) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 1004399483054063624) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641238713) (lf 7231925407792333471780) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 40134926082057) (lf 3326217) (lf 8707691961886615994416) (lf 40134926082057)) (node (lf 62126769446957) (lf 1008908582051905594) (lf 62126769446957) (lf 62126769446957)) (node (lf 128107668906121) (lf 7379535385880762466334) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 122609505796156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282175639) (lf 3424585) (lf 1098982770468175932) (lf 12282175639)) (node (lf 105015777091735) (lf 102265185058846) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192781) (lf 837769590141796398) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567638062) (lf 1062924286098374664) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (node (lf 104466155454634) (lf 139650460008506) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510288969) (lf 8265096210403906191418) (lf 6510288969) (lf 6510288969)) (node (lf 958579) (lf 1062946276330831892) (lf 958579) (lf 958579))) (node (node (lf 90068884532267570048622626) (lf 918841536568459288) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12953575601) (lf 1116976278525034520) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 116009885581332) (lf 1925351) (lf 1925351)) (node (lf 1007675) (lf 1098968476816998436) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 828753594928267302) (lf 1138823)) (node (lf 59926672416805) (lf 1008895937332641822) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840344261) (lf 7822320290746845429784) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3309861) (lf 8781695110963702595632) (lf 2885902347)) (node (lf 837769598262853778) (lf 954873085252239432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100344827939109294114947140) (lf 9371864810638310735902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1099005866588143720) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428007049) (lf 3440987) (lf 1099009158747635772) (lf 119309428007049)) (node (lf 8120639543) (lf 131952670539816) (lf 8120639543) (lf 8120639543)) (node (lf 942163) (lf 1117002666804314158) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 1153012773601722382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26940786663433) (lf 1335342) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211759) (lf 136353133035596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007691) (lf 9150593972437638709312) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 1099008059235991572) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 1153018273038991402) (lf 4630814725)) (node (lf 26941189349391) (lf 102265520603182) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893165191) (lf 9372026936926361485336) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 122606955495466) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3326257) (lf 8707718984583891894322) (lf 43433863667727)) (node (lf 4094107669) (lf 1117009268907638868) (lf 4094107669) (lf 4094107669)) (node (lf 100948774286038799349235726) (lf 1080956277062221864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194605) (lf 6493992579054663139336) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302681) (lf 3228009) (lf 1153051260938453072) (lf 1302681)) (node (lf 66524279021593) (lf 12482723886) (lf 66524279021593) (lf 66524279021593)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 1062927584633257998) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101716168335525) (lf 13690830915) (lf 101716168335525) (lf 101716168335525)) (node (lf 96114251522628260181950494) (lf 139654620758136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794719) (lf 9371954907919625748556) (lf 794719) (lf 794719)) (node (lf 13872496543863466164312) (lf 7674611236765148987428) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8707800044979138199594) (lf 10134560903)) (node (lf 61026049777679) (lf 918841538581725238) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 954849988058660894) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1098994319501459506) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46730922074131) (lf 3408193) (lf 8707800052675719594040) (lf 46730922074131)) (node (lf 34638307680295) (lf 109961363914776) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297806) (lf 9372026945722454507560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 7674638242969750470664) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1466531) (lf 3252619) (lf 1466531) (lf 1466531)) (node (lf 1116998273120665752) (lf 123157516910646) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1827015) (lf 7527136375461634375738) (lf 1827015) (lf 1827015)) (node (lf 9445818464107209818288) (lf 1044925280483049492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 128105521225897) (lf 17046683683) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738356260913) (lf 7527028270378879615000) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821457) (lf 116008006352910) (lf 17248821457) (lf 17248821457)) (node (lf 141303956054201) (lf 828752495416639524) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 9740205152083657170950) (lf 3293455) (lf 882802288551755824) (lf 9740205152083657170950)) (node (lf 11216124835161333678120) (lf 1116994970222805027) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8560262138234951729288) (lf 8264979101420431556638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 130856044576828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282224791) (lf 3359055) (lf 1062957271447273532) (lf 12282224791)) (node (lf 105015642841255) (lf 113260301500446) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573325) (lf 1144014369366392878) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 1153025967338799112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88859811084653856798556166) (lf 3408255) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126004372998078634) (lf 116561118134336) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 7600959383852160712768) (lf 5973286937) (lf 5973286937)) (node (lf 8121131093) (lf 1071954575231434772) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815948431499) (lf 954870333587488792) (lf 102815948431499) (lf 102815948431499)) (node (lf 141300197695665) (lf 7822239225953552613400) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 14160461844) (lf 1990891) (lf 1990891)) (node (lf 17114816747) (lf 8707800041680603316260) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204363) (lf 141304358985967) (lf 882796790993616934) (lf 1204363)) (node (lf 11879686315) (lf 1116982328389730334) (lf 11879686315) (lf 11879686315)) (node (lf 117111747289221) (lf 8265060162915189489688) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 140752454975524) (lf 15638241445) (lf 15638241445))) (node (node (lf 1663115) (lf 3227943) (lf 1153055656837546032) (lf 1663115)) (node (lf 8929061901273685835922) (lf 1117002666804314179) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724082885) (lf 9371900839435329765406) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 140753327874156) (lf 16846266603) (lf 16846266603))) (node (node (lf 3959676955) (lf 3440993) (lf 1153049060707205182) (lf 3959676955)) (node (lf 31339772715033) (lf 100067101294636) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 954876376337989678) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 792711603769704462) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 57727112241161) (lf 12215148598) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 131955220676686) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 6272640672762163413028) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1351813) (lf 141304358904033) (lf 828755793951522858) (lf 1351813)) (node (lf 61026184060967) (lf 109955995164718) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 6862945487022662680606) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 116010288382000) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873598982) (lf 3408183) (lf 855785088431390776) (lf 9961593105864873598982)) (node (lf 7852204053) (lf 1117015863829921888) (lf 7852204053) (lf 7852204053)) (node (lf 114912858300615) (lf 8264961092519480180776) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 8560027915313891016712) (lf 7315497005) (lf 7315497005))) (node (node (lf 15101075615) (lf 3195245) (lf 1153055660595642472) (lf 15101075615)) (node (lf 101717107875993) (lf 13825065006) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 8265042165009354391606) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 8781505941087655018510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 97318121824393) (lf 13826023502) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911309471) (lf 7084261376612771282968) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423)) (node (lf 13872496542763149099064) (lf 1153014974101405732) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 1153051258388316202) (lf 11208351879)) (node (lf 26941189365801) (lf 1144014371850010678) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035269) (lf 6863008537417445982238) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 950367285863284792) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704458261) (lf 3522881) (lf 9003074058645175894072) (lf 5704458261)) (node (lf 93696104730989123407855654) (lf 123155503644696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523156041) (lf 954857684640055340) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 801715504489578504) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 7822320309438543102010) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 140748494503956) (lf 16577896691) (lf 16577896691))) (node (node (lf 8560118009301034123428) (lf 734173610880778264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806208975238779568176) (lf 7822194189957278826520) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 116008006680590) (lf 876647) (lf 876647)) (node (lf 9445854497302812229816) (lf 9002839860469435924516) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 110512261111943) (lf 3424537) (lf 1071953475719888944) (lf 110512261111943)) (node (lf 132504104607917) (lf 1144016570873266234) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302231115) (lf 7527136360068471586846) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 17180549180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 31337759285257) (lf 3293521) (lf 1044949469739221052) (lf 31337759285257)) (node (lf 105015642742935) (lf 136350046027806) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353743) (lf 1008908577555300398) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 9002947931467330224136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 127005875298439) (lf 3539327) (lf 127005875298439) (lf 127005875298439)) (node (lf 4094124077) (lf 139650862661696) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9371846814931498893376) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205973) (lf 1062950674377408532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1053944578930204834) (lf 1080971123154092056) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 565315) (lf 9371765728147973521432) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 17181597716) (lf 1990819) (lf 1990819)) (node (lf 1144052310303654074) (lf 9003074047650059616292) (lf 1144052310303654074) (lf 1144052310303654074)))))) (node (node (node (node (node (lf 155655) (lf 1711434936395464764) (lf 6789194543922755797030) (lf 155655)) (node (lf 26941055131685) (lf 878294296917508126) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 9150422813661565763608) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 950356289404665892) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3440927) (lf 1153025970023153712) (lf 900803497552822404)) (node (lf 131954281685160) (lf 1008913531800387648) (lf 131954281685160) (lf 131954281685160)) (node (lf 15772278987) (lf 7822320294045380313118) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 1062972120357503038) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10330573028832560971784) (lf 3490133) (lf 1062977062656868412) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 102265856147496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 1080969471201902638) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262788341966) (lf 6272631653468280750094) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1035927981061849222) (lf 10940039198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362575917) (lf 131954818023496) (lf 4362575917) (lf 4362575917)) (node (lf 16711885001) (lf 7822347334334842257472) (lf 16711885001) (lf 16711885001)) (node (lf 134706416615636) (lf 129749620326420) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7158066364012550996100) (lf 140204578889919) (lf 140748628918310) (lf 7158066364012550996100)) (node (lf 11879686309) (lf 900827139132686376) (lf 11879686309) (lf 11879686309)) (node (lf 8412670172895966150788) (lf 8265096191712208519192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1044957720237375526) (lf 16443547813) (lf 16443547813))) (node (node (lf 1679499) (lf 3244331) (lf 1153022671622438962) (lf 1679499)) (node (lf 4094058533) (lf 1117004865827602499) (lf 4094058533) (lf 4094058533)) (node (lf 15906513101) (lf 9372026940224896368670) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 639585917903945736) (lf 16040943787) (lf 16040943787))) (node (node (lf 10551960982613777399822) (lf 3162467) (lf 9003056050843736145988) (lf 10551960982613777399822)) (node (lf 8120705081) (lf 113261241024556) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632852) (lf 1144050653250650158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 828740400788733966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 57728185999397) (lf 13087752250) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576082975) (lf 136353669906516) (lf 34638576082975) (lf 34638576082975)) (node (lf 137453853360330) (lf 9150593976835685220424) (lf 137453853360330) (lf 137453853360330)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543577607) (lf 141303419248833) (lf 936842186350624810) (lf 1543577607)) (node (lf 25841409253391) (lf 139648916504622) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 6862963501421172195358) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1062965522348212272) (lf 16040911015) (lf 16040911015))) (node (node (lf 113260302033034) (lf 3391803) (lf 1098979471933276216) (lf 113260302033034)) (node (lf 11363716799950966112276) (lf 86871619387416) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 131405666967695) (lf 9150449844055423057960) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 7674593206973476683784) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 303139) (lf 3211631) (lf 303139) (lf 303139)) (node (lf 136902151184537) (lf 17046683694) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827033) (lf 9371873831031705026614) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 747687700647411732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101716705222821) (lf 15033983072) (lf 101716705222821) (lf 101716705222821)) (node (lf 1144019871287689398) (lf 8855148807692109463576) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 12986944728738600517712) (lf 9372026976508780085344) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283625) (lf 1153018272636338212) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1122313) (lf 3211529) (lf 7010591507102250238000) (lf 1122313)) (node (lf 62126769446959) (lf 927843788759089210) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668971721) (lf 9150404802561591132190) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 122608297689148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893331) (lf 3293509) (lf 1044939574134423612) (lf 10268893331)) (node (lf 101717107957911) (lf 94568603549726) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192783) (lf 9150512896649229615148) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834702) (lf 882780298319200264) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001528610995) (lf 123157785346106) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 8265060181606887161914) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 1062942977795899412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400875) (lf 900809545872900120) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 918817891967942680) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 140751649488910) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 1044925280483246116) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 69826975227967) (lf 1153018272770555942) (lf 1204357)) (node (lf 59926403964965) (lf 837759151492251678) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 9150449835259330035736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 116009483075620) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294652502148) (lf 3178789) (lf 8707800048277673082928) (lf 900812294652502148)) (node (lf 102816619585683) (lf 1144019869408149568) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388921925) (lf 9371846796239801221150) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052578913616040) (lf 140752455336016) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12416393353) (lf 3490135) (lf 1071986461069115452) (lf 12416393353)) (node (lf 4362543159) (lf 113260972589096) (lf 4362543159) (lf 4362543159)) (node (lf 1080987069898653896) (lf 954873077803057198) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 1153011674090078222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 22542605918217) (lf 11544059948) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244527) (lf 116561923440716) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007709) (lf 8265096213702441074752) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 140750239547412) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630585349) (lf 9445881521099733975230) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 1062946280693907620) (lf 1080971124496269356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503794375) (lf 8855446045267516456984) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 950357389318963242) (lf 7449944167) (lf 7449944167))) (node (node (lf 112161729888388) (lf 3178801) (lf 1071954575231516722) (lf 112161729888388)) (node (lf 7852154917) (lf 1008922877850550356) (lf 7852154917) (lf 7852154917)) (node (lf 61028331806735) (lf 918826688060964904) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 936823494652624904) (lf 1941613) (lf 1941613))) (node (node (lf 12819095703) (lf 3342691) (lf 8781695128555888640080) (lf 12819095703)) (node (lf 35737953443865) (lf 136350985551916) (lf 35737953443865) (lf 35737953443865)) (node (lf 134154915848402) (lf 7600923349557583544374) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419363561) (lf 882783596854083598) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 57727649128457) (lf 13422362659) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672815) (lf 139653010145376) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 9150539935839179931724) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 6789167521225479897124) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 1157564758318907584) (lf 1098971775351881770) (lf 2617434119)) (node (lf 61026049810447) (lf 900819985864507427) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 864777994169073694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 140751649767472) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3244351) (lf 8707718987882426777656) (lf 12013723795)) (node (lf 34638441930791) (lf 100065759117336) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405532684431) (lf 9371873823335123632168) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 8707628889501600137224) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1351843) (lf 3482023) (lf 1351843) (lf 1351843)) (node (lf 1116998273120780440) (lf 112162400469046) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728711) (lf 9150593966940080570422) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 828752495148040212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 128105521160357) (lf 16644333688) (lf 128105521160357) (lf 128105521160357)) (node (lf 1144019321196298398) (lf 6862945483724127797272) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457315920) (lf 1004403881100640264) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905641107641) (lf 8560090981101837107236) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9740061028098481635332) (lf 3162383) (lf 9002839867066505691184) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 1008913531397734458) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262142083443769540) (lf 7527109338470707314718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 127557509644348) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3457353) (lf 140750239547452) (lf 10671546515)) (node (lf 135802505339063) (lf 105563719991326) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192777) (lf 864791188308672558) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332299202606) (lf 1071931485487333384) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (node (lf 137451705688242) (lf 109964048269376) (lf 137451705688242) (lf 137451705688242)) (node (lf 8120967257) (lf 8855446063959214129210) (lf 8120967257) (lf 8120967257)) (node (lf 8121131093) (lf 1098975073886666772) (lf 8121131093) (lf 8121131093))) (node (node (lf 90068884478223274941366282) (lf 954846689523687448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197744817) (lf 1143997876691910680) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 116010288283668) (lf 1990887) (lf 1990887)) (node (lf 8523833459) (lf 140748494700580) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204359) (lf 14093884494345342271550) (lf 8560118003799113007142) (lf 1204359)) (node (lf 59927477755949) (lf 1008913529518686238) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377215173) (lf 8265042148516679974936) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1062965521542905892) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033517067) (lf 3326245) (lf 8781713125362212110384) (lf 5033517067)) (node (lf 1089973376620322978) (lf 1008916280780783688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12249052440094493458500) (lf 8265096195010743402526) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960491) (lf 1099008065611399276) (lf 7449960491) (lf 7449960491))) (node (node (lf 972878684850667656) (lf 3318163) (lf 140753461166140) (lf 972878684850667656)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 1144024264971190318) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 765690006005432334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 57727649128487) (lf 548910) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356211743) (lf 139651667968076) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 9371954901322555981888) (lf 614427) (lf 614427)) (node (lf 7986896951) (lf 140753326931988) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1122437) (lf 141304358969585) (lf 801734196187250730) (lf 1122437)) (node (lf 61026184060971) (lf 105564055535662) (lf 61026184060971) (lf 61026184060971)) (node (lf 15503777927) (lf 9372062965723380514840) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 1062965521945559082) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3162419) (lf 1153025970157371442) (lf 9961448981879698046982)) (node (lf 7852236857) (lf 1144030864524427348) (lf 7852236857) (lf 7852236857)) (node (lf 100949364644900102929465358) (lf 1116985074618056744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 6567779555349635563528) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1581215) (lf 3309929) (lf 1153055658985029712) (lf 1581215)) (node (lf 106115288719529) (lf 12885426222) (lf 106115288719529) (lf 106115288719529)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 141303419363505) (lf 1071934784022216718) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 92919941079177) (lf 13691805772) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691405495) (lf 711652307095502872) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 9150539936938691559502) (lf 778319) (lf 778319)) (node (lf 13872496543863466164280) (lf 8560054952304818077732) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8707908131370195288106) (lf 11208302727)) (node (lf 61027123585039) (lf 954870335600754742) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107132035271) (lf 1008893184392413214) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 116010825252920) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704425491) (lf 3440961) (lf 1153035866164822072) (lf 5704425491)) (node (lf 30239992635415) (lf 112160387203096) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781650092566125265038) (lf 864785690750468140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 8560081958509419560968) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020234789) (lf 3375481) (lf 3020234789) (lf 3020234789)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 7822284280641524072506) (lf 2023647) (lf 2023647)) (node (lf 9445818464106941382832) (lf 1062939679260966932) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 128104984289417) (lf 17046986878) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356228145) (lf 7822176175558769311768) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564909264) (lf 950349690858405902) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 136904835801273) (lf 7674674287159932289060) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9740205152083657170948) (lf 3326223) (lf 936845484885508144) (lf 9740205152083657170948)) (node (lf 11216124835161333661736) (lf 1116994973108994106) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8560262142083443769480) (lf 9150422816960100646942) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 130856849883196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282159239) (lf 3440975) (lf 1071964470836232252) (lf 12282159239)) (node (lf 105015642841239) (lf 116558836432926) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595533) (lf 864793387331960878) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 9002893888271801679880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88859811120682653817520134) (lf 3441023) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575931) (lf 123158187999296) (lf 4362575931) (lf 4362575931)) (node (lf 8120901657) (lf 7822320312737077985344) (lf 8120901657) (lf 8120901657)) (node (lf 958565) (lf 1098976173398310932) (lf 958565) (lf 958565))) (node (node (lf 129205167038635) (lf 1008895936929988632) (lf 129205167038635) (lf 129205167038635)) (node (lf 17248559289) (lf 8264961083723387158552) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 14965768212) (lf 1925315) (lf 1925315)) (node (lf 17114816699) (lf 1153035864822644772) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1335435) (lf 141304358985919) (lf 936839987327369254) (lf 1335435)) (node (lf 130304007577771) (lf 1144003926154002462) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172896167502018) (lf 9150503878454858579992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1004399485067329574) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3309863) (lf 828760191998033970) (lf 11476787339)) (node (lf 4094107699) (lf 1117002671837872200) (lf 4094107699) (lf 4094107699)) (node (lf 14027432139) (lf 8855446048566051340318) (lf 14027432139) (lf 14027432139)) (node (lf 15906726091) (lf 140753461993582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1302559) (lf 3473761) (lf 1153051259730493502) (lf 1302559)) (node (lf 66524279136297) (lf 102266124582956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 1008922871206674478) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 7010555459613533536270) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31339370061861) (lf 12214362166) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956063) (lf 136353267253326) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 9150503904843137646664) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 6494001601647080685604) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1613957) (lf 141304358904001) (lf 8707691958588081111082) (lf 1613957)) (node (lf 34637904994319) (lf 116561319460910) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729796874309) (lf 8264898036627138740254) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 122607358148656) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3424567) (lf 936849882932019256) (lf 113810124955787)) (node (lf 4093943829) (lf 1144037463741677664) (lf 4093943829) (lf 4093943829)) (node (lf 131405666967755) (lf 9150404808059149271080) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016382146554406048989228) (lf 8707601867903835865096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1581209) (lf 3244397) (lf 1153055660864077932) (lf 1581209)) (node (lf 136901614297257) (lf 14227767342) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 9371846809433940754486) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 9002866869972572291086) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 128104984289447) (lf 14228414548) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866551) (lf 7379409281792660979736) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 9150666041026793046100) (lf 1827023) (lf 1827023)) (node (lf 141303956300021) (lf 6789194542823244169252) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13355835527) (lf 3326211) (lf 1153055656434892842) (lf 13355835527)) (node (lf 35737416622125) (lf 900822190994817082) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 7084369466302363254814) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 1044957721445335096) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 3547567) (lf 1153051259327840312) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 131951596797976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 1080958476085477420) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 7674647250169005228040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95119098552453) (lf 3506553) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638576115755) (lf 109963645616186) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 8265042167208377647162) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 801731996492808212) (lf 16846332147) (lf 16846332147))) (node (node (lf 8560081976655523119240) (lf 878288798956634136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1441187619047702584) (lf 8264916047727113371672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 122605076447246) (lf 942183) (lf 942183)) (node (lf 9187586568371679461560) (lf 1153022670682914852) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 92919001325701) (lf 3490073) (lf 1098975073886765104) (lf 92919001325701)) (node (lf 132504104607913) (lf 900827140743299136) (lf 132504104607913) (lf 132504104607913)) (node (lf 5167996939) (lf 7822284265248361283614) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803241) (lf 17181597756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10330428896601853558792) (lf 3375445) (lf 1062963868517138492) (lf 10330428896601853558792)) (node (lf 135802505322663) (lf 139648580960286) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 1080966172666970158) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 1153035862943596552) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 819747502366670982) (lf 1335363) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 499771) (lf 112163608428616) (lf 499771) (lf 499771)) (node (lf 14564368537) (lf 8265060184905422045248) (lf 14564368537) (lf 14564368537)) (node (lf 1117027414004498644) (lf 1098979471933243412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1053936882281627786) (lf 1116982327987077144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 581699) (lf 7084387477402337886232) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 17181696020) (lf 1597603) (lf 1597603)) (node (lf 8255348845) (lf 1153051257985663012) (lf 8255348845) (lf 8255348845)))))))
set_option maxRecDepth 524288 in
private def p41653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c444cc89912c22192324c64b0c921582927c6a70e0149363fb922b8f5620ba75dc1510c963aea3f1c1510fc60bcc2b0864b24551f8e0a88181069a1e843f1524b8bf217b402b8182a493257c43fc92310fd491e30b8686a48b18643434eaf9d5e2242914c2cf0c6a48a2901c6412405490e2c38560a3a3191c35391d1030d490635081fca47f17d4368523d8d2e093c04981eea47719040df8ecca473028426592378186016c2b0519d8a92152c8ce52358c761c02919c093048e07ba918c73707de0a1a917c7a3245b161c34187dea457018c0c15229828e06341298172a44f027c0ff522582aa1d8414c522382aa1d9414c48e7922e239a910cec7111d487e0aa85e70531487625185a6a43712842d35219843a026c0fd521787ce0a1a90ac431004d484e1fe8521081d48460aa8017053107ae11a8093028e081c0f5520f8c321d843e68780a41b15ec2b0520b8c321a22904c7270d113aee03181848fc7192c2b0468f8d1e3aea3edc7db0a961f8a903c8b3126b255449a52058d361b42901c05d030d480624691dca3ff20a438051fd92e6255a8fdc8a710b646d28fcc05d03fe17b40c351f78e2a196a8fac955127d09d676a8274884f100c2548426a3e70ff43098521082122de4b088b691030414431c863110147c630e875882d3053c30e8168a3d7053c0b451e98806109a77ec0630ac13bce31d86889dc718ec3434edf9d5e24f2766c05d03053abe4b188b0928705fc0c080150bda080a42bc62702cb053c0b2468f90ae3abc347814f04423b344a18edf23d23b8c774835706b63bcc17182970ec247c477e494384423b34757868f06ba3ba2430c86112853b1e4b088989d5f052476391f3036a47aa42bc8571d5d47ce0a591e31d99058e0a78162a3c708848f14163840a058a347c68f23aa3bf477491f185863aba8f7c14f008218a40b451d5829e189c01e8168913b18ec3e3868690ab215444c485b90b62272497c5e110c224ba347c68f1dbe3ba41548eaea38f101402f84cf0c8a10e2347c68f1d5d46f634a81ec9df71b3c77cc69d0d3e169a76ac89912c222ba0bec601004e05f430080270f5a229607b83088d1f06248e38ed50d1e3b3442b8205044605847748efb056a0b0c7718efd036a073c3b08ec71df218cc302871b114a0d94779823907aa09c4459885b126a196c3d78780914b1d840a78297067e1e0242bd1bd02d51a3e8e38ed5029e2294347820b1df600f48ea468f90ae0b2445291bb1dfa0af477181cf1df2079c8e381b50d1e062476a816b0c463bec34a871b03da228e451885590aa47b6457827282d7053c01e816aa377053c313876102d6003c14c48a582c246ec4528ee29dff1d843c048a59dd20b0c77e87610f021f2c77f485783ce06248e391ed040a46ec77181b5039e3b1c3478ef90c6605cc44d8857114a07b434a822d1df547b68f691bb1dc547b60f38189238e3b540a781b5039e3b1c3478ef90c6605cc44d8857114a00f40b586231df61a5410581eca38f089c8e391eb9dc647a68dd8eaea3cf226c8f2c9631149474e0d9814f23ca059c2f185e523a54796005800d030617b40ff51e3829e058e01e8162a3c31a840ff51df8e861b4266bc14f02d532ae66b827f1955477620180410c52108a8edc403008218a421251d9829e18740b251d792c2228a8eac62302d5474e0c191d1802a07fa8e7c58908ed47362bd852ea397255447251c98ec20a6a8e3c03d038e47160a78162a387053c020862902cd470649f889392aa224a8dfc6ab014608028dec6271dfa0b0c77451bb856a3ba2495c85b125617828dcc09f236f1a9c0ff46d99146258449d46d58daa179436c51b5829601341238174819325cc44140c7818e00540644ebb9d763ba415f8eaea36346d48d884eb09ba2e728dad1b1170e13845c04bcd86620c6c1998bcca3671de45d351ada35a44f28d8cb8d172613945bf51af809218cc0ba51ada27e1c348a051ab9af60c9460c51a98146169a8d3c7610c321dfa8d2c5470a8a02842d351a3813e1a8410151a187c6467e4ad895d11ad46762de85d30ba220b42d284d091df253c477468f9d8e3b541188ecc8d1b1a3c2f1868ca3371d341434ebd832e062c75e51998b7a13d424084d2a2f316fc8bc4f9d8292051c0a58f9ca32f1a9c38151958d5207fa86cd1950e3e1c7486c5195a0d61c64836519386e611e63fd87f90c0111ce23c854908e546460a7862902d5463e41188508d471a9435185a6a31b121c2d386a309b1462e2c48116a313246c331c9691201198633185d90cc1461e4b4891aa30b122426c5183829e05440f0481b8b82158440d85a6a30317042b0917f904e169a8bdc5810b7a13e48bd88250bad14ee2a0853b102545f62df842d090213cc269517b8b7a13e48bcc42d09ad45de21685bd09f2134a8bac7f7106145ce2de84ff0bad45c624084aaa2df1fdc3b2829a8e0f1a9c10147058e0e17b4382516d910625cc43c516b8f560f2a8b4c81322cf222c491897aa2cb15843d68600a2c707fc35491618d56169a8afc62f0d2e1baa8aec0ef0265456e30c8684a2b30c9c8abc37707bd455614582dea2a715dc19087b8a2a30e5c8a4514f8e261c3c883514d8b6a15942d485caa297452c19283131a6d452e607830f17f545260728124a28f15c42e35145813a169a8a1c14702b9) (q (ReplayFast.packedGroup 6 0xa6a14ec15505390a660aa8298852b055414a429782aa0a5a417c5c1105d20ce2e08832a73f0ef499c52e78f4a4b9a91dc151247546fe0a991bea3a7086c8e951738b0245ca8aec5c322b904ce2e18132a73b0374081539b885e15829ccc1230b2e12d28a3c0e30ae216d408292f7228d4e5e4408924a72b19f43ec5393a6361ee29c8c03701094e3e07182e0a4ef1ea493b536581ba4d929c6c5bf085a15829c5c80d0fce213c403867d0ed21f7a9c4c2bd058a3f529c3c8c711094e1622d8560a3eb148472548e5a3ea23929c1c90712d94bc62de92f0a70305bc81353618aee0cd4036865926c1172e2da85ca863f0c7c3c987b8a68f03849a3537f89ea12aa9bec9590f694dee2dd80e102494de68cf83dca6ef49841f15375a4c20f729b9c8d307c123b64ae88eca6e301b45915361a6c20412996c5b90fe24cb24b8c9730b7225c4409536f861a1f729b6cebb0ac14dae3f885b9074a1e6c40952b9a57214dc29a9168a6d31e8c1a087e0a6cf0c7c3c987baa457170c1e1922a8a4b144429253658eea49f2995c5bb26554d8e2d08560a6c315043dd535f8f3e1f7242ec009122e217294ec5bb253946de0a991b6a6bb038408151498b760ec48a4524d8b8249329adc5bb075a4522975c42d25d5241e491890691eb25cc47a51e184de2cb2083c15323c103fe083853701fd4d661d7934aa6af1f649739272a6ab22ec4695353820621f446b452b8a2e14aa92bc51724ad4d46492894f91ba0f924a6c94f12994d3e3d086650fb146e63d591b925c54d36131839d07c54d2e0b782e0a69313ec8bc53478fda1e3c99e52658b7649924b3c7b906070c0c4b35345872203849a1c3df24c64a2a9a0d159265e4cfe94688d4a3731fdc1df91b926714cf61d591698b7245a2924c57724914cee99287b8a53716e494d53398b8603d409953378902169a999c7e726654cd61bd87ed26671dc493a533188f6169a98bd3170f7124862b78920a61716d42d687e72615492608192490f710c0e4b4895886030c042af8302a65f1fb43b892baa2d345a4092524d877e4932996c78f07264a6a995c12524c60f8a994c4c7018d4c9e93083e0a64b198c4ac53238f1e4a0293ac5b50ade16b493a51cd8a2e473245ec2df06c222f4463c969118d4c86288840b0a454c7e01b80aea3fb47f416f48bb92e622ea98ec9590f7147f68fe88baa6374aa44ab490b92e6242c2a153198f4a1ea430053178586040a98ac59925414c4e2de85050b02175a46ec8df11b924868a689211246257c988c7750f714ac6490837b25614c3e4bc88f9929e23e2967c5bb07624b3a986c7710f7145563c9831522a94c2e40992ab0b9546e68dc8370a61319543599106a58716e41d992c282030af408045c78ada13bc2e3530788161252982c32507c54c0e28d85a6a603190434452ffa28a009a97ec7e725414bc628185d6a59f1f9c97891489107234c46d89731246220c49092cf02494a7694e80e1124a0494446c8df11194bee1608fd2a5f30b7c45fc95d117d4bde48e887d92ba21f297ac6b3227d4bce3d0879d0c0149ee1ef87f1023a234c4b9927aa5e3459c9505265a4ca0492958d2b107bd4bbe4b4896710114bb646988db12e6248c4418921024a16442e5529987324a649535261a4c225c2975c6f909a14af62da811d0b9224644b980e1074e4af295fd2bf11054ba63fa87f30c014b9e28d87f30ecd222e44592b107c14b96127907ca5c717043fb83c110694a0e3bc92828a57104c295452f8a2e14ba970c5ad0b6a234c48c896507c2173438e8808a5bf185c36852dd8a2e14aa96dc92312414b668b68102a5af038494552d581e6023e2188560811b0234005808ea5a70c641ef52738ce249ca968c31907c5482631d861724114b3e29b85caa59b0a2c85952cb84ce0f8a964c7ed06f6201a963c28b21514b1637886f50c014a1e1c29286a5871b7c40a52c186260b7a95cc5b925714afe4b98918a4f716e493d52bd9106049295dc37f100d4ae62e5891912e649ee441897124f54a562dc9294a4fb15ac288927c9187237c46152b7a29a4ad61ef92b392424ac649188daa55f0e1492e527f8b0e19f43f04901a4fe2402956c7e7229a4a84955c919255325cc4b852a78b721e6c1cc8812a54b24648a652a3820a0ad408052a18b721e6c1d88812a53f1644403529d8ae2172a94dc813253325c44b988d307bd4a5e1cf85bb252b16b492e928112ce14d44b4891b0b954a4e08e87ed0b76039414583a306c2231c4b4888502494a462168476a51f461c403528d92d2259a941c56b0a2216a4941528b8b760e4408e8124a507037494142c785160b1a944c907124625b44035287900e461c8a6490392ba240a942c5110aca4a0e293918922994a062dc87e724ba204c4b3927f92d225d293ec527020621ee480896910f549ee0928541102549e63fb879f0b8220ec1dc882ea4ef18ec4165275900e172c8c3d18712cd49ce3cf85c10cca18043fa86f1105949c628b877d0d461802937c39724de0c3c1ef526f8b76234c46a897312d2220c4b3915124db1664403526b9246222a934c7b924cf2484491895ea4cb0f7c931c88324c325cc469525f81da1eac182525d8fce201a92dc57d0fb9057601a815ca4b315ec2965257882614b292ac3330aee04128bbc48922ed494e04d91b6a4a3) (ReplayFast.packedGroup 6 0x474a164ce9826e2b9a5efc1a120e12f765ef8bdd0ae233a25efc56b0aca2f7aa4cc77122a5525e4748896a92b19fc3ed54938dfa1bec30054918c42108aa47c4390ac152363f6890ea917217c4af548981ca4bf43cd94878a8625daa20d441024552163b89118a90718648ad94818bde1e02a3fc625083d51f61b088cd919a25baa3dc83926bd51e696d85caa8ef1d7c3c05475924e1ee2a39c7f7106951c618a87b8a8df10b426854458cae5112a36c52f0a5a1da4204844aa8d7249c476844aa8431acca108494a8d325b496d85cca8cf01e40759448a8cb1be441654638c56518601f8420a8bf00fc3128424a8bb10ac975545b8b1619fc1a487e0a8b301740c3517189ee45c2a2bc3bf1069515641b879f0fc1514e3cf882ca8a30a443b3544f8a92157408b544d8f364ef2a25c6790c0151262c58349022d511e31491e8a88b0cac3de544391f2247aa20c53f096950fe26f92eaa87b0e8c08e93a6a8771b7425c84b70a7e165c0915439a55223d43f386dd102214f425c515587464552a1bc69b0da550d602b81dca8670cb43dc54318c761c0aa17d33b0a4d50b61d5937aa85700fc2115429a706200aa13c099015d4f7e27d93dea84b23b42265423893250862ca8802a82f16c406e9416a83f05ec3d6864ca83b1e8c3f0541b8076021aa0cc41725b9505e3bc8526a82b1eac1e18834a8271a0c33c8422a823014c043540f878250363fb882ea81725dc0718542a7871fdc9e15409905e20b41c586db025212dca03c8f91111023e02d808ea80b037493e54038dbe2052a00c32d020621ee2a087b881ff21ec07f53ff8b2a20429fec59910254fee8a280aea62b03249549149a62a45229fcc5790bad4fde24386f309a14fd634986050cba1afc4948932a7e71f9c3c78810a7e34a8498d9152a7df17bc3bf53ed813e46da9e6c3b1279a4a829f5d31910594fa601b80af002a021a9f3c7f127cb1e3c40953e38ed214ba9f0c6a3099a122a9efc42d09a54f7620593c6a7b7038c1898104a7b3038c1908104a7af1e3c98553d5885612d29e9c65b1223244449953d1881249629e7c4830b4d478607b91e0a79b25ec9e5d26b02514f262c188430bad4f1e2d4876f229a46268c48522a78b22ec8aa53c3905a12fc2d353c181de009a9dfc78f277b1f9c40953bb8c4a108a992d3250a454ee624084d08f1302c421584b88f071e242f38782a63b15ac3b785b10a4e49f43318541263909de8a18eaf04ed4ede23e84b4a76b182c8a153b38b521dbc2e491890a4d4ec607780d0a75f191c0c353ad8d461c0a489c85d12254e763d5882ea733186c21148a582f22292225c44b0f694e263598720a6b303849ce53478ede454a225c53d08954bb632a87bca5d711f425952d58eea149a95ec87b0a494a1e3f392c2a50b186c20f52738f461f7a938c42d08dd451e18e9146a48300ec296523381ee47e602c8560a3c303c401351d18ef649c22dbc5b7273146f62d69286a35f16d497648838b6a220a8b1c15322c5464608e9346a31b1e6c9ac4ebd8ae24af24b9c83724e525a62d4928492c716fc8c64961807a46424aec2c32711256e27d92ea92ab09a48f0415d8c2a05724a9c5c325a9250e0a989429297054c8fc494582a6490249ec149246524e60a991d0925b065475e4923833a46ba46fc14b2379049e2dd812682e305240b845cf8b6a173a146c14d051905d60a4817482e705240b941ef829607ba0f8c14b03e107b60a581ec83e7052c0f9440d87fa1032207c3fd081d10461fe8410896b16dc25a45278a22149a291c5110a4517362da85cc902716e4409412b8b7604aa091c5bb024504a62dd8128902b16e440a48118b72204240cc5b9103112ee2db84ba897316dc25c44b38b6e12ca25bc5b7096d233646f88cc90bf248c42f485992aa2162434c95510d124464b1891091c7258c471489192c62242494c9631279150e4ae8542924f25744ad490d92d22432479c96911e51d6e4b9875a921f25cc48748c592e62312456c97311592346468894a922f234449c48e991a223a247ec91711f921d648b887490d7245c43545e192c2178248ac961128921be4b0886e8eb7254c3ad45e1924e1782489c92d0bc1244649485e08b3724542cd490f9222166a486c9130b35150e486854290bf243c2a1400990be002242cc85900114eae3c7933d8fe2047499e53a98c6605de0a481768b8f16d42e353a781ca04962dd81248b9316d42e453a586ca07f42fa81fb003a0a6a9d1c761019e0b9c14c452b8af614aa40bc5b9102d454e3c99152a2a316ec8a852778b8249da9b4c58b26d1496628b9258a3e700cc8f9520382a2480a91ec14b2479489e0a99226a45f0cfc9174ecd82a23b32929c15324a5468e0a991a2a39305548e453a18c8e465a8cac153232945d62e09174a30b16fc8c2516f82aa45ba383c1530e0d107e201841e884b100c21247678a361d9a068c51d01a1059e0a78166830b05440c2418782a2061a0fdc15303f5175e2de85d6830705440c1418182a206020bfc15102fd14c628b85308a5b145c296448b880e122a210c4030841108e201842289a716fc2694439880a10e2101c153040507f60a981fc8403054c10041ff82a607fa26ac5bf09a913462df84d089af16fc26b44d98b7e136241ac5c1106920b62e0882c90631704418429b82aa))) (q (ReplayFast.packedGroup 6 0x1342ae5c48109ee1b1c20d84aaab93185c30f87d8ab8f15b427185c8ab8b15b42e754b98fe252e2ae1c05d2b0157062b9865528d556fe27386dd2b7e204429a853d0b92510c25955bf92f225ec47c92db096614cc2e455bd8ada13bc4b855bb8136080a86ac6790fbd434e01d861b08ca108a834d0d520d21c6c86955b98d42188c11186d2ab6f56d461883131a9d56d618a832d17ed55b63c7956cab43253448f4ec3848a28d2758cec30346065c0d78eb09d8756840d481911d855686ad08eb4ab671be42838758ab6309140f655af8322065c7e052478e4e491aad6c13f165156ae00c801b263156a61568f64ab4f13d42eb55a592420d42ad1c6a703f956860ce8f9eab3f07248e2559dab3a567c7e882bd1e99567e15d82b91eed56768528f71058a3f22acdc62302c951663239458ab332b7c2768ad6ab2f16342e45595906220cc3d492e8ab271a04a7f558b8aba03bc079958b09a556462d585c8ab1f16ac27685c8ab1b0304ac5c0bf004d562628395878eb2131c3a8491192221972ac2c0410a59560e2f28702ab03061c3d48647106955fe1d680b502515376a6e85caa7c7249c9f15523aa46246aabec57702054f8e9f19152aaf7165425955798ec255de30f8780aaeb0a5c3b28763105d55ce3c086250a5955c63408476aadf1f9cab6c7b926362042ab5c649030d55a628692570a15559e2448026a4af15ec92b55658af611daab1c0d1004d55860ff86a70d421d52aafc03f0a59557698c8832aa3b00f4a8e555b8fda201aaacc0990189555e27d86f90ead55562b885caaaa71fdc1dc883f105d543e32e94e3922e225a6a4c5a509552ff62a6855d08e92486a718d490686050ca94950f12421dd42d480dd0a4e198c4ac890910c65002490c3f717fa3524a8794e30eea0d0c1a28337061a1e0c49091190f260dfc5f84bfd87ee0fa4a87834329c6352419b830d12421e2ca068bfc8f0b17d43c2550f87d20d143c183430286538ca948d49066e0c341fb950ea62f172c48e892710fa4c5aa87c7710b5a172c88c891d06fe249c3dc878b0f26543c41787f71a55538e1a294e3174d55463cd930aa5270dfc94954e3868a0d0ca718ae092d31de44b454e3868a0cdc186813729c5553e15582de9a93050c1a28343066e35241868c31026e36eca71c0dd29c55446a4b840c9a93050c1a18add02860cdc6a4954f0eea0c34a88927caa9f04dc64b551181c604dc6324d4982860cdc18680e12a22553c6a491551ad954460a1833706860d14aa88783023e54441dc87711a920fdc89083ad1a3d5546070830d2a9f1dd493e554da4d2172aaa5c65d00e255264358936aa8f131c285554589be501e23e84b6a2ab4554a03943ca4fb037493e53c181e64f02a45d48b0f754cee3b7933aaa871acc3f68808aa831374882533ba676148a8aac0e522a9541e06e9506aa7f122c2d35407a4d62302095d407025554f63b8953b8fda54e61bf9274a74f16b44b3527d8b6249f296cc0e525b24e9a944d2890a4d54de3fa8834920715ac2d88779282e240c4b592ba91731af440442c791720b1a4b3c77112cd54d610382150426412aa99c20d041e41eaa98c62719ad53cea798102aa5315bca94552f81c24b649bd552d8b1e172aa95d2ab0b9154a62b48577184d549e2d7852688af119c22b85608c7b18fc31e8560aa4b30ac2b88dbaaa4723cc24c552185162d52a8fc14b040e0572a82c20d042640d297dd5052a3e4bec859551f85560abc7f75505a002541488c497192e21722a8ec623045a335aa8dc5c30b820f3aa8cc78f0f262d6aa8bc5ad0b9554563ba85af285d14962058524aa270ec41d98cf0aa23309c6de8d49192e4fc63f3877127e14e4e3b887e72726204aa87c78f0f263532a86c7b924ce17225fec78f0f262ff2a85c78f0f2635425eec57717b954261b7919506d9538e2d8877929c649f40708c66aa0f16c4a714107844a041aa82c2a72175540e0fb86009187230c4be49078ede16c4a1748b9920e22e2163c37f058d259e4b3932ea5f31e6c97c8976aa03479445854ff885a13ec23b54fd872e03948d783de97bb16b43b88bdd0b95106620c9258a9a7534c23754fb90c21afaa7cc33b0f4653224b8c971123153de05a9408a9eb4dc458054f390fa24748a654f18b0e19f423754e381c61de4a7154efa51a2212a76c2910f0d53ae9468806a9d31b7c40b54e780fa009a4a5c09f129553961db83faa80f501c25c54e3862649f2a70c0dd0626040aa6fc09b03fd537698a8918a9b70b7c45d8878a9b313dc26a54d780ae4e42a6ac299003a003c05754d3807647a2a68c4070b4d533e8a692751236247433189270a4e0ad43dc54338ee250caa66c3a71e81532e19b827f07f54d1e9a3926722995326422927ea98f16a42e454c58df21342594cb2102862ca2a61c7792575530631d92e8a97f157c09954bd8fc21fd43f994bb8c76186430054b98752500aa5bd2e9105952d635580a303fd52ce3b794a0a96303249ad54af918222fc9358977229152b608e83ab0fe24ae2a55c32d29531e3c3dc466f8cde19ec30054a78c3e1a6c3004bdda4ce454a594cbdd1651529641d935ea5771fb495d54a38fee0dbaa50c7e70f1e200c3da870d1021527e19a86570f79527634187e097bb2f74595914d1236198ca0b8acaa9370eec974882ea85b) (q (ReplayFast.packedGroup 6 0x40c21adcf351e1a083478d435986b2414c85a835d21d10d661ad904b06b240e21adc35f06b642b2b56c4050a321582a9fc01d0a3a54fa992c56926495aaeb30857f2d534eec29756a781ce0342b52c15502a20c1ab51c5510a365a8614d8306ad3f41d483f85211ed55a7623b84710c3647a2b4dc053006e0222988c56926215a6627684e117351ef64ba88c706c101de28885af121901d603a800100ed1ede3db85350f795a5e3c785b30ee20e1494056958b5e15a432a840b264b4c943de548d823a5232506ca0b141a009ab49c5732bb91e162f28784ad231e3c1cf9280abd31eac3d28298abbb16cc205933aaa2b15dc06e9514a70716cc3b7840b25924e0c291556fa77e2d6a292c5af0a4943660cb95dca0d3436483455438f1e55ba93ec77924f9527e2d99542a7bb15b49ee53cd8aee527a976c0e5279946f62b692ec99831de48de4cb5998232d2700c3b31c01227630c889cabc71a84af15533857a57a2a92c2072a654f66a949524a78f15949e3475b8aee4f6228ac5150eb559f62e0967cad1f1f9c95354d7837a535a923c63b248d567e01c959ead1b027c0fd547b8b0651eaa0bc56b282d256e2e0895a82bb051c0ae521982a648623b1c7630bea17bc381876510695a2e2bc852cacd71fc41c993e4aaf71b74abd8814a5731f9c1cf92b891970d8446588c724d625d4b3556899116049aab3c4d709aa10d4ab35687907e0feab42c7a90f4a4ba49628830a41b145c906568389c610ac2594539819216ec3f6928b023a14e448756818a2e59fe2d393e181424f82a52c4030bf617a4a52567d8a3210142c5879f0ac159ee1bd9542acf315c42b58aae9ffb3ff4b3c82b705823f6ab3cd0c322220aec7f44ffda1ba3ff41599110a5131de49444a2f8afa4b72516ca2d0d661af45174a2d95461ad451656778772528ab3ac975251a200ab39d28d24b94dfe201840726fd59c61a3879f107657aab37c4030bf617a42bf94a58f024b72897c7fd0b4d44b61a3858b29493b5e896908d0e2244ba764c70109b13ac60e4816694931b8436e8a48925b3ac476b892d1f4e0684764566d880610142c48474acd70474b34c3ab2ccf204cb32c5410249598eadd822eacaf1eacb2b56618afe14b2a91c5ab09be11f4a9194c6acbf101c20294c49daf3ac476b8fc3031e4032a78c403080a53c2b2ec1cb23b1596e2be852cacb3162c28c84050f46595e07685609be703d41844deb9bd637dc1598df2acab03a42b056539502102c542565195562a842058ab8ac9f0cccabe54bd906e514aa14d5cf0d9e1a7441645278b6250a4293527189f649c2a25c66d2895202e2c188390f3e51ec41994bd105d2016402858f101558ee35a8722ac7316fc2e18ae727672c9c05a8b1a9c7f15bc9d94e358b7e16f45958b2709c62c8a716c58f0b324a72704c88d12fa2052702ce091c5a38d41098e049c5b0824b1d4e099c7e38241068e2c9c93002c00a80ae9c3358e470c82130432392270cce09042e3862b26d6311b95109e01f8621084d592e5b683a316b5592674e8e8304323872b23c15502a60dca083c09b020d59162df85c11741590e3b386009c7338e471a820f1ce538e610682191c71576e02695da924705244914dcd80ae02126e5cdcb1b995906a71865aac7f46bc1f1563d82a608042fb8026ac77081c70856399ce638fc10a8e10ac6f070c3a95635813607eab19d351229958c63208180ac5f0f341b7562d8c820bac0c0562b823a4deab14c5c10b7a2134b13c67f109d589630e81d10072059ab0dc1c52c35588e48a8930ac432254435806e9c2b01c46e9c86b1129372e6e58dd3034238526e5c1a31b95391623580889b9b38246e681a91c89587e3208184ac3b0e445b6561b8c82015c0c256198d2a07ba6e5c1af1b9538ee36c923c9c43191c0c04e1f80ba05fa706c6930d7d38061cf83b119dd373e257915e85bb0b747008dcf1c7606340d28e1e9c030b740c48e091c1a064c0d58e0119aa372a6e7c1890316067c0d08e2119aa373a70fc18905ba387c66a8dccac2f015c0c14e2780ae05fa66ac057199f19040c14ccd999a333c70081a31c4d333e0cb818b1c2933367048e450322387a660c5bf0b82333465c85bf0b823302666c6df0dba32c265ac5bf0b82335465a86e5199933063708cce9887585c62183ad1981585e1d983af1875333e36f8cceac2b15b4a6e5613809257e2b08c1bd2c1f015cb06c6470305582e1678172ac1322c413956078496024c0f75605809205dab01c5bf0b821c12b00c69703dd57fe38a95fd8c5e1972afdc04d04aa57e2662c39f198957e631a8174abef024ca8046c58d8a1802afad1b523ce48f2af9c09f0e0d531e2b294c6a57f4afc094486980e221a445955f18cba57be48b88a0abdb2c3c26f8b0c9cbf191c76642dd85ba397c71d81a31c1957ae2c587e0abd30ad415c8fec85bb0b7472281a71c110b760cf81ad1c290b6e16e854105b5579e0169142abcb018c02e84d2abc7188c11186d6843f1a8410f9226abc3470435f55df88be4772a80c697046e09cca8081eeabbb013431995db84763b561398ed502e957662ec85dd0d7d575e0388fc991d221b27b8d5d71ee20afc7e455d785520a9c7a755d58dca2052ae9c42b09c612d2ae8c6e109ce12daae7c69b0d9d435e7c88ff70572435aae6c6f70866) (ReplayFast.packedGroup 6 0x243c6b94ce38f1e4e4a63cc37f19c500260048c7915f1447e2bb879327260ebc62b4f6f8742315a63ccc7900122fe488f8f6ea64b4734b6a5269875a349288fcadd091a447c41f96f70aa25bf288fd3f1175d048637c81209fef414481a82131f793dbe8aa8b6698f3002463c8af89e97567c7f74c7980122b740048bf918f22d52671c38919c535362df842d241931e663c8baf065a1e3c2bb8b4107664e4a655d5730a5d31e61dd883f2e022d9c5a0837f074e43ba28ad1cd24b2105c28a49d58cb216bc2059324921f0e9c692478d8d7a447a004c0090ade16ac3b885cb123a249c3c9856f28e119462748ad48243256caab85a5090e19cc9f540d9877245d2004c009158e00245fc812101b219442b785ab0f5e0cb43b8878d15e231e4274878f2a191e362d5848d077620fc3d5882f10661f9437c850715e213a42e491371f22246ca3b928d0c4e201c329c2bf1fed1946b80856f0b562bc427485c9123a249c19687710f721e3c57f40d98ade16ac2468c61065a1dc427493dd0b92318c48d891d0a2e4a34493932f0f7231743c796fd18d100265fc812100122b3c2b785ab15aa13a42e4891b251a4cbc568856f0b562fe456a84e90b922474493891b251a24649548771091a1ebc1db80d90f1e4c2c3f3925d0f721ed41d9880310220e2415982b50656193c32886af0d62194c13e8caa8ca71b6c3a98507095a1bac48a88af04e23dbc7a586272dad0366b808ae281a750d40f2400997f2243c090800880d30e9cb1540098ade5b2c48e887d065a4d7406980d901c20414493891b251a16ac24687710f721edc3c5878f0f221e343278d4d2d96246c47985ab171613a4034849b0ca611144ea89d90d6224bc24b847f001135363b883bb107e20cc41786f90fca031c93a880307121abcad9827d07e64ecc795490f9a9a145cb65891d124e246c946856f0b561234196877125761ee45a496fd2a310486090890f158d32768c392ba921f048457587af193a473492c8403082e145448751218f1e49a2487c7690ade16ac3d78781121e0cb4aa68c79aa7631e264ecc9d0f5e1e0c41f87711f36037457b4c9d8ee20cb42b785ab0b964d9448e8c9d124e52a2750d1e127193476b73896497c71dc43db49f3907e51924f7c0dd0eea549a090c5ab0f5e55bc09091cd24b2100c20b851513de1da43d78781121e15bc2e5891912364aa494689f3295a4efc1d98be293e74aec60449efad96246c94687690b561ebc3c0890f13de4aec5b649efa9565b2a487c7a70bfa17bc41f949a8a2b0edcb6b4121aade048428a856f0b56172c48d928d265e2b4228ad7010ee210ec2b785ab0b96246448d891d25524a344938ae30f1e1f9c92e94cf0f721ed4401881113e627bc195829f0d621ae4317851512210486ab787710f5e1e0cb65812129565c0a090d6cb12364a3448c85ab0b6a0eec41f87ab1d42448441788330fca1be440180c70d7a3d14594812104fa01dc487909d08fa08fc68e5703ad96246c3319702a9572474493856f29555c0ea0b8ba8ae0320fc926556f9a9a145c8e69259082e1da42d5856f0b96246c946891925521ebc3c094770ec24aec5a4848d2dfa0dbc1c5956e9a9b2b3c2d5856f0b961dc448e89271236198c2b794ab0f5e1e0cad2832d282e438441f8d4cad0f0eecb4356ff8d861802a1ad435010d56cead98750adfb170441f83b90fee45d4b7dd6e50b4e1bc437c848aadf32db4b1583a7168d533e3b794ceadef0ee4a0656f5907e0ee41fd56f38ade172c48e892710fa50025fccbf916f1533e3f3878f0ade16aca6756f1924e5bba24dc5ab09d2126a5fcc13f17f15bbe3c99470addb06f4248c057011101de94686630b6615a43b78523092201da8c4c4e9081646242e4554d8f1e5532b75c6270f012fe65fc8baaadd3573ca9b86ceadbf145c2e0916297f35b7c5fc56e7a5524efab72c5c10fee46a41b856df95be5b7c2d9856f0b96247449387710ade0cb43dc878f17655b862d9932eadbf16cc2b785cb12364a3499796df2dc22da4b71c3f724995b861dd85b30ade172c48e887d124e12345b485170f5617043fb94a328e60dc42d38155051e1a9c04d8407091613240ff80a9004e4784452920d162a4d845c356df8b6615bc2e5891b0cc6505c5d25365865a4d92690c3b31a415b7628784d0892312444014bf997f216cc2b785cb123a249c5ab879326195b6e110816aadb3015c0c356d7a8ee1e04148836eadab477429856d389d22e1ab68c7692d9f15fc29756cd83d20d8a24dc44509355b2e2d5955497f30cb418a8bf8a5ef4d7497b9554ad930e143b896af06070c0c3db533d81c24cf2b63c38507be499446a85992d8b4a34b61c3850ee2201ab60c3dd267e20129b2d5150a824d92b5fc489011e030ab5ec6e1280d5aee99f83e0ad73002c00680c2ad6f160427c9290ad6b09bc1368b00a6ab4d5416f56b3a67e0f92b27c377268942d6070878f073e593c06492a921695ac61cf92650b324a6a96cc0e302064b6443c859925524a82b27c33311a6593c1ef53658b5e4d92b27c3330aee255c43c87b90586593aa73c66f0b0213e4216846f08ee00eca7356af8ee245b63598804a16b0e7c9f2859926f540e688985d521fd40c61c880e12c5645b492a47bb8aee0ccc3dd4f1b8606200a786c6690cea4ba21aecfc52a4a)))) (q (q (ReplayFast.packedGroup 6 0x473420b95b728ee1e04b2391450b4e1d747504d91865a3644baf87712d293646196975f2e3a5d6c3d787830ee2364441e924d069e4382bafc48d2eb95d6e19685772eb55d762bc955f21b95d6e5be8ce32eb30ecc59b5757907a4932baac0b516695d4e3c796b0a9a713e4216858129a65adab4acb752d2a2dbaba8c0c71e555c5619985770f1e0e7cb8a56c5814a4782b57c3852d5d5aceb628958ad5f5accb57573d8caa5b22b8ed71d0b660cccb27973d07362cd267fc39b19fd5d3e41e86f909fa5d368ce85d6ae971eac416573f8f5616f49c6842d09f247842eb84890b4e20742685739907a4c4ab8ecb5d0b660474997896501924dec1d38b369b234d946c8528981ba4a22b7dc2071fdd46a68d49162ad231e4c18d87b8ac97185c34255b58ede201aa58c3df24ca4bbe46a859925dd42e61cf90b89e371ea441a4e898f2615dc8a98f1b12ae1664a584d8f9b1e3a245fb80e518f230341cb95b51e7d536e1cb80e12d7a536c1ef4e899b1e56d474454db8f260384b2582c30556536cabe564b8f2603848a9971d2c953a2674480e11e7e49b61cd839719e53a26070857718f234cc3c985b30ee21ee44ab8959019222ec9468d05075a0b7c924935b055249b26c7d73f18f2363c744485d90ba227a744cc0d0f5e16cc3b883852d2230cc2e083bf0f5649343fb947310a61bc437c8be907365d2c3c190ec9b1f363c85a8c792e720384b9f87af1d12214c9268f3f21730e6c6924e899b1e31e4b9c973f01c23a2479fc5b32d8d3a2685a9365091a0e2c1cd8d251a3e17043d587f728e6145cb7d4d8fae7e31e42bb97391b1e2fe43d788530b661dc4359924d2172365a6c7cc792e725cfc2bb8c79091a1ebc3b88d8f19c6365c2e083bf0f561fdca3986f10df234146c480b52e961e0c79f8e892cfd5d2e24685172a2b169c04e848a9b1f31e41c597490f5651cc36d86f10df234146c4847d016a5d2c6c79515282e14f447f88f509755d2e3fb85c10716123428b85a72dca122aba4cd9707663412b5ec7930aee234c46b88bb124e21f416f91530562040a270c4e1016a5af2ba1d7090b4d5cfe63c973f18f25d0aba3c5eb0bfa1e02ba1d7432e8b0e6c1c88cfcae875d0c6ac573f8b665cfaba1c3a71a095d060368104ae7f1dc4b9c973f181a3564b1594ef257552062f19480ae7f5cf49a08c02ae7b0384b634ea19d42122ab9dc3332c9d5ce6193832d18193dc67b88fd5213e0ab47bd547da8fa4aeab9bc5e90bf61e02b9ac1870866191c26c57338c920612b98c5e90be21a1a897c5fb0bee101c897572f8bd617cc342572d8bd217c4342572b83b6480c0f24ec98be210142fb84071d9150be2b4942eae5302640619727801602bab92c4d90e6a134ab91c0992e3149a69348d50ae43102c6af571f81da0c2203bc5bb023a1fb403b571d855247f2b8dc2272b3d5c6602980c298f304fc63c54478082511ab8bc421083e477401d861b03c9166e395882c8a87150c2cd57158f72255c06492a927fa4deab89c46b0d195c4604c80c2aae714c48e6957328555c3e069807d03c95c36a3b85a6ae1705fc0c080610c9143762bc852f27765a2a86dc18300c20c12837d0dd20de1c6c86d57098146080a218c43124195c1e1538fdcae0b0ecc1d88cf2a2b70794337915aae070554147817c9f1f43bc7c782bf1fe55bf692c850eadd70aa485356e7a1920afc7ef515b83ca076c320915a8d3f1a7c31085a70ff61b3a9ccc45d27315b7e3fb83708d3f188434f86ceadb310c403e8474ac97038492455b78bca17d43c0554daaae55daa9dd64b07560ec45a4513b80a6021285cc78f0fce3c6a7cdc7e72b6d3e5642083bb273931e60a183d1023e002435990b918f20fdc3b8913f22323e6c15f951d200131e685c8c790ee243847cd82b5223131e685c83d1023e002463c953b091a0fc489d86b30ee243747ca82b5222144ee3d7884922761fdc1b895b90ee255347bf96d5a18e50d615f8fdca277553489d40f186020c24078829aa2771dc47bf90c715ba03741bf8d6ca26b0774b6c81e4a1731ebc63c8782a1470874a384eff8c4a00fc8f44c79828631e217cc2f905ee158263cc3d1023e00243598c79091a54eca1a90a322260fcc84d86b31f2e12343d782a921723bfc3b8913e9dff3bfc312861924b244ec287871f226959d63d58832ab6f59d49df556f84561b52a1acc7907a2047c00486b32a7612348518f9722260ad486f50a38a2e1ebcaab95730d9e1e0434f869d0a5e3df62a385a698f30fdc3d7953b10920f4408f800907e217043598517091a1ebc63c956f21461fdca5196e50b4e02a42038f7d02aa1ebc19695b706561eac147943517b1428e3d7848d2ade428c359832d18060dfc87483a717d1428e3d7848d2ade1acc7bed0c31efa1ebc3b882a9057e43748518fdb2b9f1d84b75556faae61b3c3fa956eaae7187c3108530aadf555c3c095cf0a5e152c41a55578bce17d43674c798a2e1b5463c87f72dca5b7c1b84c79aa9a31e4861554d865a2b72a9dc3d1023e1c2c0a18008a91b16eca465539886211daa93c4df2b2154661d8831519c5048641f8120a99f188c66b52d987624b62a55c7712a713c6e78d87b8a8e3026c057546583ea0dc2a1ac8a5004d4fc635e838910094fae1d98ce2a727189c8f5490f921e0eac1d98cfc921f) (q (ReplayFast.packedGroup 6 0x5ef61338be4af775e6c59056f18ee25bc2bdcc42b09ba11329a5c0e5075a4d2abdbc6210c3e4b72bdac7712ddd04ae272842b016a04aabd9cd7d0766340aa03c4df016a501abd8c3a32539233608e87ed11993a262d6856f023e002435984ed0b923a2448d57afa30e571a466c3a703d20e0435a8363119a2022095c3a70dc204aabcdc3892f355eb61c08808a51316c4944529d8b5a4a72bd5c74910a54bde2d692f6a75735549d58d84af534e1c1b157a780a6009a225c76f089550862d99420af4b0dec1c38b1eaf47093c0f957a18b621dbc964579f8bd2009a676c39b19d95e7620d8530aec75d8c48d56b591ba0f824aac9552d6a2c52bcdc6b510095e6602e80c29117222c092545d89ba5172bcbc39b016a099cb44579587c25e4e566826715bd5e462b795168827104cb30578f8ae6338abc6c54f0b4d5e2e42d95f8af134de43db578786664d12bc2c8832f015e0e1bd87ed2d76201abc0c26707c15df69599516a84b509448e48c18f26039416f88c125b649acbbe577fad22255c4af80c925b65df68a885910b955dee3c185a528ee106c30f84aa8b1b16542c696c2aef3234444b550d8b5a15bca86577791ae249c3db531d81ba4c72b63c0e124f921ee1c28771064e0f7c46b892710f65b1c2c8926490f714dc43d577589861582bb8c39f26155b2646e83dead2b14dcb4a5693a38e1582aeec26f07c9112e275844aab271f9c94d5159872245629dbc4df276d511637c831ea707099c59f508588164212270c3151695112e2d7840b0caa112a03bc07702821382842c5690b5e148a836c78b28e53cfe89985a69b1f020cac94c79844251c24eac20527f510c69208116863f1eac1df947280ef31e45bb8431174615a43b78f3f16260cc403b8b550f260e5c072831f12ae22ec170816f168101de63c8f3f162610c44ea906d0f562e8c3b78b770f5e1e0c03b8b67249a0efc4299473210a2d0203bc76f0ad214442d98077259225644b29445291a2eac23d847d12b62e6a218cc7916ee3cfc589833109c22754836848d08625b245aa44318b1214bc3d796610c4a1e043b089c7138656dc98c94770ed2106428b85c101da10c49c6953f1b1e169c0138b6701460efc1ba4f3f89c22754b578b5501ca31e45bb839706363cfa20fc621083d43463c9831b2d25112e2b9844a93ab2e1463c8b7709c2434458983312ee22e8c3b789d4a1a32e142b98c7916ee41b4270977517464e0c5b390d12bba2d52868cba30ede1ebc19e83bf16821e0c1cd832721a15dd62709771891a5dbe2bf955f2d555db6076833d022d5dae1e2882ea10b0e6c131873721095da699f83dcae7f102c87c56c9872e039479f5475873e1e3cb5883df0a6e51d446b56af81da020c19e918a917316cc1c388b8a9b716cc964506da9b641b45d754db98f22dda6c7c327023a0e441bb8d8f0a6e49926c7c391023a0c9c1bb915924ca5a5446b44e198f213846c75423816a2b32482c58109f2175a477d1dd2846108a225c523120a198c4778959089546868d087b897df0e7c5f751338fee5b941b890678d56122a795c4790b4d138679590671b22536c56d876f2266138456c51339b223caca6d8adb0ede16042d9906709f2175cb9f974f15be1acc27c842d0b0212343d783272d5e5b243c1864f0e3e44cca69862108dd5cfe3b785690f5e212c571878f2ebe25d44bb8663124e148c3da84090c9e49c2a6dcf2b20ce3644b9f8ad90ee21386a6d8adf0d660e14402896511ea138456654dbae72536ab9fcf2b0832145c6c88985130216042d990670f5e13e49fc976910965cfc567831b072e0394b635769ae9e536aaeec79306365772bafc39f277d5a56493887a97df0e6c5f74f2b9e56419c6c89694ae3b0e14402569595aa195419396c89e573cac6c88ade9e575c742d990671b22047c3d79695107a2b64baf8ad1249a0d3c56680c7064e02d4795575f87224d02b8ed74f2d2b419c6c894db95c641b61cf9696a0cf2b4c6c8d71d1b225d7ca6d87af2d2a0d3cb4a97692e721fdc19980e12eea0e6c13383e311a6032447a812909c202c4836906722f65dba836c333091a1acc36a828520d95a56bb5848d26ca5a5459f576ba49a0efcbb497390b021fdc19980e1091a0e6c13383e311ae21f492a80672ed6591cb4a94a306e20a3c0fa85d501524854b4e576b891a1b54359828521055da6b9c833301c25daaba8c39b16855cf6832821d2079419e1b8821d20cd536ea6d8d9106660384bb4973d1671536ebaf8d910f5e5db41a794db0666047c41e974f2ee25dd405a9750a9b70ccca6d8b56aeeb0ccca6d8b32aee715e4297577186665d3cbb7d4db16a15db6b8e975f1b220ccc070924d107a5daebb48b429c9739e472582171d2d5da61cd8f3eaecf14f497557658b0210b427c8470aebf5d7c6c85215880a4852bb1d28d10095d7e85a975eaec31dbc588575f866603847508f3eaeb709b41c183e4ac5f0e6c12f83e2a84718841174ea187362d1a744c8f3251a508a6c8d62f2e3a36447509739091a5a545bc8b4b0b661acc19087711d122cdab4ac7f70b7a145c2d384070832591c2c087ab077e5cfc41a96e506e21a9c2454d0b875a342a750cea12c5f4d945ba4ea19b225c7408f87af1d425a2c8e6841728ee1e043b0962e9d431ebc2468581294a106428b85bd2d16) (ReplayFast.packedGroup 6 0x2d1c59a87f7249a515c429930d0db61be429e943f1679601e3b8856f2a2e2474493891b251a246495488f50f5e17142d68b71166e4cbcb778b5d16965ff45be87f7249a515c42986db0df2501c5b957fd87664efa333c6670c0152862738b989ad754f46b597fd29425ffcbfacb352e1b0e6c43d546d86f251b2a68c51929a151b612f83e0a2b316b44044db98df214526b5c7712ffa35ac3d785c5001221343d78783070a44626b5d4a12fea5ff46b5856f22b2545cb6787692cc21024c0786250a2e1ebc48e946d300e36e42df84812e19601e27795c0a2b3104cc078b8a9ad715bca8b9813124a2374bfe97f50826603c5c587af0b8a00244269811300e45646b55813affa5fd4209966108065284c078b8b081215fc3d78cab0bfa4d845d0891d28db23b42bf856f09c610aca36844d0cb2019cbb68b18b00f16fcc03581189c63a3a9ebc56f27ad603e2b7878f2ee13096501936118495ff62b797fd2a2d6016c028b6eb01b151428e8079004d602e888904f041641fac04c4e316e5166e3a0859ab00f5b3cb30841b28ee508a03cc0792ed960162778b78b00716b492e5801851e5a9abfed4a10ee25ff4bff8009015a2c841c492750fda2d72bffc7f72fdf0efcbf757fd8012246c94687712ff216b492e8b7caff71be442957f987125fde0568b20afeb0024bf9c11f2fe317140a2546d91da249c2bf946cafb701ec8c557ad8902135296ac5a925a95d563f696f58b5a545c8c38808ade70e6c5994e8f8a2e5984b67841b094a1284a3b8e8f0b4d58be2d4852299db0e4467655cb89025e3426c55a5850a4272a66d4cd0b4d53663f686b52f5953361428e4ea9435284460856f2a2e528449288dd015a2c74193962f166552ae48e8927261b0c9c98654a18ade545c48e89272f6a00245a554238a2e486cb3050dfa8462b62004c13f0012437c3c7856f26160ecc56654418d0211ba86fc0090f1e15bca8b891d124e50ca392c0b10a2b1204a6c40098e4a171409f83d1023e1454385800915ae1c9409f90df15c54d8628b85bf090213dcae695caa66f16fc99b531791ea03242cc8595288146f620e852ca1bf04fc28a811f0f5e20fcbed856f2a2e247449390df2f6a2b3a86fcad9107e047cb8083bb15a22b3406380b529993c3e86490df04224102392c5c5027e0f4408f85150e1600243928b970ade545c48e892710fa2f7419697d30ee22d6c5d487b724ae193c0568b8b01562cc49b08389163209fc19b80d32a62431a392c7250a2a04fc41f87af1e1e1fdc1dc96f701b2528c1b8854b0f4a1bc414c801d195607fcad28f4584fa5bd2787c56f2a2e246c94697e717ba2d224d1c3a707462cca392c515107e5c043d583bb106620bc37a86f9023e031c3f294ab166a269c4d18b630b5a1dc497480b52de649d47a282bf0c4e3c3a28ac13f0a2a2b7c07085150e4a15bc2d6951712364a345d9878f0ee20cb498b925c8a2b1454392813f0ade2b8c2d695170ee2246448d891d25524a3449394a08a2b1c942b79517123a249c48d928d12324aa42d6851517ba1dc4a508b5a8a2b15bca8b891d124e246c946866312324aa42d687af0ee2505c19692bb294246f45b68ba90a2a2e2ab7ed10507ee42fa251c4a709461342b78cae32bc752b45685435abae1032837c65d081a41a647189328e4b04fc8348725159e3a262b795172de22472392c13f20d21c941dc83d10b8a1dc4bf88e8915ad41a6392813f07a2171408f9069286a5d543929069286a15bca8b891d124e246c946866311e6246445d83b929460a243b89153169e13b4a108409282e0cb483791bd24b22d32a1ad43517ba2d5aa1ac56f2a2e2474493891b0cc6246445d83b929460a243b89153282e0cb483791bd2803495c5a6506f81c22d4c3c9832105be0eb459f50698e4a0ee409f83d10b8a047c92683f707f25fc4baa856f0772545c48e97f110fa249c3fb83710f5e17143b8832d28021edc327906f2dae55343c186252dfa41a2837d06f218e578ca1a57f18fee5fbea2b97ed86e25fae05692528e4b04fc2b787252fd62b42baac00917251c96392813f2a7a2d843b883d10b8a3a22392d53d0ade545c48f894d16d25fbc058975516c645f45af865509de5fb47168b3504ae08fc39257ef8ade545c48c80c901c2048c2cc97ed8ade545c48d928d0b5a1dc440186b5015a2c7abf5d51712364a34bf357e98ede1ed2bf3c5ad265d13ce24084f328dd565e44480c911f22464acb84b4afcb16fcae69302afc702d45a357e1a4ae2e2aae5d5cb1e555f7e27b84812b9a16fc21693f726061b1c20a9170a607180423c9302afbb1eac1dd8832afb753142ad89f309ee169437c84d5298a57344ad965f1066017c1f680c30eaa1d5c00f86c71e1a1a2aa62c48109ee5312becc25b0eb15f5e14780d0a5ff154c07592feafab10cc2b047218c9e1c829b3c65726cd5a16b42882eafa716a406e87752de50cae196832b17a15f4618d833317ed515e3d59456af9f09b41f057cd91060f82be5c4ef0b9d5f2646888a0998b0e4466256a9ad5214b2665c07719955f1ea3c88da925324a44a357c581ca0e5c09457c3a5664532676c39719d95b46b688d5c9acb0e441cf8d64982701dc6095789832a584abbfc26f0cae5e22460c3270ade0e5ca7e977f05562302be0c15502a60db2bdfc39b2595))) (q (ReplayFast.packedGroup 6 0x3d4e7c78b3f255a2cca743d7ed302135de6bb8d869d0b38d469cd1491231342e7008d0b1a71399e1c28e851752399c8a64e858fce194c6608b529ccf1de486b4e35a29a2dd26bbd2ad1a5d34c669896151aed107616e858b027e384c08f83cd0a3e3e1420e94231c023d4c7364e13870a5fe220ed661083a104c0568f85284612a46908e851d0e384c71a8e66a35f16b486b95170b9a571c29b853528025f845b7830f2d61435e2d6891b251a49745be8f919bca2d6a71ac2191c693e16252852c8b6f2464acb88f50b6d3d4ebf096449bff0c3ca7e4de5870a49ba6a5d26507be32d62cc94eb11a930d61a790c8985b0a44a254c2b8cfe1f8216ec2dd0b8a047cc1b8144985303249548815102e1664b324c25a52e1da41cf930b16521e2c9b783de9847189c3c34b29873e234c46d91af25524b6ca96853a85bb0b7408f868f8b8a0f440a246538fce0e14187929885bb0b74bf9441b871260c216ec68f0ca602b416e841b165128063d087e0883716b4500891b251a106c6168c350ef25e6a500d14d15b5106e3f3838924ba20243bc86b518510b7605580ad17c2145c92b965b305e348420184a90942106c3bd82dd14022b8a16ec0ab014e02b41db833b0f465f04a8491e1051e5c0c18480270ff605e402e85a72fda0a0c70c82dd2c7232d46f24a0194022b3a5f0cd6b15c127fe48c85cc8ca71a3c4ff80ad0156194c5948389108a3e345f08fef058a0ae415691191a9642cc88987610d8e1e1a5f0d531238a44641a282bd2191194e05580ad13fe211428f965b080612943298be12fc230925f0c0ad108a15f492b8a01159e0edc19d87a329965f046ff4a018b5a53742b68ad493ff35ac61b8d6b0b5a02b45f0838913fe30ac8a687792ce6246a4ffc9ff14024d846118f8f17d93876a2581e49bef19ac3f04dc185723e326dfc61f0f0d352e6a583f307ee611c8404d4ba1923f541fc821520c9350e1fb91129a4354c4bce8cd699bf23d406480b50246165cae8468f823e17140a285712a2e246c3319417251a16b46a18d6b015a1a3c59483891b7e370466f8ba90ae2545c48d928d12324aa42d698130fce352c40483b706761ad469090bc99bf0e2405380ad0ae2545c48d8663282e4a342d69849057a2e646fb848119bd37061c4979b24ba370266fcdf51f1a458c2d383f91eca1f947b5820b10111a3e08f85c5028a02ac05380ad0ae2545c48d928d0b5a35ac28b92570d1e337cb2d982f09421da470e925d100e1f94b2285a69c3b54c408f85c5028a15c4a8b891d10fa03841c492a300ce387497b82bf29ea0d147ef83f930513876a9882b505663d741f883f91c39337e2b885c5109260647c88e83076e458c1b887e530551a3e92b811f0b8a051405580ad0ae2545c48d8663282e4a3448c88f5019212b4c1f9569305e1da4a988cdf2fc23d4c32983f707f21f1c069808d1f0a1a3a66fc4ad0b5a49747c783892766337c273943a9b87200c15b88089b7f36fc6e186b51faf1f9c4044f9187122cba7c2c0fd2dfa0afc7eb4f538ae24bdc7c282b31ea53876a98830d06520fec58087c701a5362ec17876924ba2a3e54793611b192a2e5458d9326c2362a080c1010209350e08f85c5028a15c4a8b891b0cc6505c6a183b72f823e44422833b0f46532c1fd9825299209f486b8b990afa37fe3f086650a2e02ac8e2965b0806128420d84790b4e38746ff82bf1d05435e2b895171236198ca0b80ab238a6124b2d84a521ae138cbf08f8f167161265d495139f1e2cfa7c8cd6b1f22544ac1fcd6b1f21544e5cf89d326c22e9a7c8cb45176a3e3e1d9983e9a87047c2e281451ad6606442285712a2e246c3319417251a246495485ad1ad6047c05680ab1f22136c8a48d4309026074c24984b07d20d14be091c526c23e3ca898ba8b09760948648389131d612608f830d06262674c124f91815602b42b895171236198ca0b928d12324aa42d68d6b2292350c27b86539f22441432982c32a6244dac23c2151fdd35162718ba724ae2e226a1c0ad1a864bf45d04d439a8e350c6a28ce1305e0e243b4925cafc3138cbf08ba8a803138ca008b52b08b147428d82988ca7194c88257cf870e5f3a6a5ccf1250e352ac21d14d25564a1ac20c83724995d7e05a975eb07f1f9caea93cb12f614dcc1ed2db2a2d4f2e9e595d4b07715c418c94fca79725ec05a93cab0730c748c65837877202b4a1f583587661b7c716881512f660ce96d926b2aaa16449bd51698f3645a2c18c6b510114e2e93f8587271560be2be852eb05b19f42394d9b8ae24bda69bcd371b364ab46c9582b97622d145da951725564b0ac14c7c703c9451e0369146b04f19dc3ef58258b7e120427b95cd303e607498186710d8e1f6cabfc6250955452695480c9304a03948a4957f168d60965ad8b330fce608e1d995d4b0435f7c9b08da0b03f1fec3799810b03b006c01084050186134ac0dc0e1025160665709817976a604c5ac58158ae2545ac09c5ad0ae25372c08c5bf090213dcbc693b8a5ab15bc96a576789be5d9a5fec08317f9603e2a28547235133ee1cd839119f5199e3398666b00f00f463c4bfd8b122ff408b575f873604a2694c3a71a5150fe3fb85c106e246a4929855128e535ae6b58009300e15bca8b88c12a7a246448e88f52552249cbaf970d0ade1ebc2e28b331676) (q (ReplayFast.packedGroup 6 0x45349c180ad2999297629d879f184a1bec3fb93370a36162c2e094d11232249406488dd14ba099cbdf8e4f061a0a1c3f09647289530962d69473184a0e2c29b80e52a2e2ccc492826719cd338620d87f705ba107466f853b266e145c5ab8ce1174914ee2d68d310a760e5cb794d318b5a2d5c1cb8d308a7714ec2e6914d0b8e139c5cc8413170114ee48c89250192237452e82670a7529762d68b3322a229742cc8cc1167d34c65ce8b571686039405a8129019224648a695c7174a104c5c34cdf883635ac16e813f083a2e843cf87f716f2337c07683bf28ae0d041848d31266e145c5ba914d0ef2246c94680ad2f7534c69d0837099bf0b7409f841d16f226a42d6841b1ad62e843cf858b0b821fdca688b4b01ca337c5b993370a363094a498d03104a572474d86b52fed340ec2294a2984b1fdc2e094730716309266fc5ad09ce173448c8cdf166d309699b854f2b964ee405884db1849339e46e853a984b4afc2e64ba18b8a214c92685ad16b22dec52e8ce1174d2a3e1c28e7e883b16b420d87f7149a1704a6882dd083a2a3c2c5879f106e514ca2d924d105e1bd41c58c2519ce2e845a84ce78b5a0e146f2830f0ed21de4a7e87d90ada19f45c14ba1960a2d4c59983851982098c05a8ba0984b5b3c3b491d11bca26725d0c5992d112a3e20e841b0fee0b746b597ef0b5a1fdc5268b59173e03941cb8a5d174e453448c80c902522a0e05a8b4494bb5b3c3b48de4949b1be4c08441d88361fdc16e813f023e10743cf883728a6516c92686f50df206040638b4b16e62cdc58480b502de3c5220ec2dd027e35ac5bd441b85ba35ac09f841d1506162c20d85c5109e2df461287a306824da43ee86190ed229343c3851b0ff24cdc5d98ba117522d1c1c28cc10b325e5a526c0ed0b5a147cb3084130812045c0338a5d149a545c2b68b8a949b145c48d928d151e2932612c2dd027e2df46128b5b175233868a68919019245442cc8cc0984b16b4b6787691f212a3e5d087e5266d2a0e20d8bb4949b5b3c3b48385100d14ee1c283e0883714ec526858b0b8a213c20d87a306821f743b48a8f0b161714427841b0f460d043ee93690c322a0c5bc8b7530862cda541c0ed2d4a145cb30840316e616fc99b863d08f1106e3f3841b073e2a0c66087e70b5a2d4c5d28b990f364bb4ade80b122fa2e0a20dc41b16964ab45ba441b8fce16b420980ad300a2c842e6891912364c54946841b1a6929363f38b7b15062932545d6b512492a0eb678a318ed22a3a409d31513fd1c960df82868a7716b43f38f8f166e4ae42cb95bf1685107616e813f1ad614ec20e87251a8e2ed2392cbb51a0635dc5be441d85ba14ec076841d027e204c6b582dd027e107429d87250fce28c4545891b251a339c2d6813f1afa364a392c0ed0e4a204e2c587a306824da4681945b0fba199433894ed060e060c02b81168e4b1f9c3928813149b33045d348138b5a364c71a891b251a35f2392c51f1a8a3a3a29dc41d05ba04fc6b5853b0e4a2ed45268b7d150602b44094a83a29a2ea2409c92511ba2e8424084f7303e33d44eb8b3113b60e1cbf283e10ce21b1cbec47259a72147cb6784130ed23a1a29dc41d05ba04fc6b58d311a6e162c5268a83015a0e7c3f3853b229a204a29dc39f0fce246439280c925524c542b288150a76309436d8129070e02c428a8ce09a6f34c43f38a311a6e2a2c673ccc10e492a2e8a69517156a2acc6db856d304128c628f96cf2cde1da40568a8b252e0e1c6738a3126c134c66988a4d1ea534c62d68b59255a53742b68ba708262e22697c1270252166429d441d85ba04fc2e2884d083a34bc6988d4786821e8c07696a50b16047c5d0848109ee607cc0e97e50ce21b1c3ef862522e134c669882dd027e1714426841d1a5e340c3f38cc1073e1f9c3928813aa2e14dc29a856d102625ec9358b99025212046a34725873e1f9c48c80c9255214ec40a8b9902521b6c3924d3185ba04fc2e2884d083a34bc68183410f4603b4b5285ad0b1634c42b2914d1236198c9468d7d1b1a1de47098523100a102435791709afb1de4709925c9a632a146c385bf090213dcc0f95cd260619c4363957f0fbd34be16e813f1a0634bc6988d7786821e8c07685ad0b1602b408b83851752453448c891b124a23d494688dd1aee19fc04187df0ed2201c2ca97e32ba62e2a6bbcb31163209a419183e49a631f9c66095129a5f0b7409f8b7d05ba04fc7c78b369a070d043d180ed2d4a162c28f96cf2cc2104c3b484030812045c9b0806714ba2dcc1c29297174129762d68a5d151e5f842e6891912364a341c288072fc64c5a52ec5ad1c262974bf08d7d0b9a15b4215942494bb16b47c7925d2f5e340a20ec2dd027e1714426841d0fca16945268a5d1a5e34c46608ba89a6316b469892ad29ba4bb42b68d4781622e649ef8b829a630e7c5a98565229a5dc448c854101924aa4094881501621b6c28a90d69a5f2df4541c5ad1aee2d2c9568a83150a5f7c6984a5d85ba04fc2e2884d149a399c7424a4d8b5a5b3cb3084130ed2100c8a48a4d151e379452e93611a8d2a3e1c29296949b293454785ad262a25947098d8a949b29349b08d2ea293147c743ce13235d107616e813f0b8a213408f841d079a3a1c69c8ba121af2e649568b509a733d4c5d48d39229933d61cb839b19e9) (ReplayFast.packedGroup 6 0x21ec5d3584992a22ea43f3813915ee0e7c59f984912fa2374c258ba502825efc1928adab0974f240a084fd15b62e6407093cab0934b0caea8ba517324e0e27e93c892a32d944a88ba702722bdc9c1887ab08f0e5c43d49518fee04e457b85830f3e20e4a0691af249a0e2c36d8b3f16a603944a88ba525e21be45c78b99016a11f4a0484db26c1254609c8af70b06099c0a0936115b6136c18c97bf11a6237406496fd17322544ad387230d662e3ac1fcc2911a54f3e9e78600b06f13d4bd6582780c6060ac12c1c501115c0e1ca83db24c65bf2b38c9730fe652f2a7ecb5317465774a7e8adaabbb16b42b897c72e0553f65a98ba3061e3a1c5d3841b2697194c5d44e878f263a1a681c267071e0f824dfc9bf08362dd24e0c3232bb926fe4e089bf2ce220ec896861926962d4c68185ef0f0d4d2e09d8af724f22d94896934b28fb050c5d1534b8b5a0e8c08e87690fda0a2c1bf947ca45b0d249165343a87a1fb41bd80c925c1106e0a08ba3026a2bdc20d8b5326860b745c785ab072e0394187838524ca53f41ef85990a6a234c46a88bb251a2cfc404934b0d662c4486b8ba48837106c9c1c39b167d106e1a081411746162c4e089bf0f3e60945b2924d063e0efc41b925f174a16b41c2829127060f8446a88db11064a3496d8599100e171c20d87691706609ca495825823a0ddc2d6888307be0f841918b1121ae4e0c5d2534395ee0e5c072830f16ca0ddc9a1581f82c2464a518d83f303e60dc5d18135304a2bdc51898439ad62e9ac1fc65316a537961c28de494631e8c1e8880d0e16213c5d19837026a0d0497b8a3115ed60de3f38ba315b615c4a8b8919255260dc40a4b2991a62ca444192a927fb14d49fe58378dbe2cfac12c39f304960c609b8af6a5330c6494c582b8f1e0ccc94d5829a2263fbc1079050b04b04d457b4e419c822094727532d86664cb2c10c39f18524dcac0fc39d167d5fe63638600a3f747ec49e57f78f3e20cabf9c6411d995fbe56d8b1100da2e0abf1c61b0849581e34a96069d77124c220840c830b153417881848fc70bc43f141f18d2a07c20c2cebb030a01842b0567b88ca59eabf0c4af16793f4631a818b2bb53dde26c850885830054006808885570aac85897df05820a9c7bb42ab85563f447f682b11f953f4615482c31fa10aae7a68f5105563d6abefd0b11ee60abc7c550b1858a0afc15690b0afb300540068084af771c4470657af8e1e38327c1d7af006200d47c157af9ea200cc7f1579f85e6586abcec11508da0232bb8c7d708ce1a326e9c02f1ba601c2bb3c093247a22a605c887511515c2645088ab2e0f05d400281eeae070c6486d56fd816a039409456b58df24c64a5b567b8c361a2a987c4bb261e5752b39c0532ab103fe06e80ff282d32d62c88cb4aa430b8c14a4f79aa422d9a7aed6731ef23d741548fd29ef30afc1538f78ace73fbc7c682ad216559be778844521f559a60108013015d593600f8011015d5916312942aac73161c2c1850e8f8318643e08780ac5f121c26c5615968609bc59b560b802e007406255d18e3e111c5c34dad992e01dc6d64dd39ba60572ae5d64d2e1556f68f791eb0c3a11d2abfc7712a1944761e0940d22ea157c9f681329f93182422280751f921032814c56f0caa171c93387b49fe7053cbcf91ea9deb421c8148197032a062c88e8ef51fba3fcaab4c761052d544e3028633088e1c6432e54eb8c12248ca74c40d29b3238c44d54cd83a652860878084a937027c10154898fee170479f546bacfe52faa2bc7f725c64fb41b85451ab02570c0798132a877026404296a7004d50960c9960a84031aa410050a5a84a3f4485882b321495096a128fed0542431aa12c29f2e0d508e2e194d0896f23d495484b6a8030c9493e53c38ede5c529d3c57706661ee29b7d2a911ea1b94bb38810a6c3160c2eb531b8d421a741b8531789a2135421a80c2a5ef162c3ee52cb8f0e596c3c04fdd807205a27ecc04d047605d2045c057036e022a7dfcfbf1fb2065c7d14f4f9e9e0ac47ee52bf8c92523a95cc3d1064e452a170c79b05c14ab635481fca44f145c28d878690330e74a744597872a4b2a25cc7ab106912de25c84b70a7a4ffa29fc129024e14fc2a085970b3212ec9878818a35f1fdc41651698f9a1864a40868a9eff0bac7bf5157888a10328a8c3650e0d452611194ce9eff06d40bf4f7b9ef63dfc1608f4ea1b70e348ab50d78f3e20dca2d4f91870a0e7c7a9c32507bd3c5635092269d1f038cb5e83de9d0f15bc9d34e85a6365a3a733c3010bde1e9c86d4e35814e02b4a844e13823a0e440934d2f873e34ba6dbc0ed0f4636da6f2c30f07b536de1a096a49b1b19dc33592e89a5f4aa40648d2e9b1716b42e64d09874e3422680c39b1a01361e00c801f018535f62d694d89aef0c94b274d478aca58ba6a2c7a728a114962b38524913b1cbc44e4d398d565c2269bc5bf278534d62d692b88ae715cca354d318b725222681c7ab2935339e2d9967a99c310cc26c4c9d8b5a3274a8b4cdf8ec21e1a612c5ad0ae2247443e891b251a200c4048dc305864d725d0c11d255203243f8966894bb191c927453b81ca45a220ec09f2f31106e2e6914d29410b7616e97ff08350b7666f841b1ad60b7409f841d17421e7c3fb85c10a76120499b851719c23094681882514ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1de406e941706260b1ac72c57d0fc1405e3cf85871b1a1f82803d0170346401ac71c32501fd63860c381e2adfb0eb4b7e54c18f3e5fdca60882eace31e7cb3895eab1bf402478e8247205963762e08e212e16168ca2958db85d6388245ec28b023a0dfc45e58d989f651bac6bc6190efe63562f7868aa5ab037496a503180ce40c2963c38d258d634e28293f8b1a3185c39386d0816f091c02691b5016e21d444f58cf8d361cb436958cda62e031a9ccc4a52731632e30d942a91531c643d98447036219820f9c093049e12bc45481f2b19303f40158072b18f15841799732b18318ccc6058c58c5e19744988ec70492248ac61c633033a630632e95ef236921de3878635095e02e437588d110ed486e01f921b27f562fe10298b4b17b245437558bb8afe4b72af8c74d10a51ade0ce8633088a00bc30794eb12461adcaf858b9840a4712909c033242562de1028960b16b18740b558b3840a00e48e258b1840a567a086c055021a0212c57c45f3136021a980c1bf2601619e31998669d6300e475858ad80765242c55c55b0fb162a63ec87a30f3a0a62c53c5f50f0d62960e387dab14717d436b58a18eca0a6ab5ec0e32d79627e3f68cc0a33f15ac94450db8ad21dbc86d919f2d2162761cf8c28b1375aac21058998b0e1e8c19f949cb12f18542079497a92e0572c4ac57b0119624e02e80c4b1234f042b0588f823a0dec445588d8afe045ac45c59530994d5e3cf9356b113162c3cf88372ce21f62c43c37b2efa0f82c42c31b21b550ee029803728755a0e3c78818a7ff571c372891911ea4aa49ff9682b10720e4c40c79f281961fe3ec87dd28960d2ac38c68330e161f63cf8839281d61ee31e8688aa5f0374a975331a6625022352c9272621122e352848ab0f34aec4b2896d01924b6c94593878a6e545a4a8d38712a161de08e929cb0eb178c31d87870fb161ce2c3938cb0e3161c23b586f8c4e0db43b091ef25950c060aa81510601455e3049156b0db1fdc1e08370ae0f18d434b82492e0d61ae76391d7236a177449e58698aaa15242ae854f0c7a075c22d8688b0cf05d4af7865a9e3706047108f1ab07f1b7cc1f97beb0cb35ac03b58638c2e1b3ac30d6710e9d617e88b90510492409aa17c37b1a051dd6193878f0eea50ba991c5b10ede4c8ab13d25b2c4e1f7ac2ec7a30682162c9b487dd0c32337aa36c38f28d9616e3ba832d285d616640f85a6ad130474b4456958032007c06253c58d2a47ea4aac267168923263f68771070a0c9c145879311921644b61896712ca14dc9e248c98f260d8445e9695119109ae4aa8b21161209ac5bc4daf8ef236bac2bcaef00ee2dc267bc77119ed6156193830f16b1614e05080c4b0a31dc43bc8c9a99db00840b092e898bb33b4c288c5d071e312ac28c38d072a31328a2c5c1103a4514c1885a6aca7594c53f56578b82595ac27c0eb23f1612e2708b7aa36746ccc21c77515b5364e3b887791b2533de3bc8ab499df33dc62783a319dd60f607680e907894bfe07392feb0631a8c25f848aadab1d3414256cd89fa0a12b0fc3692351549692692ad2b4620b2921c6890d0e1e8c92154fda9fa453c87e870d21fd53f688091090e32443aa65d4cb2a6a549481654cb9f823fa41058fb0a8fb43247f7818d204d4b361bf92cca8f31cccb384f7ba2321ecc886495d9ef62574b6a5465a8ca0a9415d8fcaa8cb3f54157909e810301ec0409403a8ca009a9a8c6f328dd2f762c5834929392ea63989670974f04c40634ba58386587a5d1c113021615825c7c02d2c0a48848a147e38fc65c2a5bac23d0dd52d963c7902896a70cec3d1830495ef15c49854adb95b62e9c20d8b75026e2bdc6b5947c962313b42e64adb88362dd456d8b1116a62d945d1841b16ea28c493c8ba9026e604c57b4b83b07a25b2588c41b16ea60c45c1891d10fa03845b28ba30f46106c5ba833b0ae203ec518927917521f9c6128bdd05ba2c445c783290d6604145d294c92fdd2f7620d8b7514620edc5b28ba305ba2e3c3598ba5108a532a5c1cb65302a2e8a5b2c41b02862dd259fd1872b21232e3f8811d0756232a518c41b16ea60c459f841b16ea2d9408e83a714622b6e09f8ada9463106c5ba929d28f91ef614587bd26d525463f683812d9916363f394028837106c5d48b3f073a25445d1838517ba2b6c9eb858d174e2d4c1a089511746106c5d48b3f073a4a543b48bdd15b628c45d285ad0f46162c3ef867f0cfa2c445c182630ada4d2ebe383e09ea714d4a3c4bdd873a26fe2d688c18ae2172c49288dd1ea516369a5841b967e16345d28951174626fc5a98bdd15b604d457b88c108362e9a5eec5710632545c9598596937f0e142c68ba512a22e8c1e889bf174e214cbc8924d124a2d9446e8d02937f16345d2826712a22e8c4df8adb0ae20c945ccd3512a2d16364a8984315ee16343cf8837281e2cfc5b2838f29fa0dec1e190ee8b1b610c57b8ba712a22e8c09a979115b6249419988dd0b1a2d94c258b3e8b1b2e9c4a88ba32f222474493891b251a246447a984315ee04d456d856f17ba2d4c9cf831f01621b6c37c8b99261a1634c26c53d09752f764a88bdd1745612e1bd838f07bd610e4a88ba33086254408f83d1083605124a8c95102822b6a4a8c951027235dc57b5849865e4d124a8c13915ee25445d4839f3092) (q (ReplayFast.packedGroup 6 0x288c2fd87af0bd21dfc2e29933109a2a143b789f514710f4e065876f0b5a1e3c2b785cb27ae49d448e83d30d49288ec9989da93eb26f42fb85f10dca1c248a048178dca0e7440b4789818a4e7a20dc76f1529032e06592b3131503e61c28ef0819703e406589ac81f3050c20d40cb89fe269c3c489d30836032c4fa870b01f2276a4fac9f5249a276a3c4c39f0836274c065992d01be26f43f393cb1331032e06589a081f3106c4e985f70be21e7c41c8703235d032e4cc801b0be2061c01092b301960e5c1e889d30836160c2de84ff137a17dc2fd8025016a1e2414e83c504063c947898f19059a05bc1248f2914463cf41a487090f3e03e23c4c9bd016a0e5c1e8841b326e006c2f8818700424acc065841b137a17dc38483cd0f123cf47898a49047a09240b7993515863c7c78c8a2b04f6465220dc41b138d4ace20d944093ff15c49b592b32b1d12de25b89fea5d7137c2d585350a7a1724a2192eaab2f1f9c45c552fab8a627448c54f18f3e20dc8d752d1872a4b4220dc9d30836262ca4e89bd13323e3ca97441ba93a106c09b89ac883753c44c285712a2e246448d92a90cc6106c4d0968f2a5f64c44ed441b8b8603d4b569417083553c62e18a17027659644ed89ad0ca62682a4ec4ff134d204636e879b102128c63cf8837281d1e2637283af1e7913fe3c484ff1ad628c227fc4ff138d51b63b78ab8952f1dbc55844ff828613fa518c98b026e13fe5188789152e26b427f89c7206304e44c544ff8806101403b89c70b0226dc27f814108e240c44c254418272271a518c789135a2a5c1ab84030fda0dec93a87690ede28c494ec57b25b942963b790a49e9f100c0098405003616047a7850525394cd62c496568f131e244e94a97935a1e2454b8139028226144e9973b13152a5e4d69441152e1e2499a8a9ea883271ca2089bd0f1215b4a93891b251a5f9c4e95441936e271c4de84e30ada26b405689910b9e249446e946d13314df682890810416444a94ec08508e146263b78a848257047409550a5900e4a349be4f4f880610142c085052881290e1e193389413161c1a2949c93bf15948c44789a53a1e24a7889df130a271c4ed85710b821e7c504830d0676268409b898b01f204741d1857d2a5e2b6a504d29d0f12276c4ef94f1130a26f4b3c89c70ae228244e584e70b9e24640648069133128263cf883b0ae249fc4cc89b300d202d421584e32b2d2786852959d054a0abc7a747898f1226b4b3689e1026e28224f0c9e12cda277c52183ab30ed2786b3694f113c159b6b369679826e262ab36c9df138e53c44c283a930ed571e3e38f5ca9e304fc94ec7891359288604186832cd927f60d58199201d277e3c4814313591e263c489850282277a4fac83910862b0a4efc9df138d27a618b826f07b9277e4fa89df0fda0dec2d68a210722047444189fd07be14dca8b8919123623144f44a21a53a0dec3f6858b080628841c992950ed24b746608a12a53b59f406f898b13fb16b41bd87ed07220474932928b110a231c4f4d28d06c20a9496449df93ea1e244de89df0b5a27f4ae389e90b9927f608e83911232032409380b513c127d63c489bd253a16b450b993913ea27f4c89891a93fb571ca6389e993d2136c27394f113f94a761ab85f70bf6649a50bc0e92cf91e263c489bd327664f41c987ed3282285c070811d27964a745214a178fda0e4c50b85712cf2545aca0c51906ae1e242de912eb27f160c42192f0b27b35dc510593b8bf61e241ab85f7324f1ff4a11567992324aa4aea8a088f1335dc3c4898a947f100c20384aa8f1326f43c487ed25111e2609c8a3f32722abcb3c879f2bba545c52b891901ea649c1e188f50b0e59d454a81330db6138c3c44a3fb27220dc41c8ab1155e59e41bd9517124a23746818a3ea1430a2c1c690a0b27315f4201852c91930e3446459378fee64d62de94d0b25b1e8cc9652898ad60e1494456ad8afa1e8cb5659338fee508ac98c7f70b825342c97c7e7198164b62de85832d593f760e88fdca25b1e1c89654f381ba038c18994f2b2570ebcaa859298f46649e2e180f52d591bbe2d1859f0ac11bb6692838f1ae5177637685dd0ddd5bfe36496feb24b1864921592391a222aa43bc69310ed64862c188390fb1647e0989718b23b086c758591b839a4e4ac8cc4a53135645e114965cb22b0dfca4f5913a51a530ac88c5670caa5fa2c87d3930fb15c9e04c97272ab1643696d8d8ab217545c29a93bcb21319fc3a859078ae25542c82ceb9032a3e92a84d50903fe17d414c47638ec60a62c81d0271c42445ac80c19f201d4dae18c8596a583099c48843a5a6d625dc45f83a50f364b02920c97911f25172919d23324820212c7fc18d20d563f62d3849f27f563ee192983eb1f31e8c19f8c2ab1ef1e8c33f833f0fc14b06071828b25811e9e3d3829106094a96c4e92a4b1eb050c59054af8a6e4a2a170c0e5295e0b82615c583108630aa9b9cba126e557d631795f4a64f0e7458d4911a64e20523b9d2212bcd1dae3b9876b12214d661929358b1e70f0cb3a52bf9dfa4afac78cb2509d22c8ac77c46b0a1d45868b08374b1db026498b58eb838a335245ec0e5117963a63d086650fc1529e3d0879d0eb2529c3ab583981c660e2c73c29b060947068e0815ca2af00bc8ab40f98036009407c96ac858f) (ReplayFast.packedGroup 6 0x168c1f68285043a0dcc14381d50a2e07b40e58f5b0cf253b415b4f5b8a2e3d6a78fc1ed07da0a1c0e581d502623c7c0a2918b23020f34b579483056d462e1f6828702620514a339710a30304c41f68f1f028a0a1c0ea81d72302462c02d9710a30346043fb83ed050a02b478f8ba70b7e59fc1f681312d7205143fb972f2e5a0a1c0ea81d7174e16fc97f81170a965eac8d751e78b56172c56d891913be03245a68af12f8a2dba8c0d18102620fb478f8d0d174e026414280ad0a1e4c5c2d297ab105946061f68285174e16fc41480ad2cfd3c7e1f68131174e026478f85d123020f2c8ce84cd23fd460678f85790b061744098809903da0fb414381cb03aa0a145d391ff043a16941b98f5ba34e0ade4ae953305660adc7ad4f1f82620264061805b00be006c00c83ed050e072c1428ba70b7e158431e8d0d043a37441e682f9232618641554dd18b7e158441191810982175a233c4670fa34ca478f446789a21754ba541ed83da2e9c0988dd131da1f4409883ed08ce0d5c1e581ed174e16fc7b0c8290b4d3c7e41285d69ba31f44233835703da0fb41428ba70b7e04c42628099015a030c02d8f608fa30fb4098846706ae0f1414381d524763c7a233d66d07da0a1c0eb8189050a081491d87d108ce388c71991e71ba1119e3e886db03da119c1f68287050a2e9c2df81310132030c98b80190036017c02d80ad0b4e3d841b387f90ff6512c33794832fbd431631a8b8e9ec30f141e587ab2302115c2e8850e8fa3119c1f68287026202640f681d5174e3d8499491ff1cae0ae46fa41edacda119c1f6828703aa075c0c48285040a48ec5d385bf026216842d2848909961334061800b0086016cb5187d106ae07b47b0d0c505723e220f6c6931ec23b1476581ed04925e2c4534f618c2200b4af3888f112a3b1c8eb886b1ec25c1c81e8f6501fa01ba7b0d01505723d823e8c3ed078a0f2c3d5974b0ac2174c3e897aaad470fb414381d503ae062414282052d460d5c1e283cb05921eacba585610ba60514c46918b2fc608ac8118eed221e43d431a8615171d5a8e102822b2096408c776910f23cf1a5c12481ed23ce584a0f6c24903d959b61f6821d050945ae15090ac9a1b45ac1e24beb82e2479c46f446787da0a1c0e5828504563fa410e8fb102622e9c2df923b1f4a075c75c8467013234347f281d51faa383c0a080ad1ea247fc07e915b1fd609243878bea9a1b04c41f68ba70b7e0a1414381cb24763e940eb8eb908ce0264061805b00163f9470781d5028a087411580ad1f623fa48c5989b23fe3f8c8ad849308823fac1248d0ca3ff16fc98b863b0b4e1a8c8ff44679d7248ec7d283ed02624ca43a58feb050a0a1c102818908ce030c048809f1f621a5c124966c88cf0fb43a58287174e384470796a30d06119c27c808f231e3fbab51c3ed0e960a14b3c85d51fdd59f63d1879f079959e6056850eacdb584c8f381eeacbf62340a2565d86d2169ab16cb4104ce2eaaacec43f150d566e1cf983eaa5716b42b7952b27e542163b79084aacb04e478c55438036008476481350185549600d80211d9204e4061551b8d663092a88c137018553ae09b8f18a98726b44e582671331103e222840ea93b1cfcab754918132131cc4954758e72551a594c39f165106162af8184a8af093cbb34cef98ba33baa20c2432fc150ce1e09456a84700bca754fc9805e3f22794c5b11e512a1e01a8a86a7ff027cc8f53e190864c4a9e5c035312d3aee3d595249d0f183c75d4315862a3a1a4efc5ab13bd3c7e28e8f1e9d0b18547424a49841629227a7c1411e9d4e2e3cf9920a6ff1a6cc685351890e4d4299dc1d92f39484e3099212811700e404552b3838658b23e0c75d0f813c662038f189d933b24004515b8b424f82897c0393235419e113965ca06308b4acd40a38146419a806d65f0011401e9bf80089f8753249c54e1d9c3a456a0bec30102f93efe35397429f4f1464c064fa386625dfa7cfc3152d793cf6005970e9e5315a499d4f258aee50ca78fc5532d453c66c0e80089e2716c4a614efd8ada5f2a195c32706553a1601a84109b5f546c0c380611df935160e296169587178c2f787a10cda2afec72878692a30e9c4a84aaf823a16b41bd97cc952b1fe46a24a878c2a54440ae4a6f807e109c25495652921296e3089142949308d404996189473292451c8fbf0326066c7e14a499492401c0cf81a7201929267d18f9f035a3e9a51cc18b032263fa511c5e5314d27e626f8b9c93db566456e49918ee236ba328c65115b91a96449858d8c22579a27fc39d0b190f4e34b8814824f02d41cd812681970ecc9e5400989fe0f4c06581430012271a27fc9ad09fe52741e980cb0d4a64c455f8907873e21ea352c4ff07a6032c03b814107a65274c9a87f701961a941e980cb130a0ccc4c8877113b60e1ca3a46a58ee202b4555971513d913fe0658d6b07a713fc35283d3206229ba3c4c519225d1a964c5813720620f4c4c580cb0d4a27e42bb8a8706661e2452d879314462abc06e89069447100c29894230ed21fdcb488e85157d1e264c5802100361e224fac76f2a850f4e4c5813707a526f63c980e312150f4e4c584ff07a6269a352c13513150f4e1e980cb0f5e52942bd993313b6032c4de878f0b5a26649ff89b287a7288c3528adb28461f941e946a58196))) (q (ReplayFast.packedGroup 6 0x51407685a3098a4ca467681ed0b7e0f2c68687f50fe62e8cb528c832d6a46043264c83828a03b47ad85e31d9a5a82545c1311eb62a2c0e381b31906152c2a6830706ce6282641ca8b029e07b4098821f26522e9c262941f0b4633b41f68c830796595c974814502c25b32641ca8b038e053c0f68131043e4ca45d384c5283e33b41f6847902c20a1427e814501da320a676c01b0042030a641d53302892a2e5d3821f098a07b45458c832082078417e82ff0ddd320e54581ed0262087c03c87af07da17440a2833d0afe078417a878313c12a2e10f81312d720fb45d38053151604440988ba707da5ae410f8053151603b4a6695329517051427c808688cf46bc1e24079974e087c26281312652136c0f696b907da0e2c05880791af620b48d785a3078a2a2c27e814109f217446e88467050a0a1c82082fd0186021ca0f81e1003e33b2545c25b028a4da45458b7b175a362c48c80c91c262daa545cc77190632841bd8a8b1b1535ee03c8ba7043e13042df855122fd31f62b3932080f30fb40988c7d00f259f457e407982620fb41e583cd174e087c26081ed0b7e35ec03c814509fa174414282870b4e154c7c582f505c65c8c652c22703c101e66bd8c7d02620fb41e68ba7043e1304262932903da16fc9b480ed195231649ee85610a2e3a7c36f807919494f765d385bf2cd935ee63e813107da0f341e58ba7043e13140f685bf0b460d9c6bd80ed1746519c3774d7b879a05142e890410fc22bf263ec13107da0f2c1e68ba7043e1304262932903da5ae42df8c7d0a2e59742d383671af6051427e857909f20a14143941f20824f743f08561294a03dc17e80c3010e007cc0f81e0a7bb0e2cb3e8b7b15c22ed45d898fb1689410617682ef0ddd35ee076857f0dde0bbca994d2f9a5e246263ecc7d00f304c41f683cd174e087c27e814501da07b49b483cb0e8a5ae427d84f70842130426293290b7e31fc140941f067a35ec03c976d0186072401087830c56410263fc13107da0f3407683cb174e16fc13d969b18fe045c6bdc5450a9647fc2d34c7f82620fb41e680ed07960b8c17781131f1531f609883ed079a0f2c10f81ed050a0a1c63e81450ba20264b9182272f32030c0f0805b05c60bbc7c54c7d82620fb414283cd043e0504b3c83ed2d5e0a1a4aec0ad050920ae63e93dd18fd209e6bc8d7b1ad631ea266c82728dd087e0f683ed174e04c44ae84cd2e9a051410f946f0b12209e94884892e31087e09883ed03da2574266882b1eb65ae45d395eb0ab634343d58827234a4ee424484872d56626c06195ab0f06087c142828702c2555c315421f82622574af583ed1a1a3d6caf481ed099a209c3a7821f06e54c1eb5685af260d5ab62748bacabd704c41f681ed12ba133478c8f5b174e20b48d785a50fe645bc1e2983d09a24c5c219801f25d257ac3a796ff0c46187c140833d13c157ae143833d060e06f4a27482bacfa4d848d7814526d20f12266c95d03da0fb45d381310df220ac14396ad028a1bec26683492bd51bee2c480832521133609883ed2d5a05145d3895d0df20a14b5c84cd015a5aaa266c3ed174e257437c8285015a2574b5f83bf07da2e9c37c828502625ab40a282870df620a437e84cd1e3207b4b5c85bf31365c3aaabc21f2aae0a641b9570fac8e169c981984502c20dcc3c1821f0c555afe09883ed2d5a05145d3895d0df20a1c4158829099a5ae42df83c5307a0cf4b528fa781323e9c2d356bd96fe13b45c256ad974e257441484cd0b7e175cb36c5450b4d46962ad882b09a125760988f1903da0fb45d383cb079a2574b36814527f24d842eb85810a9a152cb5285490a8a5ae42df8783152a47fc8d285a7266e59fcbcc84870842193430093fb0456089c31551ff86ce47fab51c5bf0a9e132c2d342f98b7e0be42d084d0acdb04c41f683cd01da25745d383cb03da59b4b91836705ea5ae42df81170a8a026499b967f015e08ac113874f03c20a1ab36c13107da0f344ae946701da54ceb918116a8cf03b4098854b23ff0c1c8c0c0992f31257609883ed079a0f2c17182ed05de25740a28113067a0a047c5c0ad2d72026485180c306e6017c377495d87da04c40a0936127f225727b4c3e324c220524aec3cd05c61e0c1aa81c705550d361e2974b079507b65d381ed0e661d2c098834d090263b21a6c131174e0fb40f6873f0e961d24399946723fe0d3433886652cfa4d847b48145078a0d0497b434d82622e9c1f681ed0e961d24399873f28ce47fc8c096b902d20aac15b82e306990ade4ae82b72a663d4415d8f8aa9db102c5c451ff82620fb40f6874b1e3218643c187870bfa51e41e591ff0799519eb5c85bf0a2e4fe40a296ab2d9e1624c6c87c12d7d47fe0f687330e921d2c39f923b07da2e9c09886710cca59f49b08f69028a53b43e680ed060d462e2d298eca3033c6433f86690cea1e0c7b483c507965d2c2d28f0d003e4c5a7b4cf192082030c98b8019090e3da2820c01f013e028423c86ad1ed35ad43008a9507993d6e00b801d01853c7e233848901851f467b48ed101fa4102233c05b00be46746e841ed87da0a1c0ea81d7174e04c478f85450aa6153c2d085a3022e05140f683c508ce0f2a0f6c13107da3c7c2a2828703aa075c2a98117028a16842a78551174e07b41e687d109a217548d741ed9e3e) (q (ReplayFast.packedGroup 6 0x397aa94c0491246111c01592509147082c11a88a314914f669ec95290aca15ac61840f18fe61fdc3d580f12fba191c0c1801701ee639ab6ec63323f55b368779051048a409aaaed0ef2d9a42ca962c7f30fea4b14aae56cd86be4142b5fcdb714b15ad61d08c58967f13b459f949ead4b1c344045239a4723b12b50c17b06115536324830aa90b5534a4252dd8afa4b72b44c405001233b437c84d8a5bb4b743be87d8acf31de464e56658f064462b11c11d2f61461e8c38802a5bb186c30c92dcac03003c04455ebad762022ad5c255204d555e30286930cb654ceb1186e8aa1f04bc1e254cd8f3e160ca3d86190fc1330e65e828b198548e691c9020a97731dc1c78c58a94b15e465554a18c8a10e2a33c7df1fba0adaa12d459204d508e8f7941f8c4e4b2a9eec247049e40929ded00904aa41f2990c8c511a54c1e0ce9078a47306a47d25231acca4ef2916c30f06f60a2c84f4f538fe20e4c1ef929b1ea6236a65cccb9076230e28ffc51b0a3a0d94171829c9d2f043c0464173847a05ca745c24304e537ee6fd8e970a423a2a868c23d21a13a564008e94a3ef065c78f51e7836a636a8cec2392849463e00a8706a317146c28c94ba9cc3077451c8b009cbb39842908e5ca2ff18bc30381ad0f6647da8b2c1b72c2d43460c982cd02e718d40b94fa7846e5802611c51b0a2e308a7c5c039039a5282719c8e7128224dcaec865c9c63037456d4deda0d2197214dce330b46146c28e829b06e20dcc14c82e31c620ad46f64e2f8aa6151408b429b8a36147414d8e331c5e0aa46f64f7d8e160a1a78fc6331fb13a7e30581910c66197271bc7312a8d384e30b873d0d11380e11e97889b4f00fcbf14d0d888a508a653c72d0d361c0a652c3c11099325e0228070992b06f466a4a4d809a09440b8495d806e146428e80992f4d20ae4158e170422380a415c219041a38da413c5451ef914e631a95fb2f921baa293c4af099b57ec44f8875017107b6317802d0352111c050d50f228501e603c8ba707da02840f684f30e6e257217bc56b0a4d07b65d380a103da04c41f682f7028a0be6b9196b685ef2e9c050842d00f207b409896b90b7e0fb40a0858905ee13043a6919b104e020c23a82f9241a47a4312922d10a50be6b3e918e85ef162437d92310999028603c8131174e16fc1f682f7014217140a282f92cfa162c29c8827149a20ac37784cf31d932261c29294905701e409883ed05f259f417b80a10b8a05142c58ba70a7216fc2d3854f105629346bd8c838e6e213a526c74d0a1d20ae41288372db9209e2a980ed30b20f3229cc5bf0b4248e217cc2f707da02842e28079109a04c4b5c82f707da02842e281452d5601e45d385bf04b60e2c0588823104a207c17c874d1af6168423d84890996030c02d85610ac62934057827b10560efc41385ad0b9624645bd8afd0a722daa413c385104d20ae6418d6b104e322441583e299130cc418d8c3a990717142d68b950b96479c48d8adb171220044799306949b0e2c526882707c220ae46d92db2f21209e6b585c51056209a526c5ad0b96249446e83e116f50be603c83ed05ee02842e2885285ef01e45d383ed05f20bdc4268853103e293217bcba7090201e41f6813109ea0bdc425873731d90be61f682f9327e257217cc13107da01e464182f90795320e09883ed028a59f464183411b6e03b48ff813107da05145d3848100f25ae42df8c891f4e48c2644c3bf07da2e9c03c9811109d320e09883ed00f20f3417cc83712b9028603c8ba70b7e0fb409880a1079a208c412881f2d460bdc0a282f9175a20dc2c5850f09a21684244923685f304c41f680a1079a0bdc65287af1722320cc328c65192e434464042f7974e01e440f96a3104a04c42ea84d10b423c7a050cc891a1a028403c83bf07da212c6448d0d014204c4b5c82f721ba1e0a17bcd0d00f21cdc3a182f71912174c2ea81ed02625ae45d382f921ba108217cca9519da16fc31598ed0b42122424384cb0186006402d916485ef322468680a100f2175409883ed174e0bdc39b918b1a1a01e45d383ed02625ae464480a105ee1cdc2ea85bf2d4613442d0822727f50bde1df884a814304c4b5c8141282201e42e985d5077e33b40f683ed174e096c1c580b1108659f4143833f23061f7c3b482f901be157417b91e1013e02841b984d10fca1b6c64a8ca7102a2df2653c97b24d604a45774c95870a0f8448888d311aa03249468129100a329c3598c9485f30efc5d385bf1b4e5a8c17c8561244e37462f185e50e01369e09891fe9a1b32241df807902620fb40a2884d0b160d0468642f9974e04c4b518dd105f20c1a686c0ed026254ca641cc831b4d329609896b907da5aac86e8144991304c41f6825b071602c4644807902620fb41e5881f104a34340f696b9174e20f48ce85d502820a141438dd1282232942df82ed0132030c98b805f26c53746bcc80a11af75a8c2684c8995f22ddc5b3837b2d11320ec328c88843f2e4457c9865175901e609883ed00f20f3410f9329078a46bc2a887f7174e13042df85a6951704c4b884079843e2a2c5d384c10b7e01e463fc5170b4d01e603c877100f2087c54587af174e13042df85a70f063a8a545cba7043e130409883ed15160a0414384fd09f6051464183bf18fd320e09883ed174e087c545828709fa) (ReplayFast.packedGroup 6 0x4f3aa21c4df288655129a9d3370ff611e497997d48fc71e8c2be85170fc60c1294dc7a30afa0cfcb134541a5360f7c2a0853526a5490637292412ba9660e28b97b71df51f8e185833f0fc5451e2749146a887510c2e65981808211cacbfc4d3001163b635998ecb2fb3be4368597b873a2d12cbcc7f132a965de1b182371029363e2c48d8ea6e70e7c9b94c4d873a0e4c6265975b04e0c22cb9c39d073e315a625c39d189565c61ce8399166565be12f8b40948f291c4cc8026b2db097c5a3596b8cc2552403a59698cfa49c2cb3c32f2699659633e858724e1657619f9494b1170e74cae4817873a1b9440b988b2ba923c6478939e98970f441cc8e0118954bde3d180ed25ed658ec138306a5330c6494c53b989ea4ee2c13c5610c92609acb0c267168d657e1ca8b46b2bb0e4c67e46898c361a22905c7dd24161f82cadc151029e076a377c6ef06e56566133934ab2af31a41ce8c4aa5831b7c1ce87e72581655636f839d2581654e41e92f0b2a31be49a446cd968a2bf45d8883d2e9e031c5cf80b51e751b1636686c4b29f102c646495592aa2ec2ca6c5e30cea44d2ca5d0ef07ae4322ca4cb4504c62c5aca3cb4504be2cbaca2cb6b071e2d12c73c27b31cd650e3d587f7077e5d32ca0c1d5037e37ce3d583c31be564f63d583c3326964ee41887f52935649ec9392e2b26b214c41952e59e3a4b948165933878245d29ded3bd1e3952fea5f8832b25b503cc93c3c1297d0dd61e08374a91f0d04004858b106e1e7c2e0867d0f9a25cc9ab851b291e0a52c90cff7045d523e00b80e7291d647e8ea822eb2370c3c5fb5689880e5a22947d28f2a2d460e00c8011010e460ac7dc5ef31f564569749452b2272d241c78b32b217524c0635901a13e405416a90bc84df09bc5895277a4ee168c31e5321861e4c82c7fc267166563ee2fa8702b1db13b439155eb84ce1accaf558e78d9219d43ac55938f1e0e74ac956b181c25ac2c72c7f11221165e18d8596b1b725947eb48f1a1761582440c88111e1635624386acb1a31acc40458ab8f3e629eae49428b14316941b75897847e095c39158938fb61e743c34483afb61d546d3848109055a1631d87e09b4f1d646d384aaa58b4b14b4257c7af8e42041f690eeaf8f0fc4be3586fa55a514a990c38d06ee0a2c99083dcb0b30e4c4dfc37b137d4c869908360b0a7131c09952f78b160d043ef811731d60c2255cc3410f464bda241c4830e112ade55c8ab7004d5fe61e192c524555f1e1fc9072a5574aac6c546c18d825fe229ec53d047e12eabc4d2672d21552e1cc954aadf7187431387dead47041c7dc54a9856a0b0ca54554f89b20022a53d4a70fb5552e1ce8cf0a5330e642b883df2a0a4a623dec3ab023a1fc43de553587661b7c61455058b1e5f1aa35c7f728d51ef61bf87bca9a319fcbc4546b8b860f04a07946b22e9532e19283e48eef1b7c1339820820303841cf87e71f221db43bb832511a6235446b929b24ca0324c4e928d10fa14d43cc81190236606c7eb810126ba1a4c022802b12254dde953831926ed525e96d981497ab2f545e952bf81465972950c2fd05fe4afa870d4832ee520263f3879b01ca0ec4950897512ee4a3445f88031012370caa750bb80be153c2d396a330a5429ea4b8e84a0330a641554ff7807a05a27efcef11fde06a48864fd3829e05541554bdb86560c941918bda9f8f0cac8a54fc5801216fca6842af855e429c7e982bb217531762f398d4855f31747ef82af21c13ea60168ee5809218ccaa54edb8a92152c3264ec1a09a090c78b4bdf9d822f7cb0d8edb20e2062c80c4edb831a6402760cfdf1f8e06ac0c98ec12c363ea25efcbdf1dca067c76d4bdf834a2f7a2edc5d90bb61baa7dccff71f725bec8404fb9aa0a08247e34fab880a101c268800886bb532c1ae8fab0412085c7dc4fab9f8a08447d5435da99654d410c835cb07f073c8ec583db03a1342c0fc549315560769f694b509a560363a8893903b931f62d78c7cafb71d5431d875883e71a5c0f9490fafb6243c62b83a919455f8e11d9002afc318743119586afbf00e4a6757db921e31d2be6c039036e471291ac69b0e4e48d2be5c63d0d155ea614590b6a87b0474bd4943ca7df189c0b54ee38bc64fba343d27907721a1c77187a928e55f1630e8686af631924b0b40e981d24e3205fc0bf23095e9e58a86b31619488e1b6922306e14e7610d986e99a732cc61f83b319a53e0658a84ed161932e685e8fe105723e02078c0f12739310e3cf882e97af310c65c8cac97ab2f542058bd6af3b03acbed47bb8f261eeaa34c5a5105213629c4c5ad19ce13b4a3450cd92ea4a34c8a50a189da4e22835c3e12003234c46d8d29a5524b6cc854cef861e428262ec2a1054a40025e8d0c120d60f548664bcd98ba33bc5e683a1075a31aa5e6cd2918bd0c5e5e88bcd065e0c5c5fd546b8aa251aa441c11d0722220c1ef53958b0e1e7c41b9394af17154435192f2af132114a4a827f294e1f82bbfc34528961f6abb6c3c129454fd602984c7197538363868e0c997f1c349fa4cbb813e03125e8ccbb17a22f345ed4cbb997e32ec1908cc6997f0c645e68cbeaecf5d9c1ce839f18a15d9e68b839b191d5d3641a8737105d226603788992c255d2e30581a922855d0e91387d8ac87054c8a89642ae5f15f42b0570f8372)))) (q (q (ReplayFast.packedGroup 6 0x4fcbe38bed1b8e58ac6e48d23110a22343f888c712fa65da67fc90f18ea32446518ca127ce25d494696e093e7050c1d589f319fd28260cb818b032a4434b508fee93e75a2409f8a0913e6141ca1e867f068a09fc8c194d12b6615f420f8adb21f62e142058b90a87b02347788add170a01b458949f3ad121e7c37c89f32fee1fcc3fa838b07d20fb4be399af198619fc8c1977f28aa56cc2be8dbe9987023477881ab162528263cf927f29f219f42c38a0907d20fcc88698dd2aea420481390b3032e330a67fc14319fd50a659d80b5171933fe09f8af917da30c4a148cff1a9e1fb41d1943d2f8e35bc6915429877643bc1d38b4099ff01dc67f5425823a65e29d5c0772755326e649994f193531ae6428c6b0796313c1d490eea6bf5e1cc328b609817302c03b8c0ea68b2b8403b8ad6a363091c8134fd795e22bf432a8afa9863359c03b8d7097db30c460e4be797ce01dc5f64dc7b0ca36d46b39191183935be1188235046e50926adcbcd334534265d68c09b0ca2e421d5cc09027e0eaa604c3ab1ab630240a099c522263424a428ca09ab730241d581411ab535b63bc91189ab72e4403b99bd22262eb4684c58b315530261d5814133650eae1d58c09091f050c57c43ab9812123c1d54ce58daa3394889448f8286123c5d54d018a1e4412247cb671cfa2e4403b85b30d66527c8898965291a2eb43cf94292b921884b1c90fb091e441267fcd4107460c84cd743038ede0c0a67dd7211ad9327e67394ef25ad30261d58145181233ec57d8c9f15da0e3c5744c9f95e605143599113193e33fc46a928d19ce2bb267fc3df15fa0ccc5634cfb99f601dc6808d09072233fa684cb6915be03849a292d7311e0c34442928d29b660c43b4858326bd340667d86b32226327c68483911a0134265b58ce712ca25bc06488dd2c565e5267dcb9319f62d8456b80e1311e099c59d4c0995de05145b8807716f230241c586b3222635bc6848d5a9adf160c6b74d85a36214248824d6f8f3e5724b744c098d66444c6048d5b193f1e7c2c198a69813527c4b280c92c562b4a1d5cc9f1b8e0eac6048d65873e58721d5cdc715de2df41d58b5c998b16cc7eb4c11811a3bc45ffd9b115a52ef65ff8bbd18132bb41c98afe977b66c45de4bff97fe33146b2839f00da30225ffd9b118220eac5ff4d699ade36141c88d689b8f0f2c8774db1a9da2e526b7c39f07563552045cef11fde022c8134c9f828667243578c9f16ce2ebc57c99c31721327e6e38db11ade327c2d98ba131b56726cde9112b38f43247f7947d034a584477859c5993e1acc64859bd97221acc5d54ceb983a2f14618c07718613396cde8ceb0d663392cd9c3cb336548fe2f3923e8ffb1aa43fe50a58f1e1f9c85259c3a93e2e844b259c1840a0a12cdfc03701a566f635a86bd1b6166e6bdb997ca33f1f9c8cf42d585aa33cac51c5e7314545ae8b58fe8b35f66e41f499aeb377091481659b9a1920fc485e453b876214eacdbd1b3223166d69438b36b367243c87759b1961201b45b759af87ee43baccfc479333d46364bb88bf231966b642298f69a5b0ea41d78d2cb35709f442283faad433f747784d9987d60fbc8324d839b321acc6c14c498f220e3c69647ad8f5a5a82622cc45073a31226a6d1e11a9965ce574826715f542e685c9973194566a60c58feeb29b0584ca65425a22e509479d59958d161d4ac26d84d2619644e0dc875292576654c8948cf84be2c0a3f5c697009218d412487e982ea5f243744791871a0e5467e43b58fd61fa41da87910f6e201446786051255669e5a082631625115e22b8684b34b3a245dc59a3878a43bacb0d96117655e061748560a4c31e4c18d91a0903320649309780b3430e741c98b34a6f30c6c9bc9690aeef5ddc1f246c18d8212aaccbc2632c29049e09380b5332e2222ccfd50306e166761ce9696955f0e445575919807e646243bc25510ed22f61d188bc85c30ec41705861906e6182c18c95516f52dd631a8b74971f063c5c7574b8b4260c2270c32709c1559e7d5956697b70f445ed4e0d8c0a383218bc3d1062d103e304840e9b9f1c4c6e741858aa60612a89c19d2a250dd63fb8374a99b00b4ba5539990725332743c02f1d0d3dfe02e8f7ea6a300fc9cc515b89f64d422cec59d22b5656e37a86f10df200243004081af82020270ed95b1c39631605286d49d1f0c9c7474877809a21dac45c19d318959c641b9670917b1fb445e58619f5661829abc83726ad4bfe2ac92fe9deb062477a4d9181f63642899c5a1226526f62bb89bc8ddb622c37640b7812602da6e7c24f1b9d616e06e985a997f18bc65f599ba0223c8c12a90aeb333564c5744c0998120e445e5554d895e095429c5161a2c21eb4aa6599791f24f52ccac38d072a2cd2075c0eb0ac1664e4b0968ab3231fdc9cf967f063d5dae3d2976ab1ab1bcc0fb98d4afab16fc3d697d4b31f13142b0590db21a236a9eac47d27a9553e20284072a9d4eb699b93acb2f30e444454dc59b8a65e46e4587b85da61ea8b0c47922c21802bc0c39d2f0166361ce8ae8b3171f9ccaa8ae8b313194c5d7598781c20c9493253d589ba4f52cabd95707320e5462d578587365e129bbc39926ed48ce28b9232b30b582c8ae48f18b8623c2b13c38f168d551637c94bc91e31e8c47844cf80be133c65d53cf88f2) (q (ReplayFast.packedGroup 6 0xfec19d890f0766231a18bc6ed15f204fc41790ef07f627f41a2831693fb23fc1d688c79a3201dc691482f827e0e2ccd78b5506262b7218bd43d0cfa161c18b8f3b2d72031c89d94fe8ddb096c73f8e830dda05141d480791e7620bcca180ed15f22d046848baf16ee59f42c5982128b6609cad5482f9e760ea41e68af90f232d0405a8d0917361be4a7846ed84b609fc09f83f32f8e50f486486ed0f22650ca7c8cd3105e0ecc487482f978a0cd4650479195f20ecc1d68d5124f223fa376c6ed19650d8e2639196817f02fc045426f975609bc5bb40bf817e0d8c840962d16ed0d8e05f8363075343bc1d48791249a42e4ba44791a4da380446398811b2d0ea662b8c8121720e549268c6486c702fc143814515f234245d5967d17ba143c2759104817f339409f80bf21022be4684927906c60d141fd83b707523cec5a08d6f20a24ffcb95822333910ea684083a9047635bc121902720a2297488b43a9868a4324679831317d10d8e93c9081287a161c18b8f3b2d7244ec778836321de0fec669833b032a387c813436387160edccd78e1f13fa2c4a18bd27921020c5c87783fb06760ea218bce7f1d060e2c1db99af2e16409c11d8193196502fe09f836319ca3a0c12d827907e65f1ca1e90c9085a0c5cb5c913b1de202fc66981990362409c91d910c862f0fb41f990c904b65f1c6728279027e3cec18b8cd30dda092c12b9051222e086cce346ed86522fa21d4c3a904ae0944c8143a998ae5c146924317a49a1fdc78d902704a20b3c67940bfadee03643fb854b2652167463f969c8117022c09c80be85ab4364813421f840a02ba05fc0bf01160c5c840821f0dda0ea410fc21f026e03d479d813502662ddc5a0823b05aa2b7218bc08b017e0c5c1d486ed8dda1c8a1d4cb41026e365c6ac83a90e4704c4877455f806e44ea18bc08b017e096c5a0821f026e03d479d813502660e2c5bb8b6715ba2ebc3f8891104aa0b5681382eb064a432205fc08b017e04dc16a40bf817e022c09b8b77062e04c48778791189233ca18bc55f026a04dc5bb8317210265bccd38f3b0e161a048868b4121b235bc121902720a2445c8c793ae862f0c5c2afcb9116822e142af85072a822e6a2afcf3b0df2445c127825520a2409c69c84d9086a5cd218bcb770e1610ec5aa8add0632432418b81890d0206ec0e981c7221a409c7788fef0c163ea218bcb411cfe0c5c2af879f0b0e254a366cd191a22102c68f455f96aa2c4c0bf9380875759bc88640bf811604e405f429d8d52526a05fc36301162eac14e910509d6157c216813716ee02fcb1686ed210243bc143989907c204c44698f3b22f2134c95484871a720eac38090510c8e46c2275c4eb1721157e05f821f826e087a275c4eb2d790f1e2758b90853b143c05f81371cfe087c07a8135053a1e8cb1c938c853b087c287842d1d060a74b1686ed07c243bc46992a907560f1c2af968306664324177920d1b7a4d945cb455f9b8a35c21e3cc03297230ca1d5cd2519fa59ac691429d9afe35646828d97297225d4946949e843f0f1c87786ed043e34b468240bf817e2eaa079c18903aa074c0e381bb221a3bc47f790270c16579ca718e9e817f04dc09a80bf01e644144f682d5172244142758b7716aa5af4b168319085a4204864828703a661c2079c0bf0f3e39fc2879639271a03d4097812d01e502fe09a8137017e441414e82d5878643bc5bb8b67071e2d0214ec9ed16ee2eb41998c34817f04d409b829d017e35fc6b38db31a82346460e8d03071a3e7a14ec0f5327a0f0cc2940bf8a1e04d409b80bf21de03cc0609547326a20c43d487f5030e526cc2f8d050f2233ca079d0ef026652fc79d915d0abe03cc37e882f030e1fcc813829d04a20b5485940bf885a04c479d83ab0d9a58b43919117017e58bc127820320a11c8e1c583e111b2253426d86db0d661c8a366cd331b2a30341908c348757341469197d118690d8e5d5850b220a5a645c8421f9ae635441d08d2481170eac1b1821f02824c4c6ad86cd1412305c63598f9011a3bc45de90ef011635dc5af806d160d022e5688ae31592022c9b94c6b843e356c3668a0918d6305a63ec0e100ee0cccba98b9698d70f2c8778d69073e0e6c03b8d269827304c60c4c17a626050460b98f91821305e0a08c0b01c24eac5bd4a0982824c4c63583cb21de305c27e8a08982f4f24a5d8ac715da4cb457f46cd9ab6087c98981410e165d3c0638f3b091e282436698f9011a3bc486f8bed016a2d8cc248b0e97db2ce40368b028d9b4d149af86cc94132b1c50498f9011a3bc4578806d15c928260638f3b158e2bcc57a8afd15da2bc45748333071e432487783df05d6234c81388f504aa5172247caef166e02d45b94317862e0d4c864408b8f46123c864927f0356064c0cf808a843f087ccd981451d06435c5bb8d5b1b6e59649b499a728f242024f9cccb19a1243e6da80771b9123fe6a080771a9d231e6bf80771b29123e1758a09204d0f4e1aa90c886c727cc1d58bed091e050c3d7870b121e43bc1e794f90676432409f97c707da330c0c4995d335a19fc3b4857d221a5c5c87d8b9119f6047430483fd1862232c5d087f1029a23fc60b942d267a221444687950f32231c4be93d307a60d8a60bcc1718fa309a618cdbd081636a25f6c14313e6243c67f8c31023a) (ReplayFast.packedGroup 6 0x45d488686212ece10fc87d43a9a1de121c82883710fee5d9c1d4820f0755121e73f8e8307a7026c8b143ab9fde47744bb43a996360e6c622436784f64c4c38583571cfe3a0c03c961f1e76414417f91130e8a1cb488285d7222e1524257824f09ae2cf217fc2ff041e3fbc0e481cb03664774778910d204e59bc30298c285ff024c0c48b1b03e2091c4539027112606fc0d981bd221a3fbc77886052bcd0bf682882050d5e237c11788a7036a073c0e6885b204e44344918ef08577409c349853882f31fdc79f40f7817e050c07b9081011602fc09c814102f224140638f3b091e5e4ccb982bb249a626463e8954857704e448280c71e76123ccb981412f2639fc74186cd0fee169c051913306e60e2c52e89551b223a3c5a7417981ee4204a61808b017e04e40a08e7f1d0636140bc82ff05fa5f0457782bb0b061e8c19f87dd0fc2186433684790b4e0dbc2438c2c85fb49346c294c30272050473f8e8305fa160c9b087a3067e1f743f086190cda0d9c79d8d8709823caa1b3c6191cfe3a0c1b385a72cba1fec23c90510e0205449ee8a3686cf3a0c24384892e96445cc31824322261c4468342ffa49a420409c81412f266584cb98325216a432419f983082f3361407b9081011602fc09c81411cfe3a0c0bc8bbd0fee169c41883a905fb2bbc15dd831181636445b841799b0a022c05f8139028239fc74186cd0fee169c1e9883081ef02fc09c814302f22fa40bc808b017e050c142820509c20b244fe924d0272050473f8e8305fa43bcbe082ff0b4e1fe43fd80f71e7633b4b5c941106ce443415d966f2f6631ea15dd0c923ba4eec7f782bb22310d9ea2590e1290605ee6c9911881ef36141428205059227f4864924d1cfe3a0c0588b6f1d9203dc1b391dd3196506c34f81e1222605ec30086250fb63dec6c14367850a08140c490fb12ee3fbc0ae888f1d8e29341d542ff82860a142d2821d06e10bf60a18285040a0b244fe90c906ae39fc74180791e762dbc25e836682f3022c05f8143050a081427082c913fa43249268139028205e42c089050bae1c1406391171e760bf4877832517de2b1a17ec2c9040a06241ab8e7f1d064afc8288725247a3fbc453889310b60574afd90fb204e114417a82ff05fa1bba0bcc143050a081416489fd2192493409c814102f243bc1928bef17962edc9608bc682f3050c1428205059227f486483571cfe3a0c03c8f3b02f20d9e2d3965d06ce4144859872505423fba392c205031207240d982291de2409c8898045048e2faa0bcc0791e760a1410282c913fa43240c48141097a243c2c187a30fc21c940e598cb204e3fbc0bc90fa897b0a141028d8500f203dc79d82c913fa050473f8e83181a4774c65910d28363bc40f0844705fe0bf488285d1097a1582606c285031243ec4bb8fef02f20eae8138725037a0eaa4bbc1c903960eaa0bcc20502ba223c7638178921f0c9c8d54179809a243c0b840f7859227f486481890016010c07b8179086a409c03281d7039244347f793a9113622440ae90fb05764eec88c44e1811602fc4bb8139177a13845f4c90517bb031c2478f3a977b0f348778d0b18be313c1d78c8489c3361404580bf0272050473f8e830fee169c27088318fee20c2270c3a9069e4324270914a92ef04e40a08e7f1d061b343fb85a712ee241489992bf06e609bc52ed4530d064e2c245801d244925de73f8e8302721b343fb85a71b0a25dc418c831281a12fc2a585d692ef361409c86cd07a2050473f83d292a7304c5df490f848e087482846cd87a20f348778c4b19ea655a1e9c26f07534d84b3e8d3684df0f441a792b9219102fe13780bf0116243c09b8b77026a0ea4a1e8137273e03d473f83d30f46161c4a9938d2ab10f4e5ed83d2875304dc09a83bd07522dda275c977124e3c921d4d0ef249a13acc7b995d313215f4a3f90fb0d9a0e741d444eba1de493416484eb17ba42045de8a5d21912f765d7996f264d2ef60c4870b03aa06ec0e981c7221a409c7788fef0c665814450891711a23a7c21d8447220a1d1439c85072226445c25682530d261baa275d0ef249a09ec84083d709d634646928be91a462e3e2d987e70f1e5acc7924a098876141a487c0bf026e2ddc13780bf0116282448749118fce2442504ca3133122d52487c0bf026a2822275cbaf2b262eb2137c0bf011604dc4878b77026e09bc1de90ef249a03d41648ce5040a58b484089fd21922e3c3d198990612143c39281bd220a4434778844709d636925c7c13514bb29741ce8be90666348a52ec3271b9127f60e981c703aa06ec7788fef221a409c3058633171d243e05f813519ca081409b826f14ba1ebc4fe962d21022ef448790c8977b06240e981c703aa06ec7788fef221a409ca66860b0c66225c48b865f0876111c6804a5d826e3394102826f13fa58b48408a0901f62974864830f064e353a52ec18903a6071c0ea81bb1de23fbc8869027009200b4b1094cc9413243c61a49fd826e2dda137c28704de4202487c3253235231e2b59358905f18e402881748f2347dc81346ed8202497499f8f90862f0f7cc4e88d2817f022c18b80be875330c46da43179cfe3a0c18b814507522be437683cd01da3424b3e83410b16516c93f99632ede6172376caf90f223cec06386f929e2342218bc6ed15f20c5c92683b721de))) (q (ReplayFast.packedGroup 6 0x480c33d86830d0204dc07a845730621e2cbf440f39de2444c7f7808b008e420410a81a10b1a225c48b889510d6239c308802d0b8a03cc0c2910d0e361184b378c972bfe3a7c79d91172922409a230d1131fde420410a81a10b1a2244458888f23ae00fc2309051045e2924a138f3a88c3026c8409113221a1c6c73f8e830a1e141c3a89587097e1c1c79d965d21de08fc1394451a19237047f741859fde42040d09113042a163444a88e701e6420410a81a10b1a2244458888f1d8e022c2e2850f0e161cc488b8e03204e3a2c79d97f3038605e66e090c881e7420488991051d0e43ecc65910d0eb25742023cfef222639fc7418047040a083c1e99050808f3fbc3088ef10b8a39fc74180f3220a05e42c68047111e225c9a8803f23ae245448b910d214641440c2843b08a2012c88b873928ea142c79d84bf30d6581c81390ef0c8e258c2d394690e01061634a91050b8a4eec287850722321c2c39c84ad222e16b43ff862f0096457c32d86e70ada09343d8897082f33fbc7788e7f1d0606247ef818f034a1d2c81390c90a16143c3209771030a10b4454856080971c34afe4047a1f644142e28ef10c22057444b891708c2143c21d93cb298e24642b28e7d1d0205e48868dd3008e01140258f3b121651d431891170e1a19720bccdd3008a01240bc44618e161d2c39c910d222e1114afe40f39fde3bc473f8e8309b625dc87d803f01e606247ef818f034a632c2308453204e4324b4e8641030a4834454c2f32e1503ce26d8ef1005a163444a889710d6245c4fe85e30c3618948869119088e1c64a8988a900e2409c864804301e6060a4fec03f1de250ac8f4843b0af601c4021804500923cec813923b252255624bbcfef0c223bc473f8e830882124c7438a8711ce06247ef818f034a250481390c92f5e190488b81850e6658c40c182e500c6649497d4955846a08c479d9027036e397a418c6a10dad1c9604f91628ddf00e48a446d38c4608a475846cd8e56551a345d4752c223cec813819130d6223c0ae45d19d9a3cea277c205299d138621f840c897b00e4029958703a202221d5c1b72c1d0da61b484ed2da50ea610286d486d32e4c2778b7e84df44148898759092609ba1b3c62128550bf62238441221a09bec6590fa83d71b4c3508fb882f33cec91d902682bf3bc47f78fdf031e185c980902681ef064488640bf8876075c0de845f221a409c88287191d3d022e05f814101ee022c0af9313011a3bc40bc81eb210209bc58088cf02820bf20f8ce7f1d060f4c9be41eb82860a020bcc0bf028203dc045815f26260234778835702f2420413781f10d920894818931302820234778908104de04e40f5426f9cfe3a0c0d08195035606bc7f7902721924434b1886410c3a0bc4179868b0b06609a0f8d113011602fc07b815f02f2420438581f1044241444518f3b04de0bfe09c80c684df4c4c27e95872fc24d84bed868a83e3444c840820502824c4c0468ef11fde08bc2c6889511ce0504989808d1de239fc74181392eba518487d8e8717aa441427e80c7257e3cec877823f17d905e6115827d02824c4c0468179044e3bc40a08fef1fbe06943a590c926c20d520bcc21d044e444c8288695040a0504989808d1de20d5c7f7858d014a223c8eb81f101263cec09c80792f3243bcad8902682bf057c1419081028609aa0afc14102be42040bc905106ce0bfc137808d1de239fc7418ef930c61a7c886966f035e2c2a17fc14103ea0bfc4828139018e3cec11a8b0285ff07d4bc9808d05fe3bc21b3c17902be42040a0911306ce09bc0468ef12f4e06bcc90910c86cf5e9c0fac3d1332d05e60af9081028207d4adc8fef028605e41378c1082f30504bc98179011a3bc40d082ff962a099c5f641f5828207d413782fd82863042137c143120a04e45ee41f5a226057c84081412f2605e40468ef12f4e098c5f641799cfe3a0c4828139257e65cc8778179073e65820afc143050d03de05f808b02be03da0bdc0991e75057e09c817b02be07d40a18bdd164213f42eb854927ee09bc36b86750c461d5c9298fb884df4df4c0e875483eb057c73f8e8307a6057c0bd9081027241440fa937d2a3a3ee20facb1b1ade2b9c59298f900ee651a0afc15f0272050c5ee84fd26c20d9a0afc17b210204e473f8e8304de652c17f86cd31f2057c36496d722325dcc8d9415fa1de420409c83571cfe3a0c88983690ba213f40638f3b047e0bf400497c103ea028c2d387f906d63d740af816123c245821b4d8f92f824fe478c98e72fb61e0c54a999e85ff5d3c0bc426f87a208149898139031239fc74182ff0d921b0c112905104de0f34c7c83670ba213f4395873d2542031c88b910d204e57d479d4367a7f20da20f5d05121024c4c0a08fef014a02a4a158f8321f6547c447889523ae21ac0f58f3b018e504406184fd1de2010c882844100e109be0a0924d2d121fdcb2393190b364d8413742ffa62604e40a083571cfe3a0c88982ff2eba0d9cc7c83698f0666da1b3d05107a242046b7826f05fa59f461542ff86d207d40fb92bf1f8a13f49fc93610bae639c3aa97db0a961e0cb21417ba6261c2c09c835704f609fc1d4836705fe444c3a2931b0dae4fe49b0861f02f50bfe243905105fe5ca479d43a984f64c4c09c836721de0ea488987450e5a1cfc98d86d7220a) (q (ReplayFast.packedGroup 6 0x68401686af2bce4f2c543888f112a16a4a6391d710d6246c64b88f31e761264366847f222e3e9c0839050800f022c00380472e3600dc8898e7f1d063fbc039818901e644340d381912192409c08694d700ae04542ef973281e717147f780f3220a062401b90a320a2083c30886951cfe434c87d8035092605dc21d846d081a239c4a097af0d7e445c27399c7171a04349c687c10f8a446494e91b282ef434c87d8493006e428c828869506d25a6c38587331e761afc71d911681e7062401b8e7f1d0609bc88681a703224324813810d29ae015c08a80892e66116405fc2f30ac101ce88980372146414410786110b8a0aec88280f3221a1c64039843b017e3e043a79611204e630479d913b026a5c8a05fc2bb220a00dc8519051041e10ec22890fb0d2a074c0de80bf010643248138931126618cc763889102f6296c4f68001062605da039d10d220a444c01b90a320a21a54c78836904f61d3cb4d961100e63cea079d0d321f6114421d80f2857700dc8519051041e184434a826f221a0aec21d845f21f61a2c0ae911708d3225c48b804a857709bc8868037214641442878739222e18bc0bd969b01123cec02b91fb204d05ee01b90a320a206f413d9027015e47ec0bd426f8e9663ba023c00701164204023826f1fba44340cb81ad204e432402b8f8a806710340198f8c851b0434044845908d2631a137d1132102171414691050e3a00dc63c905126fa1a54137843b057644343ac8605030a3e040db902685774414840911321a6074487d8f8109261d544aa8cae84df1714146910506d21d6413781d116190a3684080372226577c87d860f18f241449be82bb087611ac146910d1e761c6c52498c1114e409c49a865d0c5a459215dc03718f2414484091130a1e141c25684bd1e760aec524910d0ea2229c37b885b22ca1e4215dc70b03a258940a587310442015c88b985f0575011e84080071fde011c0cf81a30316432488690272c36177e1728f5c829700dc7224047a22642047f78215000e022c023843b0296441438e845121f6434c3ac8b2d22263fbc8408215008e10ec882845121f6434c3ac8f8100fa443422a84630e3a08bc2ef8f3b21b2115c81391790c8e061c353924f249a598a2efc15321020854882845121f6434c88684030e3a00dc73f8e831726272422b85ab09be177c88b859d2be65c8cac585610c8651ac92745df8c22051c349862f2bfe24c448a85e10dce1bac3b6879504824a02228c493150d052e21d82150c22136c22f846b21f644340ae93cb0e36225ca638917123a197433089270c6238fc15c9310808f444c8408fef042a011c88280f30eb20da2079c6110c9e434c87d815d0926225c54390a710c2138c2b685a92f5e2c341b48b8d222e19fc37c8b95214a2e5a023d11321023fbc10a80370b8a143c28384ad008e03cc79d814b28e24fa4828989b2cc208d487d8cdd19b2102c66d414b8b8a143c2839113006e42047f784ad008e1d4437984bf0dee03cc741822f2cc6052c87d8421277631fc1b592fa82973cec886911321023fbc10a815d111e3b1c8fb90272c2e070422840478e160854869873121f6445c0ae8693111e24545ba902700ae6092003c007007a011c113814b02d306248e2414b9de2444c833910d044e00f485180af20a2026434a8f3b029605a481382470d6e11864b090fa82d3089c01e80af002a06cc0b385e30305052e58081b300e75b748134047800e00f4778808b2102011c0c481af02d24432023c03d008e0814a38937c808f420477891130b8a011c886871b029644143ac807308e6511c2bd929108af27e45c9414ba226443430290810e36052c21d828d1e76228c828809b044246dc88b95ff08a7481c745428da226443430290810e3600f404c80af0442414434a8185204e524488b87512bfe18bc11b850b126212b4c5e4185846218cc32e89172e11052e8409113051a03ceac4850e808f420477891130c3a011c882871d00e603cc79d88a32db64142079c09922264204882871d007a1714057822120a203cc7c08b930d06073c5d890c9064e2fe2079d0810eaa1a04b87902704622c0a039d1dd05fa43ec2498b7e808f420401e8ef10b8a4d4487d802f008e10ec0398f3b192e21948eb8a49030901ce2e28ef1008e10ec9a890fb005e183c1fe803d013238dc057911704424144079823702961a4c38880491c0618d43f5889b113e2284763892f23ca21ac457879511be01cc138839315ed011e023828d9e7600f4287870b1146061663c9050808f143c2838e370e1612b488b8693008e03ce813864103723b32023ce032f922dd2003cef12226022c2e28fef005a18440239081034208542c6888f112a225c44888b710d6218448b88b101e610ec64b8f3b030a443438d95ff0cba198474f91170bbe57648138e5f28b252440f282c90eb20b941758bf9216643bc0388273071e001c1464185805a08540d0858d112a21ac21d8c971e76026447386110b8a3a0c0c291050e3a3a1c038807504ee43ec02480fb07a2100c01f861b08a6409c90191e902a247840a28131241a0bccca54185805a08540d0858d112a21ac21d8c971e7602642e284db26a243ec9e58565298e24744938e37222e193c01682150342163444a886b0876325c79d888f1d8e39fc7418e03204e190402e97f30186) (ReplayFast.packedGroup 6 0x1dbcb3240959fde00d48899081042a184473e8e810c9e0244813818b14b62a1c853888f112e159c76391d710c25eec88b81eb20a208bc1188b012c3220bc0ec8005012a43220f5c4db00ce39f4740809b27ea3cec11d804d1fb220bc0b88637089e23ac48582d905ae43bc8a890b28123015c0e2814a80e742040038ef100e602440f58205016e441424684a9206243ec0c4802f088209dc886871f0c123f247729027036a432407e8f8c84ef00bc0c4983f03724324813804900e221944338ec711c610342ec86132c0a446416482cd237642ca0f5c09100e607ac840422da2fa1c0a0f5cef1016e4414003848d095208b481890fb088207ac2398b2283d700bc0c481b9204e0124038886510ce3b1c4718e03081a445c2ec925302ea08c482840b7894e001a048d11300e64204048820526fa494c05b419f924657bca8940b7a22e258405b4177acba5a3205bd0fb0c1e3bc4003848d316a44340d78097acde455c834804a8123444c8408097220a1c740458b2d0eaa1d6403980912101025e88980731de24204003848d094a43ec307808b012e443438d81af2cde38cc8ab4097a102444c05b9117012347640dc902724a6024482840958c1e223c44a8ec723ae239c0b8961911be104416982d1012a025c2d887ed0a8502de25290fb0c1e1234bdd893b127e3b1c8eb91cb1c06455c813910d0c8206e48ec822120a229242e840739de2001c05b90811fde0684016848d094e12a488290fb0c2a1104543840d040a3ee4474886d192e01ca05bc007091a42048898fef0c220854778802d0342296c44b88612f76445c05b91050e3a1afc34a97eb20a102de003848d2102444c7f78611042a3bc401681a114b6225c43097bb222e223c8eb808b016e3cec524925320a102de7f79081042a4fb4a489051204e02461188b1a811702b4003404780ba32ea003c08b000e011c04880b70da63fba05bc0910456011c01b80af02ee443404c90a320a202dc0cf872d2add067e30591051e76445c38984af0d2e093c8af8949126a067c0c481a72fb2043c864419f8c5e14e432e9027087606f416041778e7e631205bc1eb0123011c0cf822d2c4a443481881b7204e18cc0c49081006e171463c80af20a2024404c98c504623cec38591f7009a227c450887511a205dc88280b7017212b426f942882ef589488686232bbe05dc87d91170c12457cc6081ef895a28220cfc04703de441401b819f28e202bc7dc8099013a63c459284df09da2c9c9ef8b2c833f011c0f791051fde420401b85c5040a08940529051033e443438f81a30c160aec34d845108760bf487d8403084e188423f902704ee1b3a23fc1a30462116a13bc20502a2015c32380272dfe47343b08f8d2d4e4ec4018814507a209da22dc60b0c663a7c49889331d8e22440ba800122850bf684082fd046a08cc79d90ef08b304c4b91445183461c7c1b498ad21f610fca8f93cb150e0bf444b84df0466245c5c086612646103e37c8b8a8577443430590810346441488b875706d210ecaff89311266475c4488fa70006450a0cfc22520a2081401b8e7f1d06434c87d82bb222e1c9c1b4845b08da11440c4819f248e43243e2840e88a30da421d90d321f62a1c7c084ed038a0bf41189026857700dc73f8e830e2e08dc15d845b08da0bf40c4819f03164324813979f081f04342b042fdaa3e0bce4489608857700dc13781890316022402b902684df547c4478ec723ae5c1c91e90271e760714b4d41ef9fde420401b85c503de51c482882bb222e1cac36a41ef8b8a09bc88681a309b61abc102822520a20aec88b872b2a8e143c79d843b08be08d404990fb2a3e4f2c543888f0b52531c8eb891b03de23cc34c8498857709bc886860b03460aec21d845f2bfe43ec49988912a3d0aee11b826f221a1c540d18507315a12b487d915f2ef2547a137c73d31dd011e023822b04de00f481890670c4606240d9910d319e445c15d91050e26445c813803d18f202bc828985f01321a5c79d84af0a710aee1158745318a02ba137cfef057644343058fdf04de4414778802d008e08ac73f8e8305e611cc01f862127f61a7436b42f3888e096c2e2836906ce5af439690fb222e18bc32e893311c6455c20785ab0aca2c2c13f810716722dbc828824d26950aeea4e804684df011c0f5c7452add05eead0958e808f547402341778e5650da079c02f0c12325caa495fe808f3bc48408fef034200b473f8e83008e4414079910d0e3e111c3058ee5204e05440bb8473080600fc213862114de10bc2168ef90c021b5c0529215239a1d7ca9f4177a21a420477891051fde00b438f81a10c16111c7729027161607940838b3920a235bc11982eb21dd03ce8408fef0c2e03cc0bb820510623ee20bbc1770c2e39fc7418efa82ef10ec0d0802d0e161c9c34091171602089482882372a0209cc002886881e742048828fef06d2632c17e872721f6445cb5186150342579c6e98b23111e001411291d71f4e4142023cef121023fbc2e28047221a03cc21d81772d4653320bbc60b034200b444a889710d6245c64b95ff1e761b3488b40f39fde182c7789081034200b4287872b222e0d9c87d966f2bfe24cc49b889110d6057464b82051f7201ce78a8f3a808f3fbc84086170e7a011c10281ea808f4d4487d86150b8a1cf4287843b09b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc0038097204e18ec3999113091a419c7f7817320a21a5410781710312063c778813b1e760134049893d114e035c0f890fa81af00d406b41eba67607aa09dc0370e6604ea0b8d0671fde05cc828820f0c2218ec39981711e7661ac447858d02ba3bc487d81d703e31194344417182e641448338fef0e6606fc86481711de2075c01b813b80a65c8c09d808482e3579c4478ec702e106fe0ea83f3050d05c6024807921de0914167817082e71a9c0a4409780e600cc3998007037e02b414140738066001c88b8073012e1b4c7788173221a07c4813819d0c5e3bc424684a70952441487d966f0e2618246f6915683e300cc0398097036640c20b9c03300e6645c04bc073222e001c7f78097221a05cc81384a7095205dc88290fb11ce1c4c21f89371d3d05de305848d094e12a488290fb006a13820b9d117012e44343178fef0c1601cc0198007091a09c482884a70952441487d8713006a10fc20688e111ce245449b8dcf0cba3cec0f88fde812f3fbc04b8073222e00cc003848d0e7e05cc813817730be129c254910521f609dc77882c183ae0a0a13bc615006a063c024844129d257e20b9c6170e7e445c2468e7f1d0648ec0df864126023cec21d817320a2093c04984a70952441487d84af006a185420688e110de09dc77898692c36535c076924284ef011405c41738e7e05ca138c10700e505de01980730e7e025c0b9c6a125bd035e8e5814707fa3a1442c80d71f19025e039822b006501ce019911300e6081404b817320a2083c7a5409780e6081488b91130066001c2468ef102ee121c828803d20ce4434302870d04e205a404b4271a0ce44348e184a50366441481381fb888e622a0bbcfef222601cc107905102e7081424340979de2025c87d4073a22e444c3498033000e1234039910d0c5e1c34706893b127e475c48a91cb02e605dc77881fb04e24144c2f923d0dd63cec256967284e364743138629223243ec8f98f8c83f700e40e48e7f1d06474c02b9051247a3cec766913b0112389c07685890c9105de0b99117000e1234706893f239624d449d8ec7006639fc741915721f607ec813819d2a26248cafd910530be094c79d849d043605dc87741fb806606cc11391c282e7445c003848d1c1a24fc449893b23ae3b1c0198fef299a3bc40b99051247a3cec0f8902703225c1a0f8c1bd00a65564279969a82e7001c2468e0d127e224c7f78173204e06440baca5b00623e320b9cfef299a3bc401981bd2496052610e94de80e701cc833803280e7444c88b8033000e01cc0a48ef0827704ec143414983ae3fbc3088693091a39fc741814920a205cc813863502ea3cec91e91fb115651f4430933b2f5e1afc882870b03d711ac0a59713011a1f14c2741758c22014cb4d814b0876119488290fb2f5e00d4472840c82e748ec0488f3b220a48f436c97ae829339fc741821d07a501ce7f78611222e00cc003807320a20524813985f0092063c31a877302e905260168611091a48ec0df8f3b247a229c4558893239621842c697af034a441486484a521f63a142068779087645a488c40738c2200cc73f8e83043a01cc813818f2bce2c0444781d51d8e4324afd92291e7643bca5a817680e7026c019821d000e06fc58081fb2c62069486482eb05ca38d2019c149220a07c488681eb02e600cc039800721021c7c24684a9206243ec0c481b70c1210fc813804f0c66414432e895504df24c44998ec711c605d4000840c83e30b040f5c0332d463fbc84081f1221a068c0a491050066001c24681ea83e33fbc019817303e208149bf41f1800e01cc019817304de414484081f1204e062c393863b091a39fc74184a9006e43ec0ae8a87111e10ecc35964b1e76471ca08858b246a5c8c3cf965484df041c01941f18c7635120b9c03300e605cc10297df2d4505ce0a491052102445c38b803300e6001c0b982c1221a07c48288697095240c487d8189036e10fc3048185204d07c60b980330dde01ca0b9c149220a00cc8408007091a3fbc0b9910d034607ae254959d21f505ce7f78149220a420488b871702e63cec0f58fd1204d05ce8409117006601cc003848d02e6409c0c584a9020e43ec8288a87087609ba0b9c08b00e5052605b803281170714bf940338292444c01982cd0eb24204886871b04ed00ce166808b00e6001c889910d091a12940198173040a494c9be41738c0a420438d848d0756409c0cb8633012a4144027c22124a500ce87d9113221a420473e8e81222e00cc813804f029308140f8404f847a065c0a4862f0d260ff4302871b197e3834221843d127624fc4308ec7122a178449a88b502e605d437487970fde196c1388399009e521c9f240338072444c02b81b7011210ecc5c86051c1a24fc8e58032859b022c160cfdd00e50aee0298088812b1a5411894fb2e11022e7f7808b012a1d648899081220a1c7410a82768117444c8408095220a1c740038fef042a184424681eb204e062c15d911705823cec04590510d2a08c435f893b127e475c44996190006296a045c08b27d90b0638e823b2bb609cc76f95d88577062c10a86112f5e08f449d893f1d8e224cafc800114b509de00380ad165907aec758072812b444c8408fef042a18440398007091a129487d8035012a443438d81a314b6429c44b851f10c2245caec865b0f5e) (q (ReplayFast.packedGroup 6 0x16bc56d4881979a3d0220fd285083e1d62197c32f00da15d444097b88b5f15d42d780dd08164af49ac4317864a0e7c18b49678f1e259a615c5b314910c1e3d180ed06820c1a610c39331c9307602c9198982f04e45774c13873e3132607cc0f15a530465e580771841303e1968b7a946f16c4c2d4303860628da404c5b310113036b7d816a9817615c5bd4bef95de2b6cb638ad297db145ccdc4beba51a28da5f4c96f071a5b225eed3e311ae62125eac793271d2f1ebdf92632ebd222e35a826d2f9e222c2c892ee977b099c2d9839b2bd616644454b759aee5fd2591d75b267e5e6a586d41715b52c2e1cf86ec95871acc66246ed8dda1644cc349ef8aee27ba55fc0e128492a2e2819007150f1ca47d54a6f9172097cb5d4a5d8b721e6ca05968e949b4a2456d4a498fce1e3cb59930c89d71e3c27593be946f16c4ada4a0996f604e40a08b7d15a627f63c78b3715de13acbfe49f9971201b457049eda68a2b1a0f9c04503e511a63058469299925de2238e152999258e2768b7092c316ac8a34955801e4062473c44111cd2506052956285e304cc0a240bf85e202fa22bc457175524f65c496ad172924ee253850e859f0b3c6bf492f9fd63c2c1278fb0859f0b3c27484df1ae9248e75c8ead055a3b72475c5490ab65722243c5c11052121a474cadb166a2ccc1638acc819f033c14a48e7a1fa3ba422290f091cb15f43bd87d891c31014203997e91bf130405148b781364c7a45ac67f0cfa0222454c4d1234a10cca5b42cf9af213746c44175a6320b3a088c11102ea40220f8ce1f1c4207c4972487580ba2a2a114c22920f241940d88ed282ef05dc7e08ed3035241e2436c1b908d600e4248486984863a9a418c20503fd0d8e3988362905f095434982d68fff3cd41058f168fdf16340248e1484eb08f413a8e028fd303f47c347db8b1a538ca8943638c760d8a3e2c02d2c42163202ac05523f11f0699d810d0c79113e22798de8f6300e49c947978f8a1f5c086938504ed04460ba81111f811e468e591f28ee714847c4476d802a4934383473f8c3a3bca388d03d2186083c7ea468b88ca48da020c629008247ac13d8cd68bbf177c34590c1031a3f9a379cfeb041e4132377c44531851b665f68acc8c870174aac4441888243cc2238ee6888310fc2208eea84a3190c883424584a23c441228f1684a3094412590028dab3ae4776820f1d950a8e3698fcb05463d42369c2a105723dca345c68b0bbd17462e890fe8d6f1adc7f38eb903623f5235bc6b7034a069c77546cd86562f6c1948c0e8d6f43040d48ee08d33410c7f0820f21d11a2e0cd81911fa9186e30d92388d1345d4c9d467ba9e20a74a29465b89b2141a324d4f130dd159e2b390228c873f9c10790488c37186c0c8819d1d7118de785820f1e2d18c630581a92c825332047c08f2ab1186e7f38eeb031e4082309c5172e5d183e16885c12cea20cc2a5970a8bc35a6c27d96728bbf40847d281a72029176673585a68ba3411c1078fe48acf3e9410790028a871a9ca18440d807a02b42068829101660fca98938a8a731a8ca8a4111831e3b4a084c11102121582270c77b24b512f63bc8ada893b17bc321987483eb2c540fa8b7889332b0c3ed4487acba3efa23fcb4b2a0e2b4a236d22725961d7c2d344658b866242230d3c102651176063940f2be511468e59212889f113c78b82311e21113e11a97e2888731fc3c1443d9e163c8c1568f04882366fc0f2440d807a02b4c7e43ab867e507217ec0391b990b6605691d885af18d43f442d3a7721524ad342d18aa2168c41642cf8c9a52da166d50715b5060ebf9963103060edc0318d3909b10b06a23845d27f10a363ed94530f3e1fcc55f4277811202342c5984e84e3065c762424782620512116ce791cd214846fa422ba3ae5c1a114c2291dd606ac8604229835e06b477041f19d8208dc11a8f3682f3015c01b828c82ef05dc75c81af1fcd05de0d181a11dd505d6c8281a103163b120b8c23d2bf1035e8e080d682d318bc31a902082bf12b4373413ba9c60572079c6112bc2163206bc6112f7502de22280f2812f10ec22098cb21e901ce0a98479040100ce2c68eaf1d15001e0198073012e001c114872d0c464812003c0730066025c39680071cfe3a0c7f780b70312671c06b8ef12c22409c0c8910d0c2e61a4904924708da1f142b080370219035e7f7869b0e5a019c0c78fdf02be409c31d923b045902de04b80730066001c05b8ef102764144b0890271fde08ac06b8f3b02d24434319817729b246d20b4c72d0581035e115872d02e25c8a05bcfef012e001c06b9027016e4414024802d091a12a487d8615088250d209dc107012d035e7f78073012e00cc0038647194e120405b95e5030606ec0bc40b7816e025e0398033000e444c04b910d01ae3fbc01e822702d2035c7f782270276567c778413b81ae3fbc113848d0276409c0ba81f1220905d60b99051091a129487d8d0d048e05d479d41f1aa2624cc471915708c105d639c932902e304dc142413b80ce191c0d981832386010c87d966f22ae00bcaeb40d782e6414434a848d041e035c7789611204e0644b0890270c6605cc828820f0d2a18148fd8f3b00a6556426391050e321afc49f889302e9035e302848d299a225444b88e710c2455c35f90fb0e321294882409780e6) (ReplayFast.packedGroup 6 0x301c6018d6b17751ef60c48dc4860704dc18183e907ee050c19d82db0f7a21fc19a8b4890ff0cd45b4887f16ce2bb4c098b6c90ff310c5b387e50ae2545c5768c250d6602b45b047bd868e0cec56783470676195caba92cd15a1195e5638ad10f7a2b8a19ac37f000d0c0e09b814306060e8c19b8b1706060e8c19c82db061a0cd45708b6b17620c341bf8bad15fa15c42d68d83193a2cfc4fc87690a562e5219acae115b603744818bf68607050c18183a30cae0b6c5e78af905b62f3c5d5877100ee038419b8b1317224f344af887f066a495c5c24bcf9ad654f4576465787460ce456e830d05b60e8c19c83372a7a15bc5e78c052a2e195c3b88dc086070b6c1d18339061a2ff4181834392062b6a181d53d0fda0ce4164830d0686309c617865706052ff65688c7718e62ff463a4c7796ce38c46cd4bf798ee35c21d1c3a317ee2d62679c37f335d2fde1d18afd05b60e8c9498b6a8747050c16d813f19e62fdc2bb830d0ee22d241bf8c9d07452fde5f8953d17ed33ce0a18e8905b630da65ed58f15e531de6038d9b18ed0c0e1bf8302874766bc1d18c65074e33ca1d1c3a31edd2f66add991e86872f6419b834317ed2f665ec8339197922f63cd88bc999b0dfc6b64c3796ce2be48aa8b5493eb10bc21985088ad315a44fa42db82860b6a608cc11186d06060c096312e16178c3d09742890745cc28186cb0905319e98c940c85b704dc16d4bd78cc62c324f9d27d1b750b6e1f482db15f227cc5eb96e306760b6c1868b41175e0ecc5d6857719c52f5e16d8c67162627cc1f983f705b62be407d8c6706a249e41868ccd06da488c144801702fe2f5a666c30d04423d741448bd7187f06040bf85ef24212f5e77a9269076636d467940859b3224b4666810d23f202124f9c2db118704fc56e457b93e630fa16dc1371af20b6c4618bd70af5371ea8b92671b7915ee19d8afd015a16b42b883b72f820c3457f8ae913162bcc3f3878f0ee2616cab6957f15b61b6c37284db09d2145c57a8af10b7e10b48bc946f083215ec04c98a123c25e02461cd7905b60cec19c8c67061a2f5c4618da99ad62c5a461c5ad2aaa24640648d8301c235ac5da89f9168a1f9c1d980cb2a6a30a4c0d8b9f11862ec26bcc2db06722b1c16d833b06720c345eb8ae315c236a45664bd7adc60b6e6e392791b9a0b6c633830d15d616b46c18b050ae2545c48c80c900da2ccc5ad8b4d076654d47c78c2930362d5c5a888c38db635e216dcdcd1b8e49e4633830d0ae20b6c5eb955116310b6e0b78aff11862ba20b7c5ad3026366caaa891911762d1c0b783ad05b60aa4cd74dcd9b8e0d1c5678dc7068e49e4633830d159236ce5718acd1b662b1a6e4cb3307662baa6e3cc671b8b04fc1a84dc1a4ce1eda6dec78f1e4936d607283b125f24bf2461d839075e230ca264db381ca463497e42e985d262826d4c56f27d5366671395ca98cf050c6334d9795d601dc5a74ca987723662633c13706860cdc1a28d971b5236cc6508c67179232a42b8992b18b136ce1a28bad06860cdc1a298189b530cdc1a18d97061a36a46da830d066e0d0c6cb8da90ade36ca6d4cd6b2a1601dc6d48adc90131acc4044db5978a328c88f8c649b671dc47449517224231a26d4c5771e4a255c9548da52a325ff46794da5815a36d26cccd292819365e1a289211a520fdcb7b4d958f265ed41d691fc8247166471698970245364e27694209b1366945e44c4599da3b223d6d1e10f5a667a346c2911ccd1a1e34686870bc631126c2d7c12805311634392451889360e2b880e1272e55526bdc107095535e605893489aeb47246b981168ae719542b9891c9ae7005cb0047218ed2200439087de9ad31e4cc884d5b89f6356a6b3c27d2d0d356e42294c90cfa529a6accb5729ba2eca5fecbbb2fa631da327c64f17f935466cc90c89a9f1da4a3381169a8b60245b74d418e1a4242699cd390b4d34b63d0939a9a53152c3d28caa9a4b1da492d4d238a2e4cda3b1d9850ec534462168d1127bd347e3e58f5c9a23161c9b14d0baa12488a684c6c92cc5250e71096310ea107c64a181f087430e84cd74d07a0e6095c78e432d865a4c720fdc71303f51b360c486cc82f307040bc445b8322116a682c03b315d12663368498921f0f444874cdd8aa2337266cc62f19b12f561908bd48da70acc369467b906e19ea05bc1af016d012e302804a85830b048ee4d018ff66352467c269119d23963ce88e485fb06dc17e44e18f3a13821b3c4a906cd33fe2df935291e303d447846658cca523a67ec5b32bd504061c2810099f71a9cb214b53a7c23f0a3f1cb530fc533d66bd84d499cb06747724cdd8a8a5d0a66dc5572f153366386955681e30eec0784cd38b866642668c5ab2885332e2aa90ba998b0674a944cc386ee4b1a65fc18f218932ee2d5934a98f70e7c63d4caf89d22dba594c39f16510ac616f82b12af90cd62bb83352e81329e28a8b9a990b1dbc5c14c818aca2b6a4b6c9651a5225b263ec25f20d531ee1f08b2991a62ca406492a90b22163cb334c7987ca5f0c56d4c6b86c214dc1528b8298bf0c64b814c4f87366562626c7691705312e2d6928e970716b45c14649906e568c3244b839706556a624c205328d254608e895100d131162bd9418986b4a4c6034c33a6b62cda618c1d30fc130b6a008ada8b5f))) (q (ReplayFast.packedGroup 6 0x198ca0b8adb0afa145c18082dd0d1a5e9c1948d8300ce596c2979645082e47bc05480a50f8e667c6e591e1117904662d69555123e253448c80c901c22ecc5a38b97059a13b43598122816716b4059813f2de102ce08183b7010a66ac16e813f15c62b7cacc83a3159901ae19c816f05ee2ed42d694ad16d60b745ca8103076e1f9caaa8c250d662ec413e8b450b5a55543f38c250d662ec435886b913a2273448e887d123203242b880e107664dbc9bd981b261630a45cf8119023602c405987990f2a1b6c1218d0712264d24951806b171105be0818085077605bc078c83b07f609e4078416f86720bdc2d69555123203240428103077605bc3d589d317620d4458b88a506262dac0348b44862702a418943518b5a555448d8663282e2b6c94688f301f60ca46c189f924ae49648e68b9508121da46c9433985ee04fc5704313877659dc3fb828f1b090bde09b82f7015a0b6a17bc56f2a2e24744938d6b05ee02b409b82db026e16b46b5856f2a2e246c9468313265e2bb2189c56f2a2e246c3318d6b020605bc2e080ad027e04dc1e887f7063e1b6c563831318fe11ec2b79517123e253448d88f30b5a1ebc19c8af309da1acc850849527a23f5a189caf313de2b6a17bc137066a36f457f416f810a359a081c143026e05bc0818b5482ff1de406e82f6820705bc081817f010a0c4c1a883af16ae09f442299ab079e15c41c585ad0b96246495487e7102a03245758b333036090c127908120e240d41b2829f20c50ebe2d685710b96246495487e715d64b0c59943a38fce4aac9614351827e2b3a189c16f02062d6a0b7c13702fe0e8c1a8816f02062ebc3f38085108a09f457c8b4106264bb4838823b05c10e8e0b780ad074605bc0818bae874b2b6c7898b6687472be45d5880917210d46461816f82de0d442b88137074255420b7c10302de04dc57f435182de0cd609f831d826e2b1a166c5ad2aaa2ecca8d8b9682df0b34081816f3026588c5b6416f85ba05bc1668571020605fc042831d04fa2114cd5838b2aa2276c4eb8b192a0e6534a4a867f09322b6c3bd857d2dfe1f8466d8750863b16b42b8811f30263564a8b8961172e1acc7168c2482df0b3418e810302dd0b3608f8103059a0cd416e85ad027e2b8c56a8ad70f361f9c1d8856d0ca225c2166c11f020605fc04282cd027e2b8c4c28981159a2b247c785ad0cae09e456c881305ba356cacc4335827e195a166c103023e04fc1888db2820705fc93c8137075e04fc042817f10761e7c93c82cd24b61da40818acf0ae232745a44103810a05fc41d82cd24f2138414b83350ae2021441d9517123a21f4071831321925bac08142cd827e05fc09b9279059a0d442b895171232246c0648663282e33c463180691a550d465fa8bf10aca59e2166c2cd066b04fc0bf813724f22b1c9498ad083ef2f0c7898bba82ff04dc1a88bad02fe04fc1a88ae1302e2bf20bfc351175a0d445ac813f06a20cd40bf81f7062627cccd78b6b2c465ad20fbcbfb186a2f220bfcae10ae2545c48e887d16b20ee41d296772dbe07dc3fb8fc5195202149ed806707f2088415b92250ec2387400b868702fe28e458b4351826e2ee45aa8bb906a22f145e78ca3074615dc1908ce2979f2f145dc835100ee15dca8c8da4978b230c5dcc56f06a23a245dc8d6b1b8e31a21a8cbc516aa2f1457c813f178a2f3c071857706420d4403b9677051202b46ca8d18979f02b46754bc59d1235ac5754bb9827e35ac5dc49f386fe2daa19ac13f015a04dc9ec8bc519d60cd407189f301c61dc43c98321249203746d64bc5826e0d1c2e5891b123a198c4938bc5161a2b825e2cd6b30a25bbc6c4941718c527ce18989f297271acc8c3958e967f1dc43bc8dba940319b450049cfb1261f824d1cea31d1a14846fe496780fa54e21d7cb5515f24a4c5b343a187422ba41d78dc892c32d6c57f83ad168d257e2028407001233b4b92493d9a3a5f9a47fc08529c922f62c38d2c90ff1e842c38df68f7b0c7c72f939e874b02147a243a387460ebc1d88c56874749a465143a1876237221a3c5a915b50ce65fc8b92866b23fc63242db98122be2042c137066a0d1419d808505b60c3419c8c3b187a30e41bf83a086732c1c1bf9293335e0e9c6564335810a0e8c19b82db028602b42bd8da9188254f461e43038bca05846844121908a0cd2042c3e906060484422834706760b6c0428aed158e2bac1bf828b21660e94aba8afe810b04840a1834706760c0c16d830d010a195ca9d8338810b0fa44228143068e0cec13e82db061a1e7c0568c430b4602144d18cf2810b02145b3433986722ebc5b388bd16a90ce6c3b83388caf195c567433995a22db4c838b48810b06245688b6116922584a838b5f15b619f42c38419321e0212090c1430672048405687bd15fa2eb42d694ad17691ef60a1813f061a21fca9e87bc90ff35ac5d7919115b9048619c887f15fa0c0c19c887f015a050c09f827d15c22e544e985b302422d1243fc0ad028621fca9e8af890ff35ac6044121939e2e545d68ebd127a137c0908b9e8f7b2f146488ca30aee16cc4b34351986e2eb219cc3030672050c16d8b6707ee062407d835105b61ef4bee86db0df202b45b585712a2e24744938d6b18de31c49758f248f7b15c4a8b891d124e2dac6de8b6c8673050c16d87bd0672) (q (ReplayFast.packedGroup 6 0x4c01085e92cc2061c0a08a172d123c642878a211fe61e1c1554187830e04d44af8c44830f14440c381351e3114462c584032a8659842f483490cfe273a0c3c0090b16100c0108013015e550ccb4814100d617c400d85bf2cb2061c0128ff3026a006c009808909b6002420384050042030c26c86db0e721cc44968a251452281c515952f144d129e25385d688f7355c6a9840b1aa9118e1cb8d4a876b0e3414583df11a6236c46292db08c6172a034c3250ae2545c49288dd07be2474493891b251a16b479287712d863a241da405188f6144456d8069026a16dc0288ae68b6f598428b85c10fee486a028c5b71642144456d80692d9e1da4028853b163d16de09f806980d22b2a29dc5ad30f114460348acb08f604d409f8ae7164201446b58b2f229a246c94685650ef232741c28b1f1bfe0b7458e8b25308245b459644e18ade5e24bc8433b8832495ca13406980d2138407d833b00a21714288898f16622cbc8dc92790289144603484e1067601444c78b3123721442034c53b00d22c7a29dc53b19d22c82034c0510ae2545c48c80c900d22c6a29dcb1f0a7626fc028453fa562545a29dcb1f071e2c6a270c0510b8a138407d814509c22c7429d8b2100a2577458f453b963a11ec2e080510ae21fdcc3694b518fe53cc56d452981c65382270c4e119d22c740289623163d14466b58ae689c311ec1dc943e88f70cec59844798ed23222226c03d27de348499243bb96520e7c1ef433b88f62b9c0288d6b07762b6c19d852f0afa2cba19dc0510b5a52b458f80511ad61134590847905ba0cea23cc3bb15b6596c597433bacd259349f783bb15b614a4312803f2c8a51c4057801d09c21dec19d836d23260fa41f8887e86770eec56d851705320cec1db83710b3e11e445e887f0cd60bec1fc8e6089c332aca4087612325113602885ad08f60eec56d85c507a20e7c0a2896d089911ee23d8135159511ee09b8b2108f601442b885ad149111ee5978b2100a215c42d6951712364a3406d80510ae2545c49288dd07762b6c590880d0b8a11ec94d8b0106464d3458d447b80a215c4a8b891925525a3c58e444d81b65b3a1e7c0fd08990eee1dd8b21325e01421ddc51f07a256b2170c5650b522e4a08dc91d124e246c9468919255252ca028cb2b31ea0b845978b2b00a2050456540519656046c1dd8051165a0eec08d832509c105368be84f301621b6c704981a81f30e1486440518b060504421993f26260144c7b808d159653d407c405195962c7407087e70b720c649538db50a764c543cd937712f605342c988792eba2b6c2b5810510be4dc41ff805087771444595411b82362cc2170c3cf1655046e59583cf1656046c41c8b2e82372cac0a08acb02362c84595813907762b6c23d8a8f05c111ee19296c71206311a1ddcb2b023604e4590851705c20c94573811b1642593c58f42e196560b849b084db0f3e16f43fb8d370b4e11ec1dd851182722b9a1ddc0e12766502459342e1965604e41dd8b2e8237050c59540db8ed24aba06ad1d10a5d01463f3856b0a220c641708a5d25b24b3c97680510c72035406d811b10ba3f62271c37b157d1386acd8b1a8933139cc8683e4892b16b41bd888288c716442c7836088635fec426442b8e463cea20bd82322ce14fa1e7c13907750f1eb8a87692ee50eee57398f52e1a2c6a1d7c42b09c615b407085b72b890c4e12d831306510e969be8209042e41721d1c45508c615821d0d82907423ffc1088fbc8743083410c905c86a3054ca814339812621da19ac335211a424c3879094866b0cd438c8713212d0cd66a0908e86533b5c38b871d22710c4e38a871f22610b3e6a282ce85ef084478342cd8afe10c214fd63506b909f62d687e712da200a0fbc369170a0f1c5d541839ee21b4c15a829f1e9905be3d09684824333b4aa7410387422582059c57f23de56149c998ba810b361c676990a80d7050c0b78103026e01ac059808505ee3284cd583b7024231d20b7c085020602cc13e806b026e05bccd5838b076e04fc42294f90f465a1c0c185ad0ae2172c48d866315da505c64e8d2515b5060e5e58bbf177625b42b68c9d1a4a07da059c06b026e2be4059818302de01ac05685710b5a040c3d18137010a2bec5748af315fe32f427686b30fce1b7c48d891f0cc64a344a68ac310061c8413cc57d1619060e0358334816702cc0b7c06b05ee04dc57e412381525aa208cc0a92d8903c620c8d4c80d701ac0788b6702322ebc08182f7175a1e8c0428b41015a2e442d98123108a2e844b28b67074a349495d412397222eac86694b881e301ac078811902060bdc5d68085076e66ac5d58baf0fce2d0494383b312ea198c946941715b615f40568b910b661acc6e18e5b3306433a08cc06b05ee02cc5d640f180d6230a059c103010a0eec078406b80d605bc08c85ad0166555448d866312324aa406481030f460214b7c87e7295a2cd4a0b92c31f1e0ecc56d8b6916c6606c40a857d04fa2114cd5824f04aa1b6c12199ad31d21f8481a8183201d046608183b7010a66ac16e85ad0166555448d86630f4604dc622941715b604643f38c25024609e41fc97a724b60ca49ce96e71b35048e08185ad2aaa246c331941715b602141db99ab05ba23fc091857d0602596c2979645082e02a4052877b0f59048e2d695551236) (ReplayFast.packedGroup 6 0x13f47d5872f050a17a401290070012534c2fd81670efe100c881910b21f210fc5498493222100860098021015e00942fb85e9200e09e43684085810a1364141802500d617dc2f486d1200e04840b389d3004a17143b780770272284a26cc08502ce46245464283804a002427e956484f30024ba781390b71021601285fb02ce17a43bf80090806101c13c808509fa3eac1418a8b200e35ec88c905f0d961cb4028820921390a0e01285fb02ce17a43bf85f700422a040358051108e07fc36b911920be084489f408584f2021414184d915010a0e01280090bee10142f88701277102160428279004a17ec0b385e90efe17dc54086cf00d62104516913e810b009409c808484f317a424685f704f21b3c01285fb02ce1dfc004840309b22a2414186b32eca534ca61973103ae4262141c167151a2a1453f844b151109e6012816700125d3c27e8fab0db609e41418847151a2a145488a7f27e62404842428384f2002401284fd091a17ec0b385e90efe100c2fb912b226e124c89f86d700d6594a13ccf4f004b059c004840704f2271c27b8025151a2a14540876f13be29fc27d895b31b2266442686db050513ee13c802502ce2a34542876f09ee2a042fd85e90efe17dc367885325ea2a22012c025133104860b3984315510096288812109ee271c0128adb0ede15bc004951709c2246448d8a5525524a3428c97a11556511453240258a22271c090856f0b5a059c004840709f63eacc6c84db0b9224649548519004a33dc4e385ad0ade3eac26d85c9123a249c48d928d29b65a442ff89df14d60c7c52b45ff94c20c7c5294025938e004c012802100362adca3689df154114661ce93be89f71444090827902ce002436d84310df2610c141c4f7138e059c2fd85e90efe0024201912b050644dca9584fb2ca10a0e20181670bf617a43bf912b138e16b4249913f020e0a0c82f82331f36276a288c5f70be2144438086db02ce09e442985e909ee1b3c4e381210ade16b42fd877f0012100c6b58519156219445518a1b225644fc24985c9226e246c263928d325a5e84539417b82f663b228cc2670ade545c492891f11ba2534a17859731da29949268a548a23059c13c89c70b5a048442985e909ee17dc36785fb0efe2b6caa78ced0ade3eac26d85c912364a3448c92a90ede5e8489f85111546299427f99331555144635989ca824313dc4e3816704f22ad455485650a22214c560958f04ce246448d891f25524a344a684ff19ce63b45628a7b0db664cc0904511938e059c55a856509ee2aa400484072a2e2464954851131b22a7c67b89de8a23059c00486db0df22b143f3839d102913de4cc8279015a014427b825f135913de004851109ee28fc0b38cf7050514460b38cf702ce09e442985fb0bd21dfc05680510a225692141c16704f217ec2f4877f0a320a0c84e451982ce21343a0900c84f309e44e3428582ce33da13cc06b04f201440b38519109217dc2f486d10bf6059c3bf85ff050919460b38a97158117fe35a89ca8a3301ac2fb85e904f21b44028816709b228fcc9884db0a321ad45608ab114e6531c3f6838117d6246a28cc5ad02ce14645608ab114e62a5ca6387ed230d14660b389d30b5a15bc2e4891b251a35f44d344d980d659a2142ccf7227d09e60358013004202bc00484f729d5061e1d083f906b9021600485fb080a17a49dc80852331059e0b3828500124e0c4e3416789b2059c2b88187135a1464a8b898b1232246c95486632d1e268413c9928830f276c2e28187050a059c2fd85ff0bd220dccad954f048e5fda28cc571073e60cc716897b102a1b6c7d5954f09b602c469785ce850b0a1426cc18713090a1614284d90272002441c879f26c2146469b85832b4e272c0b389ad131626dc64f89a689b3549414244a3924a0c941c2894e850b128c14289cb138e15c405689b70ca2563c56d891b251a1acc26c46518ae2059c4d6914d123a21f44638529131664a44d044d982ce26b42018a2f0ed25c72251c5871366272c4e38efd1236198c13c42858bee17a436896690012401c2df84070bee146401085a703fe061c0b38145327201442888403080e146420284a330da0a141d2881d2a9e04b440d87c915b626b4bd2969e894701440b3884f050a0e92141c7450e5a3eaa0b3c06b00a2004c2fb8025004217a400d8167050658f409b83f909465a243688cd70741128e00485bf0f110a0e0b3927909b2059c035966905060024201840522e21cb425144d9826e19420b3c06b0026008405781671076195a0b3c16724f2195a0b3c0090b7e1e2420381370036008400485bf0a321014061816728d2169a0b3c01b08061364010802500d6004cb1e80510bd2596c1ae83fb1242059a26cc06b001217dc20280210bd2006c36b86d1298a544426c4657826e16e2328c27f188918e6143907a8a23272c13689ac874b0e949be90350422426a1a3c3470b9913660048ec909ee23820c3c01b001216fc2038519080a00842888187142e030c26c881d0b4d061e31c81868a23061c2888639826a16e60048c4509ee3c62288c511030e002420294c5080617ec2f49661015a44b41424511830e285c78c800900360084061917d080a53142c595a7127600242df80130a3200842f480ad22c6014466b835c830f17ec00485bf2cb2009414c801b0806)))) (q (q (ReplayFast.packedGroup 6 0x2497945fb8012336a2fcc00919f517de00492c48be30024b7f45eb8012405a2f4c009298116e600496708ac700249e0451980126222288c00926ad13ee00494788103002404044f780124bfa26cc00917511266004943a88b3002433344578012363222ac0092605112e00497e488830024786441b8012539a203c00928951016004880a8807002433743f58012524a1f7c00923a10fae004897287ab002498c43c980124ba21c6c00923250dd60048600804f0024013432b88823ba2185c783056d0c061808ff9041a415a180c21904223eda165d15d273e4892157c32b17b6331a141d80516ed08be8ba879f10a5060e2c587de82cf390c8fa8dee824300b40c787ee81d317d4adb965b0f0d02162be965b2d521154309402388ae5a6401184e71721008eb4c8b8c80330024c3f8011810a00444d440138b5a15bc5244011802204842e280850bfa053c2f5815503060aac7ae8279106e1e02008c12100220e140118a71059628d400c826714fa004c5078167072a16b41c282cb07ba236c96d85c714be4adc744934b1b1629a453b85630ae2139c28b879f13ca03a4533401384ce16b424c97bf07365e146278a67002616642b680b119fa297c8be8a628047021409085c506be213c1c28006803f16b4445826d0a6e4d2a00cc267073a4dd427f4011855e0484117801106fa006409a89e2803316b41bd82830fda0c3c4ca813513f6099c1ee88d511b64a3496d8f13100e339c2e389f10ed227ac29589e68023021409085c502aa213c96682af024208bc4c082af010a04842e2884f045e0a0c2fc85f3133a36dcba387012d9e004400c87710ef22aca00cc15302a2417c815824922810046008893d1b6e2912008c0230022007c00c8a4685070e341c7839305060df4519422f86f616b42b883251ea614fc4eb837d045d0abe090814f02aa0abc24a830d06f6519429d42af82420e1450c82af13ba0c942b895dd2a2e54f429f8a0b124a28741c5830111ba0cfc4e08a04855f0dd40a88155055e0e2c1c68a0b0f5603b418542af824228641ab83850b8a02140118011003e055400c82af10a636dc50683c9078a33ba1e4c019003e008c0088db7141a1f2c1a496cf140a28444f4933f1e250abe1c28121010a053c0aa83c92e8e287415783150ee23e8c505833d14090f261ab80230022007c0aa80191b6e283414583c5216d0dd61ab81210b8a02140118011003e055400c884f06ea0f5450f893d143a61644ee8db7141a0f24bd443d58242275c08e8d3486eb0e441c98a1e85970c9c1928a7713ca36dc1878a4a850704d4501422f871a0e3c519416794fa0df45254121859605540a9822f05460f5450a837514da0df452c88c9157a0a2c0a8816705062aec41b903b0242404a0b3c2cb02aa054c11782a307aa28541ba8a6d06fa29644648abd071a1fb41c2816726420f742c888d5251a3c4c9648aad07cf1da4c1743d587aa0d7c53643d5872221ec55e8d7713ee4a4cb5f437d8f5605440aa83c301ea0c2a165c22f059620e4ba38fd286bf1fdcb2342cb829e05547ae42a3810a26a2117c0851352270c09c898713ae08bc12d814f0bd60554151835f2c8e0b2ca3b82aa86bf138c85a8a7705970c940a781550556347c7b842a3938605044c042a186ee4dca0b3c30f02ce2962142c38507bd0a0e1338a40845f08bc0428183029e055413ccf5d05561f2c426422f8306054c0a780af1fa617f42fc85eb2e8e1e1c96587cb09520d9c9fc85050d9d060e0c1814f02aa3dc20c1c14f02aa05f60c182a282cf0c9c1928abd1b6e27da090c231148102be117835d00a10216035805102a605540b383890bf2053c2f5827902420214057955d1f96083c8ef8358824300240a9815506da17f42fc814f0046004400f81510bd6048451a828307ea32e40be8a4b05966402141c15302a25b3213cc06b00a2054c0a78fb902a6053c035805106ba17ac2fc86d10bfa2114abb8fd282cf01ac02885fd0bf2054c0a785eb02aa09e41ae86d102ce21141f5957713c1059e035816700a109e6035805107de059e1c4806b00a2054c0a781551fde42cc8288fb90542081c1f38d508243054c0aa836d02a242a481b8ec3202102be042806b00a20df40a7835f19720fd4877408580d601441be8153029e055481b8fb1054240f41fa955c804b235c43e88d3255203249bd93fd26b900862b892d12a0a4dda00dc5e32b05004e46988db01924b6c9c381288013002420181672e6e14c2004c2850012009401081410026006c48280870bd217c414181670d0a02142fd877f080644f4781912b223211141bd8a61326e5492010c025001202bc01084fd150d008605780210bd217dc05686ce815f00940b38009015e0484b9684f92ac9048604283d102ce02bc4258025200e17ec2f4877f0012534c090827915322a7c359841b326e44441bd8a6084f3009480380af010a0f440b3884b024264dc0428167080609e41bd83d50d664c2487a840b15690f562fd81670bd21dfc2018ab10ca25cfa13cc16714e629ec2258a6a824317a4012800929a602142fd81670efe04845548aa315261954885837b326e2992057c025200e02142fd81670bd21dfc0048403080e101427e97251f561cdc39794d3015e0a1456d89b3136e102c8449123224e0f54223911b08b23bda057c009004a) (q (ReplayFast.packedGroup 6 0x10cc2a7855d07a216f451a8a5508370d5415b441189fa10d42a7855d0ea613242de85a70822026c383441182a60c5e054836b0d61034e27e919909a6135c36d86f7083e175c39b872f01a65d3c27e93c9172e05042e2813918222bfc177c3d114ad034e27e81412e9e04e49e4831707a20e7406982af14c1034e27e8141279234e424493f707a2054c17482ef01a6601c2088cab226a1d7407840d38152034a177c0a909fa4f243c184fd02824f2469c848927ee0f440a982e901a7054cc03913501a63cf408c8a9508360a3c35842e98b4216f41a781190ac20bbc1744a6194c2234c95487e7102929861e8934d14a50c5e2e281410ad20c5c52f8c5b00ee2e5a52fc577216a30ac629431798b2349c1c28316883f174c20f4a5995fe295e6c88bb48ad32f9c5db441f89fa04e48cc93c90b0a17144f6974f09fa04e48cc84d727921b6c10e85790b02107c52b8a5915fa2b6c2b48afe94b35b1c56d4a57866629641ec8a5721f529668458a579b622b6a52ac9f904466652525ca5514ae292c75a4a57842a085c75c4a559db23afc1098eec94a72c241e3cac915ca2c5c58c83c72ec25c52525c2191da5291e2f883750cea1d4a4fcc62313f113be3d684ef13f1291634b80932f45290604c805d004d27de01789f692df01249288e0292d73a4c74885a681ab18ec06a43b586ee0ed238ec96b100a1c6438e977692d725ac4b7892711ba1edc38f83e48d9b1e8c0c1448b897e122a157c6cd055d28fe607832715c128e64498a5a946b1864be54889911223e601b80869113014c60e45338192246444488f92a4e14cc9db47b18f62045a519c349030528be0358144945b2b6c5b7840b16e128ae39494151099018e031956a945320dc2fb4a27a8d2141a328c2e5187d0bb62e082e305da4b9c93b8650944b16fcbba4a218ec24b2a50fc10f02890a3600883d5105a0a34a3b4a1d995e2dda50dc4ed14360a0a276cb7709da2de250dca1b143a13cc4b18d80943b285c5bc4a1b975635fc2798a1694332e8c0a2490392062d9a50bcb7709ce2dca50ac2e30a21284eb868b40942300e449e4a0f91a6235406492a9251a4a7c91846219df2188436b4a0d8afa0022117c22f28e5282e41b8c42940f0e4493d4a05906e1be4c794a038b6249723c4d49711b511962be852f0efa1e7c28b8465085a10cc3c496a88b731eac2e080ed0022435c2c583410b7220dca2a86f1157249fc8c58d7532c527ee1e0881f1a651b4e3028633033a1972368c6230da10cd619a86d32106082482946d3842e1b4a19ad0e92086082c839432992be61b2189c33506261c6c19445fd8bfa184a4fcc61d0ea527de304843f0c5e41ba4f9c609088a33924f8d7b70dad27be15c8f8693d745343bc9762898b23746f242058a3a582c262846483fb08140fe43d3840a0f4a367c2050d9d27a610298a28677081419d444d840a11322dbc2050b6d1c961028724853f081414f405197b201424f3c205301d0d461a8805082330464028412382460142181c30300a12796ca680508907120c02846b98d720142035c06b00a1278e10294268c93081432449dd840a342a4edc2051819275e1028bec8d631ac402849d3840a392245bc205116d272e102923e80e7081403949c79a0201424e1c205332519be33780508ca3194402849c1840a65f24dfd92100a126dec8f80509367639c02849ad840a60fa4d3c20530192686102983c933b08149f74999840a5f324c7c2052c6909ae102826a8be317c4028498b840a5c9a4c3c20531f92616102921a90af081442b416b840a05aa040c08100a125ce1028eba92e30814b6a4961840a50ca4afc205223908061028200929f0814956494b840a52d24a2c2052c9925061028d20927b0814a98493b840a50fa49cd73d00a123be4778050922708148d44901840a251247fc20528e123861029624918708148ec48a9840a4fb2441c205236d21fe102956090ef0814b46485f840a535242ec205274920ee10291b8903708144a5480b840a494a404c2052385201e10291be8fdf08148dd47c9840a46523d6c20519ad08861108050844f089c0284225844a0142056c0ad00a102a605480508447088c028421b8436014210ec21d00a107e60fc8050814b02940284165840a0592140c20505011b0e361805084f709ec02846cb8d96014236bc2050dad05860b080508d931b2402846d1840a1b42092c20522c500963cc8bab004a1eb206dc38714dd00960a08bb316f22b7c192858302722bec1cf80e10f92234c46a802501924a3406e812515b6164406d852e8f932de409c8f9115f51eb63cc8bab16f22ecc5d8814115be04e457d87a1a7860f1c56d479982862eaa3cacf3b104a3cb23c4c3c91a451d061bc9372840f0a6c3a08209040e383a3a0ce3d041a381a391c4730a02214a390c389000d190632097c48e1f430c3d991068da70844817422b9d8e08aa0ffc83f00d6036437881fe8d9f24e40e1875081ab1a9c1ba400980120352078c00901e10d4600483508233002408c46c580125632360c00918cd1ae60048d848d6300244a04175801205d2346c00911511a2e004868a881b0024206468780125652039c00900e51196004846488c30024230468580126452337c009333d199e00493ce8caf0024360465180121b12300c00919fd17fe00497f88bfb) (ReplayFast.packedGroup 6 0x210c09c80d10b8a076c9f2897d11ba0f8c19989ec83b71d343f281410e6e210c09c80d10b8a034c2d2931701321352069c9ed173e2bf41858b44819704e40a0805b1086304cb4b80cb01a6301c53a8a7903b5034e065805b06ee232c5038ba112ca0a94a6d40cb9086016c609969715f9016e42180d108b205042448c1f0272324c07087e701a6016c0658daa891304e4068890715e5116642180d102720504069839d05f211642758bc088b30be419385c5073e42d4bc7895285f32a9c5528c1f19260bbe1c28b0a81a717142b48d1b0f42314a02dc14127065d3c08f80d10b8a016c5cb82ef1821016e08f809f01a64c4c17c85a1085a456c06887490e761cbc05793492e225c8c0a7803d00b61162069c14101a217149c1811f262627b4070809f05f212242c0974f24e25adc033971926921b6c39b8729313a02bc43c8965288e4954bb98b950ed216cc06942f9885a13f426984d10e5e0be2241c35d0a0a4f2420fc13915f90d7609c80d102820d749c18af10fce2b545c080e101962ce21aec5c5191a2a6c54e8d9f12a60e7c0ed40d3a55e2ed2068c13901a2050c20f8b7d0fce0d7407d850315de03842418adb27f2034c5b980cb166d120e0a1841f01a22df4c9f8b7b0f1e28dc1ae441f8272107cc9f8483015a0e1c4e889cd06ba2c2c57e4483883e0d7405683330f1e04e41c396b13331107e09c80ad01a20d74c9f850315fe0384a00841f15b50d760a0814306ba0344c9f8ae315c204e44838ac686bb050456942d985360b6410482111c8d0b6671e820b1ce1034e281848101a6135439b872922e202b440598b706b9034e04c850301a6222424098cd2d72361c7ad87370e521cbc520917105b202b4c5b81de81a7140c2c0917d085a034cb918476883f16f428b85790a5a5dccbbd8984841f1c2c78b8f331e3a1cdc3a18f371e6a1aec1078f0b039206cc20f988b1e21107e75382111d490f6e28185d70b0a4fe4068848304f60b62185c0e10195034609c830b01a220f4ba7993f015a107c12d83db168a2e7c57e8951070e2dac9268c5f16b10f6e20f8503107a654c2a580d127f202b456d830b0a8a16f42e983db105a1cb432bc91307410f6e12d83d10fca1fdc4a7875d07b60e2c419872d07410f6e19983db17d623522e9c41f32a6161416c854b0a92140c41e93f92e72053c8ed81b30396174c2d287f31a92195c396864c8ba720f4ca9858501a20b6405685bd0a9615140538125083e071c1858333105a1cb4787441f8a0620f4ca9858505b25ce49fc80ad0a8a16f420f89130ba61b1c31191f08d8f20f4ca9850327f2161416c9739015a107c2a285bd122605ac2e9c503107a0044ca9858505b215142de85d3015d107e2d28da70d8e004420f430b81a2654c2c2883d2e9e04e4056813d958e031c86f83871e750346ca98585327e034457080d132a6152cc9f8b7b00d6554c09e8b6b15fa25445a240d181a2654c2c2814315a503460688143182d03460a199532e9e0c2c5a5854d0a92029c05580110f260c84070811f018e123c59b83ad3036221c43e88bf0eb60b7c5ea8067051205b4068806580ca009a2e9c6c7243a107e2fb844110521d5a185c0ad023e5d3c41e89732eae031c247875d1e2e2cdc0f48b5c85b302b40a182810616174c281841f20620b643ac441f82860c2c2e98281083e3ee2255d60b14810c2e0568163095602b40539953028616f418585172d165dcc4c283670ffa1fec3aa47fd8ebe1ff441547118e2224147d78219207d241610682111fb5220e1b587fc90570a04057430b828664fc1aa830a8eab0a043aa48098fce283a3aec38707022d723aac831015d12ae05692f10a06050c2de92570eba12ac44182810b7a140c3aa88091055220e2de850325e2495c3ae80ad0e920b64415c41f015d1d9e1098e07042b385c10b8e0e8427085410982191c8d085673882151c7912ae05685bd0a064bc492b875d0b4212ac4048767100f20ac14d8e71041e383a3b3c0ad02860a0420f475d884e1cec237854f0eab11cc23793910ab6015237bc8070b4d132e7148e2b1002388a264c5a30b4225ac74a8e6e883f16f404d8125106217d42f2993f0a2e1dfc08391b31c95106e7788f0310023c021e3c94b11064c5a1a8cb7d15de36d45a542e9a2f235ccab341db8b661042069c4f30e5e45ca04fc0d3013e13f42de841f015a0f1c2ce84c9020e1d542e984fd0b7a034c04f841f015a054c1e385a10d56132c09c8d392e325ae4061805b0b3a1324083875308b2601c20e938302820f4431e81db06a2291c30c81410835076e62e82e903b5116627e85812d3a4e3422c875d2ee5132606985bd09fa027c20f821c878f16f427e80d3013e107c10e84c90b7a13f4069809f083e02b49c1813902a6041cb919807083a4c5c35395f30896169c1b583c727f224144d9958731ae0aaa1e3d3832e9e1cbc0ef892d02820f1a264c4fd0b7a034c04f841f015a4e0c0a0813907a25d3c2a2854f0bae1344b8c841d0e6e1cbcc0381df125a294a20fc94b024a153c4d040d389fa034c4a5880b09a910463f38101870a04045078f9085270c9c1c2959281a7087408380d30a9213f42eb80ad270610cc216855b02a6104439784d50b4a1aac69c841f0152291cab390dd05261e0c3b3441f81a6104421684fd0a92175c39781412706))) (q (ReplayFast.packedGroup 6 0x1326197867f067e11e43ef4475865e16b423a89a506f604d44608982898f5b3c25e4475865e0ef44cf879b15ee0bfa197c9c5099211d44d584c713b20e7c19789c9138a05044c180e1082e02b44da85b30d66100c19294b0898f0cbc4e484c713a227140a0883913064d8407084db099613d48b989bb136213944d2812b132d13963cf84010fee502405ac0b5132d132e4e28475135605044c184c713a220e49b0879f065e27242c185bd136a62ac64f86b31d3626943fb91af1a6e14e2197c4c713a2271423a89ab12fe0ff4068805b108605049c19313027226d44ec8983137626c44c4868701c20cbc4c6833f08e2267a263c9c5098e27240688139136a01dc4c444c7898e260c2bb8475135627141fe84cb15b616c43b785231212218c09c88c71311132e2dd8793133e132c4ec84c7130611d44d589c507fa0ffc200851702722624b9d8077134a26d43fb831f266e495c36d89bb13621dc427284b32b8223da2ddc9c5099211d44d584c713060ccc1fe8f2915b615dc28983ff0b76038403b948b136a195492b89b0899711d44d584c7130627143d084c982722622263c141138911d60a189c488e30394201830f308e274423889c50282260ca83865315b6276423a9293134911d641c936109b61e7c2de84010fee31fc3328997097e53dc4dd4471872e03942d692b708c611be1f38ada88070e241c2806b13550bfe09a898285b30fcc140407b80f60abe28b9447316e02b214dc967004d08b64418e9a82cf06e4461407b8a9e151403d9067044e62c423a407b910e01ec16c806a80f7547401e8887029e168c2d0851b0a9e151403d847508e256f4340861d080606e40b582210d5a059caa384c705fd059e052806480f7221c2a785451fba11bc16c98070536053c4ae951d007a10ec28e8551014a009c03d96d900ae47548f5860302ce1754c878355055e398a0b3c553028a04cc2658dfb045a059c4448df91baa1c6c2644889856a0b0c1548e5d1caa0b8c1a544cb8a2e2b6a264c4cb0992065cc6042d9b00e0b62443c14f0a3a1514056803d02c605ac30e96d91055220e10b8e4e8faf072c3f0469d87f2001a30fc95f12010b9e17383f3020e547403582e707ee3ee2173d51d056e187c03586d70d3a0ea44f495770f0e489c074857d2abe50aca64855713a9033e3eb856105ce033a3d6c03d1ba21eb241dc25f04c22de2103c3f900d620ec44388451106081c702861f2aee51dc90e89e8910f20ec441806b075212a44e5861f2595220e1fb82b690770fe4057482b814e009a3fcc50b0ff11ff6081835a8e271c4c4fb47998bca05aa3aacf8116251a662e287988c6f08042d340658aa6153c28e806486b71d5434c42f786b618dc10c82f68ff3008c2e8c5d10ff2084410c8fb48ff341541068ff48f833acc1088ebe85ef0bdc1ad41b1a20e3bb40d890c28f2f4164887820d1ff50c064a5965d0ee9094618082508f1f1af45bf47759296253c2d3475d803a003c10f4165b1720594007921e8eb766ec83946c38d863ee23aac755042208347f847559f660864829473b8c3e12a451046c78afa27c2233c46710651b0ea8e83a48563038c1f1926111a6235c45d887d05610e661cc83e311a6236c95492db2a5a4a9a35dc09b10611ac63be96ce8d1b014c47c4687906e1e7c2c193c909b21f82337c8370f3e28a4bfb85e52b92189c39c852885b3081ca8e82d889a325b4acb430baa8a169441b86f930c21344475830a8ccb20e4a2945ff8b562c422e9c139191912ae0a884aa824702b409145b9b08216e2074c5e501d116161b589e6860709ec181458184f627922b5c79f1a5115a62df8d108a8300f44aa4529ab7602ba281c02f13e513ae2b5852886fb0df42ff44d386fa20ea244c765110503560a980d489071b0c4e3415582aa1d841ba440d829e103222cd603275902561058094830b065c0c2444b8022199220bc3871115104605486b0881707643e0435d83b21e5a185c68d0d0d0be6be0866e852702d4372841681a72b6c56b840b15a9027e1c987f1064a03741bb854080b7027c9c187e702720504068805b16762bcc56b830b1719016e02d8139013e4e0c98987af06ba1f9c0a085b30196034c9208af515b226e44dd841081a7032c5668ae9132e264c20840cb873e663204fc139028203442e289ed0196027c57e40cb8f422ba4cce8af2813f0be42d9839f13a2273420889ec80b7034c04f8843019604e402d80d10b7a17141c28293073e01dc06381db1bba4afc796429380b616cc421813901a21714225843b0282120c52482930aee15a2225c05b01a6027c0688843019604e4bae83850b66028c40685bd30a21e0c73c92bf0b4e43b43fc8883073a601ca308fed21f242c464d877518a9034e421813901a62bf40698843027203442e2838513a22734585814113d9034e06580d306e20e2cb4b805a81a7034c421813901a211640a0844a88b3667402d444b8b8a297c2b440d38282034a0edcb9f15062bf2069c5d5108604e42e280d10fca034c42180cb02721714068805b08b2076c3fc87fb0b4a1f94ae684d309aa1b6c3948815015e25d40a7928d089622e424444d3ab9a361cb5c844b13c612261e885f1015e05844fc99490db60abc7b441db908604e402d80d10b8a05040ed8459873e0e742b48b8f18b1076e0a0825b0fca) (q (ReplayFast.packedGroup 6 0x1dc4c0140d38b5a007c5718137158e578c069817b027a037a0bdc0d3003e2b8c5668137158e0ecc035826104ba2b7c5648345292a0b743b48ad70d7a09f209ec0d3003e2b8c5668137158e0ecc03583ed05ba2b5c173878c81bf01ac1c4908081a7007c57187e7159a04dc563806b108a2b7c36f8261258625e44a6963b05ba566200fc0d30f3e007c06f8ad3027a61f451887f707824b8c56e8adf2f261b6c1458adb0aca05ecbf68ad68517034c00f813d30fa2b742d6879f25c61b6c06f8ad314625e4c56f87f70b822b344c085170afa31fc4788acf072a379446c88db129a4b6cc7685c715ae2b548de8459090a158c45e413d803e037c56980d30f3e17044c08ad10fda04f41e180f5027204cc56e8cc115b61f8c3098ccb22de00740078465330904f609e8ad1159e0a2c06f8ad3070a034c00f8381245a0d2c1d3883721650e9e06f8ad3245a0a2c3f68acd071e0e140698adf2f26379483090b311aa07544128839251a42ac8578add0e1a45621c0cad10fda55a409c982f075e2b7209ecacf159a037c5698ad1071e0e140698cc32ad243b4c1784bc81bf04dc00f40d3803e034c09b8ad281a72b8400f8acd01a60f041e88385147e037c567834f024f0e5485e40df95c21dc41c283d10272493418f939f15ba1b6c21880b10ade49d4bc88ad90b2a246448e88f5124e6132069cad1003e04e4a9e8adc803f2b34563801f00d62b4c069970d15c1034e00f806b15a604f45638acd1072034c1ed974f2e722b5c56c90df15aa4f5409388fb023a223456896fd2eae2b3a069c13d003e01ac569883926c2160c3cf8ac7159a0e6c56f979301a62b4408e87ed06f65094bcb908121de39fc67e80df15b201e456b8a25306d034e09e883926c21e7c1c08d370a2e034a1c0cac7027a20e49268acf01ca4d843cf91af26521fdc26d85c115b2437c6f3933081a704f441c93610f3e46bc994988322f613d469b946101a63a3209eca2f003f2b1c566801f04be09845698adf02862b745f0883f159a49e43248ad103d20e04828401f803e0e2409e869d15a504f61e8814507a2670441e974f0279007e56385c1159a007c56883a703d20e04839902d1c7a0c0200fcac7159a1fdc00f8ad324f22b841dc83ad159e3e541ff43b9a4f22b841dc908710820ffe6b58adc803f2b1c566839b070e41cc1df8acf01ca0ffc1c39081107220dc56e801f15bd0ffe1e88ac715c205146b5841713da034456f43fd80a6009a1e7c78319990cbe19783cf05fe032c64443cf8d1e0cbe19781350ca62b3a1d7ccc115b50cbe1d7813515c20cbc9eb43af8b5a0f442e2880d070a64bc0088adb075e04d456883931ea64a54191876925362b221d7c0f50f46170c309939f00be15f4beb80992abe009a197c39d15990bfe3b484c6816b02d41d789aa816b0bfc19783ff065e0f3c4ec82ff016a0ff42388adb0b52159420094dd133d11c617f83cf13b20e7c19780b5080711e4b6744018f460d04076858b229a246c3318d4f1a8d0f3e17f832f079e0ffe6b589d0879f0ebc4d5832f0b5a0f3c4d287f70f3e0bfc05a897f08e2100c4cf80ed06820efc18f98410f4e0c241b889c927420fd44cb86b11902313a1e7c2ff075e26ac1978513080204742da85ad291a1fb448c890d2a2e2214a5743af827e02d61d7899f016a276419782ff130615c42da851307fe545cb118919134a26f44e8927908e226aa1d7c2ff075e047cbf8832e875f02d44ec832f05fe260c2b88513080201ac2d695171232246ca46928d134a5c0493c89c913a21dc4bcd40b59306265c05a89bb05fe0cbc2b885b50a260ffc1d99835306638b44bd88150db60ebc1e789192a2d0ebe4e4832f07fa100405893490a2a26c44da84e90b565b2c48d88f3092d02d617f80b5065e0bfc2b885b50a260ffc20083af136211d447a83cf097511d619789192d96453427289b4879f0384064890b101e606a17fc32f0a260ffc4c483cf137611d44d582ff13b212d44d284b3130615c4c0a8a5d1232267c47a92a9273e02c440b8996896b12d42598982896b11d44d582ff13b20e4c3f3832f079e26ecc0a8919255257544cb44b3826a262217fc98905fe11d44d583cf1376262419783ff0802605448c88f50992272427384b3096a1b6c05899270995132619798151236198c48c88f5079e26ec1fe83ff0802132405893b72ba626d44d884d10ed2351c272d25715b5134619783fd272a14ac4e893c715b5132623a89ab065e605448c89890992132e4d295dd1486267a264c32f0b6a144c1ff8a31273e27444de899e88eb04dc4c443cf93120f3c4e884c913b211d417f832f132e15bc19984cb134a0e3c29f44cb865e16d41fe851307fe1fdcc0a93c712322b6c4de85171a46334c4cf42b1866615bc1ca82b089930f3c4e8832f131204dc00989aa879f26241e78475826e26aa1e7c989079e0cbc09a89830ae2265ca8b892511ba11d44cf8a051392099c20194ca88eb0cbc2b89517124a2374aee936b134a28c44e443cf93b226241e7839d132d0f3e19781351306605448c92a913b21f9c40a89970dbe27244ec832f079e02b41c38c7d132d0f3e19783fd07fe26d423a8135130615c4c0a8af709a2554448d891d124a1e2c4cf866311da23744cb9967131a0cfc13d84c90b0e15f44d88adb2e2e13a429283cf2195) (ReplayFast.packedGroup 6 0xce21a2c7af10a61dc45bc8b770b5a15bc08d83450b91046e48d891d0236198c4938b7d0a4649342048b4b0f26454c9b38d690f721ed40698b0916de0c34327434596f22ddc50b82831436258c8be80ad1152670482f909d0412446219cc77101a615dc5bc8b77239a14c418ec28316de10242b985ce857f1ebc5ae82bf027254f45bb42ed8fa61f54b49875285cf00e4cc042e3906e5fda036cbff00b601b45c542c19e6a124c79742bf95de61945bd42ad807a278a154c79702de084410c8fba854f05bc7d28fb106723fa214ac36d01d20dc2145cef9243a545213ec13901a2171413e420d8daa1f0410c820d1d9d01b658c806d01a509f60698c0b00b629645cb42619cfe386c10c8e9a84bb2e6c5cf8d6b15e90896282982c82eb3f943a68fee82df1bcc3cb40e98fee0dac42683a080cb182430386052251006e2f38caa8033050c0328019002220e42c185c126c2006cad380e927321014913807902ea12fc7b040e9803603a412e828a81d301940a080e902720c34143833f019e034c56d940117dd006e00c80e902de0894130822501d2006a130d8fb0f0d08960b78839027200643cf8833235e19943f987f50f0e178c13083c482df20e42c18065002203a43cf92dd02de1a14145827c82df20e43cf92dd0b06019400c801101d21704143822507de17b40b786450bfa4e8c7ae428b907203a40328287067e04e43cf846684fb2804143426180ca00440748839050e1c0c19f93990d09097600c801110721e7c96e877b07e905f60be8f70844b071c3eb417b82f608946f882bf1c15089615482a71bd1088e0eb8c3081ff3f7489787e080cb088c00c80111072160c2eb806501fe02bc04d822504ba1274130848b090e620c03d425d84ba02bc3cf85c125ba1dec1fa852931024afc24f965c84c3089411180ff015e20e42c180e92b4e465a112c22301fe02bc04d88390f3e46bc33287f5040505d633285a5002203a441c879f0b064e643f085eb0d0a18fc7bb40ff9072160c2eb8019002203a43cf862701fe1f8411286650d0a1fcc3fa87872846270c0da8175015a27d2112c0190b0620e431385d70b820894ad384f9097e477423642258032160c3cf883901fe1f8431380650bae088c0a1801101d217041308509300e26748ea8189067e06d4c7d8787011e09f409c853907de1fdc414862d2ad22f341458225070a330c2278b3485173c84817900b278a420a13ec5c10b061e7c03280e91072175c1308509011e160c3cf883901fe1f8400c826123aa0cfc03281431072170409c8539091e1fdc414888084c3019441c85830bae170420640ff8032189c03288390b06175c00880e90b8203fc33686830d0a4d44130840d0a11098625f846c81ff00643138839002217a43e685830bae088c074879f2846215c4df85ef0d0a482c2a1836322f5019600c80650c32489a032c019184620e42d18c4307160b4472088390b060b4411180af04ba026c101924d0f3e1f841868517028603a456d80651c420d2411280ff2a0e5e4a07fc143044620e42d18c4305a202bc12e809b04060f0428b8bee80cb20e42c185d705a2088c05785a31886097404d820307824ca4418879f0fc2004407f80a900c903fe28b814301d22b6c1868067021e03fcc71979281ff145c56d80ff15a508965ab98ff1695088e07488390b06129cc55413d870a0dfc6a940cf81a603840718aea80f709742944019a8f64e2c00880e910721e7c2c185c100f604f400c81cf0cda19e419f85e907921a1412e8407044a146c9738295019e005c00e84390bf2569c111425d8d4e1a6c0574225907200449c580190cda19e434285e928f6073c09e80e90b06101c38192e72b4e0d94111d8ab015d00660a0813d00f64e2c07488390f3e160c111866504c23bcc93c924d0bca179c00c4223827a01ec9c580e910721fdc3fa82231072160c2eb87f50fee168c09e807b28f64e2c00880e90b8220a41f4827d044a097213ec3e90b8262ac30b89c11c260bb4a87863c84c303a43328ef324121cfc2f2852884bb14a41e2861d30f508962e0812f0a5218f430e868484475fdc904873f0a5104f6a3d938b01d206fa03dc83901d24e2c00884570d0651ec33b85e907d20a1c33586850b0645ccc55879f0b8204f405782c1007a01ec1ae97650a7104f604d85f881d320e40a1936102720344ba785c1002213649c580e90fee6204c2094f1018e1bc4a9f922506e64afc611813d044605ee7298e0f055a37d209ecddd1bb60a9c6eb40e990724d8400884d92716160c3439739028604e4068866f078a0b24c7b82eb05c604f44c7817b2eba3bfc90c822501d214a2111c385091d05ee111821b284617d4028413d82f620e49b0801109b24e2c2c1973901a21e7cbae813d015e57246df872b0bde1a120bdc8392e72050404681392e9e031c9b0801109b24e2c0a180d10e16203439c8281297a1fcca11975d1dfe1e1c301817b04ba09841538f471eb23d547548f49033a1faa130cf751d563d3465f8f5e84bb0aa415f8fad1f9e3e847e68f090dde3ada0bdc08d124610f436c93dd125e56a4ccd413da3aa3fdc9c540df8ef2280a069c0d315a60e1400f8ae301a62b4c1978add00b62b7cbc98acd0dbe0e7448840d381a6050c56e40d380d60e240698ae1003e2b8c56680df12ca4aa4bfe831c81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x428c1d0409d85b2101c3a6981f0e72160c2c38401014e026404e865a8803151c2a284070e9a195c203874d0f920e8216cc4010cfe0b6433f88c3080f02bc202c09b05c1100633f88c3056d09e613c8ada87fb00dc04c83fc87ff093c91e84af324617721fac10f069d0fbecad83f527410fa67cb8f990e1a3e4a1b3c02d12ed0896252803f11fd01b642185830032050c1f4806d0bae101c3a28281027263dc1e687fd00e7263c04d89dc80db0fbc1f4884301a2050c04d806d0bce17bc28d85f513d201cc0fe83ff080a08941b382b7152a05041a543678ec2571a112c84301a216f429c875080db0fbc200803f006e08941f4801902860d9c1ff8a4b028201b2202c4fd10fd0d9e1f783670a3e210c06885830d4236fc36b84050f4657221f7c3670a3e0fa406880af13d236fc206436790860fbc209842731a60d9a209c0d107de27a41f48583081a14b46df440d880e210c2c182ab31521cf49e4440781a21d72202c54108010fbe1f480af080200fc1f7440181a223fa1f7c3e907fe5a2c1f743ff815e210c06885830cfe63dc4d386cf116e077a1f7c0af01a222dc525822502825fba1f4c1631086270c2c180190cfe0fa40e3899d269e05ac2f286230eb21d4427e870887d319fc4e786272929007600e812487b7072cc5240098aaa0022188c75f284502f618885608177597431b40058176001405e43cf908e1a621dbc06b10ee0edc40d43b98e8e14321d9c21704223d8a1d8c3b3076108267b382091ed90ed683d91070e2a443a1d8d80b076242621d9d80b042e082482d43b1842240ca176c7190e3e41ea103c207020e0bb2100c7f704010b0e16182c51fd10bb61fc80af01360b8403542058b7e663a077c2030e0e54da007c7d50f86170c00e800f0a3a03bccc2915d040a4e3417643af8b0e61cc04740098afa191400443a797ae23521c0c56f2f2249d448c891d124a165447a892711ba1ee41f2853d07bd0dce579856d08262bc20eec33d03b90d8e02381de86a315c41da434586821b321a1c1d305010ce63b89378863b615406f406380c6158218ac1b90c810c468e3813281ab0efc18f8a9501aa5b7a17cc73b015a267405380af05c338643b381248427096c10980af1c320f4a10ac36f0ded084e1098214858f1bfc18942bf850228cc0a242938dfa2832141c13501a509e606e80d282ff053c0a980ae81bf2d2c05980df0032612c09c80b300322dec3c980b300322dec0a080d30aee1dc42e287b918162564068928d16f2055ebcd80ac81bf037c0a28b771696055c7448b7a82af037c0ab847f15b5055e0ab8b5d016628c43cf92e3078217044d48a0d0dfa1d8cbb641579696037c0698b77062a0b1c5bd8adb06fe15c41f38b8281bf2d2c06f8b5d026a4a4c57740df85062dec5a580b30fee0bfc5bb813515de0b745b880df2a8a2cdc5b9848f0a665bf206fcb770b5a2de42ff86b31232246c064928d1006166461940b381e22ddc05980d30ae2037c56d817f0afa145c5be89a90a5e596c3b4877d0ef6557c3f39517193a312c48c8b5d07124aa405680a5084605142e18563117a0be41c583bd289a2d2a059c0df15b605fc2be80f116ee2df409a966115de16b4a568b5d05ba557cc4d80b30692020ca0996af289e11dc5a584db102502ce06f8adb2cc205fc2be80f116ee04d45778b7d0b5a52b45ae955f05ba626c5b896cf0ed226a458480b3052609e405293f107121af40ab896d1fd20e2c98d86c6852703c45bb813515de2df42d694ad16ba6004b538b4b05120c441a84279804e5e741a0922504f105fe5bd8283057d037e0788b770aca453448e892712364a3433189190a3e2df43f3896901be1de4a5483891a8e2dec0568409145a2dc41708b7932ca2dcc9b78b36829b0a0c5bd40f181e22b6c504829327062de418e8b710d662df43f3814102fe034a078ca0905264e0c5bc831d16e21acc2d98b7d0fce26a40a080d302722bbc0a68b4b0f462cdc1d99535250e21e44b2897b1586200c6e1926b0586606c9ae80b10aea2dbc8bb80f085270a4c5b9431d81a22de45be814101a604e419c8aef06860c749bd434395de5d645be433982722bbc5be975901a2282409c8aef16f2050406980e116fa0ce4058831d02510ce608e8b5d0b06034419c8b73135260dc8cc855d0a9e3744300414d8282034c5778b7d0fce4b3c1d892ed0b2602c41a1814d23322dbc21485751a610d0e5778b7d259e1644c688b7086730ce4149c13905262bba19ccb7d16f21b7425687e716ee285c2d685cd096e56fc48c80b1096223d495488112af62d2c1c5829326722bba149cb7d0fce0a4c59b431d911a25f4cda429387660a4a15fc2bf16fa034c4fe8b7a857f2dec069857702722ddca8b891d124e034c6de8b7c850704d40a08aef1ad62dda08dc28316f2046c15f8b7116ee15bc19c8adb2d9e495cb30876906390ce628f811b16ba1ebc42983ce8507046c5ae80d306862de408d82bf16e22d745bb856f24ae0a0c2e7891b251a35f4056411b96ee1ebc5bc885306721da41a28adb0b5a15bc08d914c868b2ddc1a281351ad62bba1a2c3390ed21ebc4298b7916ee16b42b789a901a60d145a5924d16fa2d940a28b6f0b9603d49cf925708322464beb80b10d8a258ca1c8b72868b16b43c98321205254345b7925712c50ce61a28adb2d9e) (q (ReplayFast.packedGroup 6 0xd6033907b1fd2024401a804300ae408c0c5817111362244203815d21ea129422f964522220b0c7c34035812200d401b8067015e3cd483d8fe9030e441c317813b02f2021a09dc1a30c1610ec280845f2bfe22dc09d90f482f305fc01b907b1fd2068c057809b004e3e1cb53803102f24ed410082f9043d05e67388e73111e3b1c7ec90230572051e0bc90c281233cd4033907b21fe1b6c7f4817f015e00d43a980912f5a5102048c70b013622dc869809100ae3f448114091a1ea00dc45a80270122598456d8f872d4e14848d39110812300dc0438681272100d601b806720f63cd436d803521fe12bc38b8b9d22f2135cbd681f7086a0504043403580ce41ec7f484db006a06240a381c500ae441c3058407015a341487a815d112e245caff843b0121051e01a818900ce02bc04d907b1e6a3fa4811804d02e2226c44882e109b6057487a84a508be024681c850e806b019c83d8f351fd200d4811804d031605c444d88910122057487a845f32320232048c067080d00d601b806720f63fa40488491220e10ec22f860b034657fc87a8933006a2244109914280cf3cd47f48e711ce6019c7768037028e0874825923d114e224c42d81d721fe093c0f5818d20460244b768179220e117c861860b21ea069c01a914283d706240de826e831b39c473995fb031a064486181eb220d093e3a6911283af051c79a821d209648f445588d1049e1a5c0338eed095e373c88381d70e161bac64a86352045075e0338eed028e08748258f35247a22ac4688dcf03ae441a0a3c29b00ce3bb41a180b9a18627bc7f4406780ce0a6c05c8eec819b25c488940b99e6a01147388e7322260afc16c828107a606247f4802d1e6a01148258315091a02e425684af21fe1d34252850d21ea10ec30a94348173093c0498189016a3fa40168045028e0a5405c902310e621c40dd885923ca430c066833a862b3cd4825824f01260624022875d062a0a5405c902310e206ec8f290c3067729148b58ffd06ae472218ac4ad095e1fe43a690fe85b30874056904b28ae12b425790ff0e9a142a15fc045057e0a0410e904b28ae12bc81c42bf8282034c7388e73057e093c12b904b21d20c0410e42bfa0723e1c07e90c303aa06ec8838cc52045075e0eb829b050d0aa68cd9112854f0a0414dc3f922250a560268255099909ce02682550a4d09beafd902284c3230c110425da1861f4c18a423181f209ca107c195009208f444c41f3835e068488388c31fd107a63a4911283c3070481141878e8e444a0acc189039e06d488390230c6601241188ed481f3441c28198b721e903a6811823d10aa380a061c195035e408cbf99106817720fc889409d8782154c2a88961026501ce1e8834f01f101c6071826725a20e549aa406d8e56338428340658ffe3c72014c80b07410076319826f0cb90036036801d013a056410082810e921d3400680a7015600a40a98149131e252c3e485e51af6209c42685c1127602ec63f851d05361092014c15904021d342e8874904a200340538737013a01b400e80c305ee01c403980650902636403c835b026a00a43468447041901ce652829480cb0074036809d02b2080414087370e921d340068807014e030c17b80710b865a54b3995590c861744128820d088e03a412d81e1061a01cc1548065030d03a60598b6f12ce03a43914187966a2d7c37289670e462db4074cedb130a10541e44065803a01b404e81590402096c3a4874d001a030c17b96730ba2094410684470502190c0f0830d00e63e7405a8737055218bc0c4870b06f201945c28b41175a14ac37181e915b61dac827406586f2030c17b82012ce605643a4806d0502190c0f0830d0e9a1744128820d088e096cb198adb00f20cec032407397362dcc0398b8116c614ac1bc8c7881870564100874d0ba21d241288737055200340368281013a007405884af0a2a2e7c59e8b73049e09540398b6306f2413c80187b3037640f2039c84d30da0972006c15904021d3439b825b013a01b400e89450eba003485189e30552174417b9567095e01cc14a884d07820972039cb9f16c62e6c59e8b8d16e60de42b78257197500363ae806d040205643a68749007e00dc23982ab056e00344c782510ba20834223952100cb0d6c014cb3916be0e3c5b7400d80da080414082b703760aac01b803f005200344e981590e9a1d2439b809d003a1c2c1ab80e9109a170403983c1018601948ff818680cb11cc15482510ba20834223806505ee07cc672878f200901ce3ae807284030074036809d015e38643b38159109a061e04d8201122505661d0809b0f92252c13096490b4d0276068809d26265d74a3085bd15b60e8404d89a3024902760368141003a20f413e4073abd25d32036c18700da1012038d8cd0902031a036c3f3056d007604e801d015e0b644058752803b0adc04e830d00da100442287490faa1f0c1408343067e06ec15f85c3055660bcc22801d0e920944422828103121ebc385820d0ba2111c330893711fa21ac39b883704b60e2405983e511aa4a34039820f008a0a9c0ac807080e7170c098812d06b615841d7805f199655643f284ad117213c4660954b1b450076c22885d003a01ca200c09d05b21d3c0b983a0813b101c3a682d9013a1f642a885570802029c09283a088031f643ce87a30a82) (ReplayFast.packedGroup 6 0x20dc5bb8b7b0ade1c3c5c180df063e2d72017c03b00621b6c04983b5037200bc8114093807641ec889803101261d1c0dc9023047a2d0a017c0a121860074776803b20f64d4487a8f87005e03f41074093807641ec05090c307ae43a400e8eed006a00c488381e310ea3cd405b90f5094a601c8258093316e5402050c01d1dda00ec83d803500621b6c05081cf036a0ed4811823d1c063b1c45782308143136c81c8035012e2c24186803b20f6136c58980a101a615c42e7892511ba0f7c1208b02814300d404b8b09061a0074776803b20f639c473980fb0216044c09a8f8715ca00ac6b583bb041e2c5c58c90230f3e0d049b64097a2260fdc861813f003a3bb43f480d2803b00c40a780b907fa00e400e9411026a3d6a00ec03b0db600c406181d1076a441c0509023017241ec04b904b046e1a5c01a843b08be0072061c0a1204602e4029803b20f6025c82582370d2e00c401c80350db60aec0a5843b08be441c1da801da1ea182400e8185091a0ab2050c031029e02e41fe80391ce239cc0db82fd0922162405040b98076025c8258031007241ec01a8f35012602e481181b7092221b421d845f220e43d430495ff1262475c4cc8fa681733cd483d904b046e1a5c01a80310c6a3f648fd88a11606238448b81cd220e430c8bf899d2221025e01880970441028607397b0812f00c401c803b20f62384883862f012e07340db90c32046028479a80b9222245fc4988ec7233a434487490ad06ca21da05cca110061028601891f71142245c8bf893d2221025ec59803080df0724153403b806200ec037821a807700d4018904b0172071c0e481cb0366430c776910720460124124803b2c26227c435809721ea1114c648f86812f62dc018403b844e00c201ac0310076062401a403b831200c483d803b1dda06bc0f99107044226fa01dc031007a41ec01d8f350312053c36d809705fa02348118197220e11ac87f82e92881025e018818923c6025c8618115031200c401e810d20f639c4739904b0142441c0cb97b12045028604b90c31f0e04540c48031007a04349c9911100763cd47388e730c3a230c205835d247a59ecbe588a721ea10ec2284097a0f606240d681ab0326441c7768cd5204500ee0c4803b1dda025c061907a812f00ec7768189012e48ec811819921860fcc06e409780763bb40188189220e06c40ce902323a63dfc328904b21d20db41ac824d166900ee0c4803100a600e4044803520f6025c883846b0062062401a907b012e441c130904b046e230c03586db0075025e0c48039227606b4045403b831258547fb8752806b0a6c140822680633fa401a803b0062025c7768053014102e614d82a8814306247388e730296441c0c881a7028e408a04bc1a90342063c04b408b821e430a023c5a706d61dd2018c047204600c405780351ce239cc05097231dda0f4c04540a1808e408c01a8031013202bc0bf803b1ce239cc0968125015a022c46f8eed00a60242023c03500620264057817f007639c4739805d2302011c09684c10123169c3e483170539022e018907b00763fa47019221012100c60188eed007600d47f4806f00d6024410e888f112e412c48b822b204648ec883860b0c5e0aa413d91130116197c3d795f109b640e2045c43b088a43d4252803f08424374287406f85360332018c0b90536074c7be8fe91f0e00c414d8343007601bc21d846b220e182c31780a080df074c74b403b806a3fa436d90ff00de3bb402980b9011604ec14d81d301d20d0c7c3910729fa00c4305862f276a225c48b865d087610fc044803b21e904ee01a806f1dda02e409d81e1006a43fc0378eed017241ec38b80af02a23fa48838037013239c4739823d021e504421d812508b505460ec813b821e157a045cfe9027641ec0d1818b220e022c811413b83123fa407491070322408c0a88e1f05ca1262074c29b01bb07a41434097a0f6441c91d902280df3fa403780dd012e04ea06ed0ff0db6441ca7e860b03d9025e04b907b03d206fa037c09720f600d47388e7301ba1c947f480352476408c0c7802d209601bc3f490c303aa0a9a037c2492c26227c435804900dd037604b907b1fd243fc01a91070c160a6c14080dd209607ec81181bb027503767388e730e49025e1098fe9034243fc38b803501d243fc38b825b0db6019c120887521d1019e87f8b4316061d4c34080ad012e2ce201acfe91e6a019c83d80af048600d4776802d0342037487f84af0e2e001474588b3115e224c48a85db2bcd001683d90ff0e2e3cd404d80050fd2430c0b890232a9a1a444184171a0f643fc38b8f35095e1b6c7388e7302e2135c26a84350b4a0c0410a898505ca43d45d280b7220d05c65ce9637161d001687f84af008a090c36d806f10ca21bc002811f2882252c98b40dd9e6a019c83d80351dda3fa40d0802d008a037407d820f00de408c4338891012205e409dc9ef2185037679a806720f600d47768fe9034200b402280af01a604ec11290f5016e441c3f490c302f2408c0b8896f113610ec47190f51f0e037456d8e852d16123488987470a1d05e6033907b1e6a00d477680af044a43d405b91071fd206840e18179030e2c520bcc70b1a8609aa09dc4db20f606840168091112a224443588b1192e3a2c21d870b207202b42874091a99a0574883935121e9))) (q (ReplayFast.packedGroup 6 0x26437c829d1a72014cb919181319a077c3a3834d0d11014e023827b015e526c69c829d0df250542fa827b015e19ec2e08c7f0f0a0a5c155404781321be42568189101a1c2c001804710ee05bc05783a10d261d343a485d104a218bc3738949126a012c21d8447041a00dcb8c8053026a021a023c0990df21fdc02396b93022087a023c5c130da5db404e894b008d00c611e82d6805f014cbec80c4800b5d3c00c883d02720014011c0c703b63cea002c005107a5ce40a081392e9e050c06880d3066643240118af315ea2bc426e9105005e2bb40638ae91e760e3c87783c505d6409c11d825521021ce488b402f8282006441e975700e5008e09c974f107a03442e28077018e50a479d4005827200640a180d10b8a302a001c005000600bc002802307a2050400191130057210c13e402380061c2c002802301e20f3c8894023800a000c09c80bb2e9e00aa001c02300620014001910f222600d641281431095008e01a802321d200c40028b450736107a01ac023000a050406990e9066640e409c87710e3a5d4457d4023800a008c0a180310b8a000c8878e7116f600d4889881d0272302ca408458806b1dc48884023800a43a401180050272019a018c005028600640788031006a43a4033c0cb1d422bfa01ac003221e39c473980050d4600c40a180190b8a00942c187050e020f342f9863b2faa441c81c82ed33820462018c139000900be41e91128057031c2478f348047050c0594005a2260014103800500d662dc0118005027e3e1cb2d82788047008c0028137168a2d046b58ae88047001488983f121d20fe483d806b0006443c11f82331e6a22a4825400f81a60cbc09a8afe800b008c002907b001e00ac09a80d3005e2cdc5a0857100622d1c3f396f48063444c83d826d168604d40698b410ae2264c05a880d106e3124baa8068805f003c002907b004600ac09a80d304be02cc5bb85712eaa037c2698b5c80572bbc12f8ae88047001483d800f2226000c887811f028a008c8748825016609a412f884f0e6a43fc1e58b4716824a9416e8adb00625dba011c11f028a001483d800f2226008c015802f016620dc0a6402f84be233c1eb8b33067a430a015c83b168609b459b402385920e5c06f4005800a003e889800f031200bc31c8023026a003c0c49113005e02b4001910f0056441c44e80351dda06540d081ab204609747f44035a222023486990f5253a2b6c2908f868057068c0d78197005500be001910f0e6e1cbc83d9107035e065c0d1802f00573bb481182fd1fd1008e00791130006443c0a280230e6e1cbc83d802f220d008e0a29113109e003c0c480ad2226000c8878e711ce6209440e8821006a43fc0fb80230b1210b401540358006443c8898821103a20940078189015a39c4739850f0a161624261802bacae04241438f1b1dda41ec0ca9022801f000c8879113015a003c87f87351ce200aa007c00f028a02b488984db006a07dc3aa80230df61a0c4294035801e051405691130006443c3979107006202a4c4d96ab21ea2b6c516843f15e22dfc5c29523254a103c5c040318006443c889872f220e1c2c0a280fb087600c401a8b1305b6020ccb58eec806b10ec07d95ed01063bb4cb58d6b15ea137c5794031828a03ec37c8d8f01662c4c1978b18801f04d488980a9014a003c0188003221e209440e8a4321d21184a288153048a2652018cf350006443c7388e730d46444c641907b109e1c2c397910721b2408c32387090862000c887864702fe3e1c7398a0d04f1003e001910f1ce239cc35180ad222604b4b3f881d006a43fc007907b0e6e21440fb88bd0e01003e001910f222602b401a90ff1ce639c4b3f881d016604c4874812d07ae430c033800f0e5e441a007ce71222602b40968003221e39ccb3f881d006a43fc09890e901660f5c861806704b600c4776859d05da003c42687c30faa023c05e400f84b605fc0968131014a02a47388e730d8a0304048800f209602bc0ac835480cf21440fb80230f8661ca01ac7352a8d00c60bf855f00a6073420880af06d657ca017c1af035a022c776402ba28a213a00ec14115bd0016001910f33821cdc8894003800600ac018800503660a9a002c003005641ec002801d048608dc120883b1e6a412c1db90e8803b007487f907b0e2e000c01a80310db600ba002c0030056007401886db02ce1d4a001c003003a43fc811806720f61c5c01a806f1dda09d41e8802b00621b6c7388e730e4a412c3f5880d2226001401285c5109d001601e84ee800701bc776902300ce007487f907b0e2e00ac01a8f352a9a09cc34b8003000a412a037d02300ce41ec11e801d21fe1c5c01580310db623843a98b4280cf00ac153802b0062019c776801d21fe072c8a780f880cf00ac037803080770924581402f9606644c5a1402b803a43fc01a8031044e088483d904b0e2e00acafb8f34805700c4113907b0442412c11b801d21fe1c5c01e80350db600ac776802f0ea600ec0db9023045647b201dd13b015a05043aa402f9fba00c2015c031044e41ec110904b046e007487f8717006a1b6c033401d812e0074776803b20f600d405090c3005e2c241eb90e91f0e00ac07e820f204621d479a809384862c0a017c0a1012e00ec83d80310db600bc04981b9204608f459b409381660ed45bc8751107a) (q (ReplayFast.packedGroup 6 0x186a021c02d000601d4047807900d6010c02e919b0e9202740488fa5204a407c8108ec5088e11a2048c0991c3e3b34bcc86432b9a1694a0a405da04e387c02e98f32e2101e6140883f074203644c74043811e01d4002880d0e16000c050804309b61d343a58175222e3bc488686930b1a03cc4478897091a245448b809103de1b4a021c0a1011e01d4406870b000602ec3a480a5016e1a4c02182d7049201e4061c21d1f6101e634982d7049201e4060c21d1d9501e634982d704a61634079888f122a0244060807921c9030626e81208177445c77887eb0173087482840b78142023c03a880d0e16000caac821d095a02940488949128e216c8f29707208e3ec482487db1d9502967f5910122121f6c77740918d260242050c02d013b5c8c09a855e811f01d401680030df21cdc39987391cbe3fbc014910d220a409c3ed96731de101d604780750df204d40634075815e01d404780fb0132018c016880d0e16000c045809d0142031cb8884ad008602943e28eee814b1a4c31a80310dce3b4c3528948814304d404740918c6a1b9a03ac08f01f602640028063015e00b400180910116029403a408b82fe1784b3997192d361d4c8ad8673011501d604890250d263e94813880d0e163b142c680f3111e225448a886b0f8a2c4c03a804309d2031480f84ad0e8e05a437340918df2397cb3995591f4a3b1402187c4811f001403180af005a000c2af808f0122397c05040918122029670f841d0f7a0a74a0a409180d6024481290090482091c80d408f805a157c002806300d602bc0f3880d000605b404e8611014219ec047907d1da632fc16483531f8e24e2047c08f1dde08f4581408f80d61c2c0248031048e43ac11c808e8143018c035802d0b821be403d80c70fee28c41aa8df31f8e02b472b8538813b20343858fef1f823ae402480311fd620947f08239160500c63498030811f1c2c047409182221c2c8048fa51d8a023e179858c80a70aac17282b6809b1a4c31a86bf12521ba2000c6e9000228e44a44047a22e3cec8138033809a20ba016c0050b82011c029817f015e026c031806b005a01ec3fb8033015202b40518c7f00ce027404791e9084219d40488735028a169c041854f239d02763fb85c1104a0242047c053015e00b403d804700c602b405187f70b82023c048ce7f0b4d023e029802d00f61fdc505804700c605fc05785c1015a028c63f872f011e1e0c315408f8b821bd4378845480cf0f0423040338de2031c04e83c10e5e19d4360402d808e014c057808f013a1d4c033800500c60624406870b000602a405680a30a0e10ec016809108be025c0198fe71e16114c025403381423ccc0198eea81431844349862f009624c4499891511221ba4af38868812f3f0483c84691da5024621d817f000618ac0488fc120ea41e40ae94e300950246349880d012e090c0488fe70c5e54cc0254097812e3c2a04ed67306c5025e7978f390ef24f2a048c80d048602440ae90f921e61dc466c409184861a4c2e0880d111e225c48a89170dd2012c3168e6f0792169a016c43b0312442483e8feb005a59cc22f8f3721ee0adc0ae81c1111e40947638f1e805b3fac0c481df1dde12ac2c6802d1e6e22544358c96811f019c002805300c6011c0c480030d02023c05698cb012244047f5911521ee124c3b990a681231a040298063015a632c02380af014605fc22081890b821c2c0018091012e39a42d3409789261762048c69301223fb47f28fe30c1a5ebc7a88791127d024630886bf127e224c7c18a5a811f0ee49a8850721023fbc88b90fb091a035a045c20307aa4b8a033c05300ce20dcc844067808e014c0578063015a028c04d85c100ce080c3fb844280cf17043548c7f0f09018e057809b0b820034405894b131e018c418405384f60034029817300cd014e13d800d04fe011c0c480050b82203438580030742201c39b88372be21d240b785d104a21a4c302862f00a61234037820d088e1c4c0258931122a1ba437384af05ee190c2b381fb04a64114821881f130901be0018693031206f4b3982f72a9a159a029c62f00061a4c0c4898b05ee12bcaa686e7129224d4025843b088e10fcb22820d037a4072023c0050df2011cca88db900a609fc13d800d128a1d74b228067074220dcaf887492ace00dc00188e70f1d019e2e0809b0292252c4c780638f9217942fa8c7f29e21dfa029c0471b72654437c800502fe02bc04d805300ce51143fb806328e645d42a5855b0f521e9426b97252c5e0dd43a398a103be560400580172d524894a314063800a011c02980af02fe36e4ca886f900c6156c3d487a5104658bc1ba86752b65018e04d806703fe1be4c9385c1235e018c26b97250e8e168450c81e480c71be404d8067235e0d94a2299270b8215242ae854f086a018c0ef8747078e1042033c6f9040634e4354962f09aa156c21a882d01de1d1c0ef81e505d65cd2029c0af013636e437c85c1116e014c1018d390d525e34b17405380d602bc0bf86f9324e287c24187f7288a1be42c083d5106a0d940be40478df2001404c804700d609ec0bf80af0cf6014ca22848300ce5c6497183d507ea1602033d44500de09ecb95806703bd01be3fb95c307821072033c48300d61be42e086690cea0f541ba92e30a365c4421a8a1880a7011c13d80af00d6) (ReplayFast.packedGroup 6 0x10ec2468f3111de0b02014c001007a008c39a872f002a062437c870b000612acb3980291d8a012c76586050c66082c34a8185012a10ec900832a80531be4011872f000200f42558015104a207439a80030052082c19a90492006411c11c8cc51ec900a637c86f1029e17040b0995b0a36010a011c0150df200040a7870b0006420401481610bee008c828802d174e3cea016c1891145008e378814f02c20f54cad806b0df21c2c22e8f3b005a008c86481cf036a0b5488640239e760c745218023064e123a016c67f21ae239413c8f8c8053013c1d2401580020054035883f23c60e9200ac001002a20dc840802d106e420473f879f0dea053c2e08047221a187433e8a29005200e413b4029a102011477891e70356432200ac6f90052005472f9673008b011402681af04e101360258195204e1cbc810404b9de21cbc7754045a1024024769872f260d005601486f90dea000400280450e5e1cd440e8825009641e400a9009033a066c76990650072043408782f0802b1bd437c804b20e641e478e91652c1a08a400a804d0ca2092c816836f0e0d012e02581af032e013413180df00a6290c24740539e224594753404d9682053c5a286591ad62ce457482e7026604d4230854d0aba5f6423b404b9e66439c11f8b45166e2d041988d6b17a22ba409a8a4306a5011601486f90dea000400290811e760114023910d0e62441459b8b41167a09a426f80ad1675011e0d781971de24594813402980524204016c02d1e762c0c022c23b046a409c82889430eda5832021c0ad2a2900b600290810df200040588e5f018e59cc8138ef102621be436d814f0bee43bc30e86290472443487d8cb11966334468640298df2000400288250052031c8f1986d005a2c0a019c75b201100b65848b1716262c1c2b78135071e034c199853e80532c2458b8b13160635ac572813514863f1c1a9812716090006002880d000600b402180290062001c41f803300c60004397817701520172000c005000620340168043005200c4003883f0066018c385804b008a3c7475381a100023c44581804d162e011c589404db24e290c0f84045800a00b402180290062001c41f8003101a00cc0258063009a3bbc83e804503422c0c3e28b09162e2c4c11f8333256a6052026c003000a00b402180290062001c41f880d0066012c3088063015e1c2c349804d0ea605dc02995e701e6223c448848d122a22c4745809720f210ec317815f0a0d014e0498ed2809b20fc406803300961c2c3a3804d1da63ba412194411606135c0888435199d0136349809b008a01340798b030f8a2c2458b8b130b66090c12b8577269501360d081a502224194b1892b30f560c7c077404b9f823c2c7f5824316062d145a08177022235acb18803b94862ba2019c70b2f561cdcaf8828101120a0403a80331dde3a9c77483ff018100ce14081a9299a225c48b80331e6e3cc4223804a806706a4140804500660d9c88040338502533444b891710c2223c48a81a904b61a4c3178e0d00961ba42d9844904ae2c249a58b12806320dc0034029805a00a40188837204e00ec713924b308214a2018c02d0062015c026960d006500c60188029008600b4002880d204e3e94788883f00a640240d190210e5e1d1c02c90252882407a029d0270e161cdcaf8828100a500c60148043005a0014406870b006200ec39b883f106e57c403c804d1e22014e812901f07fe0874801404d8b82389cb0b87ab0bc617bc32580372e9a168c02697b1017e595c17d89e124661dfa026c04d1dc6014a026c57f312900ee81396111c4e183c01bc2eb05ea05f2018c029005a00c48138e27249649342944031806e00a4021802d00ba00cc7888031201100ce713924b063e14a2018cb03048608fc81290eb1c4e492c1df85288053010c01680050b8220343858003009a00a40bf80af00c600dc04d803b106e01740458001006639d483e823b196632dc6b58c390ac627ec09940019e6e3c743498635006208f4000405d906e001403180af013605fc021802d0b821bc437c807b103a019c056857b00ba3774a8a405d83b6011e6b58ae4807700a4021802d21023cec11d8b02805305b4021880d0e16000c02e803b1e76011c88680290c6605cc9e2905080770174021802d000a203438580030e6e20fc41b95f100f201d4319803b1e6e08749e2904c807700cc10e803b1e2d022e78580331fd50136026805d01221cdc002805d012220dc021802d101a1c2c03c806b2be201d40c8808982ea3c2c7f583ff018501d6799910921fa0ffc10e904880bb010c016880d0e161d243a58733222e3cec882807907fe02e2026c05d00ea1cbc02e80750e8e018c0b68043101a1c2c001805901123f049de907d20ee1844026848d0926434c83a408983163c2c7f594411fc901d6cd4908080b30014031806b015e026c01b817f008600b41749349011a022409a80592c5e080ca228747143e2f7a02ed5af20f2062c7f34043805a010c02e816d011e01d405780990116044203ac04300ba023c016807900d601d40b68fef28fa06448868f8d058a44649078f5c811f05b437c808f0e6e1ccc048c0f71fdd0176021802d00ba1be472f90270e6e023eb39811080bb010c016805d015e026404581112fe605da02ec043005a01e402e806b00eb466c3a4809d0122)))) (q (q (ReplayFast.packedGroup 6 0x58fa015c2ab0f9605f2014c7650ebe0aaa005c029001628c486b80468053005c41b8031001619fc1d5804d00561bd4018800b0cfe20dc1d5879f002200bc1818cdd0bee36bc37880290e16420488690270082526c86c8f3a808320dc014908100621e7c005867f0fb20044015802f0606656c3bd83ab21ae41446b788e8805f00a441b802e8057005c01888370f3e002c33f83ab21ae00a400880190b8253c417194bd05a21d443ab83c50fe61fd4ae48375005600be32486c28057005c2d280ad048e04bc45e806c8017005c0148011006220dc00c804100160d2c0158049005e0b8ca5e87510eae1fcc82080ad0be210bc2198506805f005c01888370f3e0044020800b069600ac3ec924d00521bc401795c9002e0104005834b106e00641be8044809325cc361402f80f6215c028402b906e1f343388a150bd1002e0208029006220dc3cf8011001614643ec85110df219c4393802f0bd1002e2dc80410052004401888370f3e17043e6800b29e252f416887510eae55a43f995c91b7e00acb308f850c42042c208400b8de21bd400580410f9a00a401888370f3e006402495c902aa3d72024c6f90b8200443ac807b015e503404d880b015a0d94b538507015205ec90a80eb004d002e02087cd0b7200a401888370f3e1704c8791ef0c4e0c4407f800b244e514caa28ba3294211cc395804f00290106008803128aa1e7c41b87dd07d61d840be80311fee5152017c44b06ca02bc0b189be805320dc01480310f3e004427d87e10682011c41b98f70f3e1f841a087d90b8203d41e1922b31e628141be8a430b4602f439c8625005e11ca014c017002200c42e088370f3e13ec3f080490692060438587af009e4434813810f0c660a0477880290c623fba014c017106e00c43cf801109f601243ec80410c4e086cb2d941f19be04d42f7838d0051013e00b804d870a037a024c017106e00c43cf801109f61f8400c87af0696062413d81c703a606ec1c480170e1644340008fef204e3bc40a2872d0c3e056c024985f30cd00c601883850b1615f441b8adb0ef244643e790c9064a007a025c25f0159011e00c8045802e0512018c0170b1600640188a31028900c602283890061011605680170022011c185858700320b3c0224047802213642c3857d0a9220dc00c804b14461f3c027804d0e720b8ca5e80ad008e289a027c6c90e560a32025c017002213642c3858b106e1e7c00c804b009a1b24365859b0bee0f242d2824700d901362c38837003202b4ad9404b802e20dc2c3858b0e8a09ec5ff808d0835011e00b80190b16091c1714045802e161c2be9461106e4414892837f08f500e61cf803880770e0c63d403996520f8a015c79f0b8200ac3424017802e081c025402d856a0acc6f5817d005a37a42448912802f005c0b1806a802f547400b803907e201ac01d8045060208b473f40459ca23a0c10b8e9c8077547400b803907e200ea01cc3ed002f013400b806b007209fc1fd89ad2a3a1d44405805306d900e6026806b00ba00e4022804d002e01ac1b6805307f604fc0e48adf000e1f440238f0f042203f47cb403980d6013402e801700b200f402788ff2dbe0db402983fb027e072401c87ad00d5017608383710ff61b4202cc06b20ce26b41fd404f8286005c026806b008a0db402983fb026e00f41b887f702d626744a08dd107b6013c8d64053866e014a022c09b0f3220c201cc06b008e3c3c1f480fd01a5005e026806b02d6179400b86bb06d9005e035844d133a547401e83f707f2005c422803911fe011201cc137028601ac02783b11c9600e41e9404fb0a20b7459f40399d32393410b8e7a802f01ac226899d2a3a04fc09b816b0bce17942f198bf316e050c02c803d07ee0fe40a78849009e017401c98450532217c00b806113b6155c031836b2a3a040c19a4063a66e261c16340618b0e021cc704039851e1e8c939922f114a1524b8887010072009a02ecbab15be15c42e7891d10fa017493985850089017642f8b5705ba13ac64c404f8286212409b83f900d6136c027984510be352499b86ff062601745d5404f87ee0a3c3d19273114a20ac027405d90be0b7457d4059927601aa029c06b316e1fbc0b285311241013e422858703ed0136035804b07f20fdc103951d02d626742f281fd008b0ec40218389057a0114001404b8e4201aa023c06b000e3b441088f008087010c0018f6504163daa022d03d04164192021c3b3041100ee1d2806a80730c4c8c2850c80671e4c158402d856a0acc7ab82111e9100ae21b856100c21932002c1430282001441e802a80531fccbb5402395da2f745754005827203442e280230032302c01183850009008e989814101a604e406880b300b62e2c5cb8aff0b5e0344989975c802b00040278023104a1cd43978837107e1be40008005000600f400a907920ee00a42559673006640240cf8ed2805340b48398f1d04962d1459b8b412dbe00b200ac023104a207441b883f000a00a400a8065066a0dc411f8b45166e2d04016c92b1ad600ea00ac0290046209439a872f107e00540c480010e16000c01681b50086228c3ca8f27046600e2021cf17208640f411f803987ae2cda016c02d20923c5c86c9002805b113c01e8189000600b44518f10805b00b4799986b23d900b600186950c0a18cc0c2809523f6) (q (ReplayFast.packedGroup 6 0xcc6438c4d2d9d00ce0188141170a018c0058021026a32342b7801318da01ac1bd8c848043018c0028b850062002c6b58b888027004c035803300ca00840278041191e002c646404180ca01ac010804f00820164034800b1a2901a6020806500b2004c68b405980d60e6c1928058804301ac0208065170a00cc0108c8b05ba344c6ce839b0b560e144604065804200145c340418066008400980410b8a050460d8adf003203444a940418082018e0108b86808300c4035804100162e22019c01300d600cc1c583c1077a34fc09c830f00b204d460d405980d62e14c0a892511ba0a12019c03300261fdc5c5403380262e2c0108b8700d604e40208a0b1711008659c806b00ca01645c28021006627fc03c4059804201ac032803100c6016400c806907160f046288c8d1f3e165a034c0310032008403580650632018c02c94a3051204e46288c8d0f2601c2032c06900c9018e0318b5e806700cc09a8064806701ac010830f01a600cc035803100322e14136838300d615c45cc403380ca005c018870b027200cc4298328806701ac09c8b85004209b40318d63180200cc67c406380ca018c035806500425774034c13515a9019602c8af080c704e45c2402180422d3202cc021169a01ac02c806516be0b7459c806316fd01961cb934280b300c45c2801900d6611c5c44021804200c60098b8a804301ac01880211ad62e140a080592e762b5202cc031004235ac5c28141023e1ebc02c8c012ffe254a02cc06b070a00c40358021066601a40328059065a357202cc0310f5e1e0c0108d6b00ee1fdc18f83bf06e20164bf68173132241fa034c06b00b20f92032cd6b170a15e446a928d2ee61da440286b5024500865788139004100e63598002806300c401c802115e100e600c85d2806301ac01c8141003230640328d630062138a032c0390032050460c80e100d61fdc1df836f0522243c93e94a51b4100e60358b85007201245af806500d601640284065970a2b543d5831f0db60efc3fb836f05220dc41af83412e3e0fbc35882dd00b21c2c1b48347123e2534c768b7e80c70e142d68bbd0a6e313a024c391023a0dec3f6849525c203244628c6b251500e600b8b850e1601ac429924d1ac62abc018c2671a2900860358b3904ce04d403a8ad4803b03941cb84168027004c141801d0062004c01080490e1600e40358b85177e01ecc978c868093012409a8af080935e4c0354013803a00c45c2806b0092004a02cc05900d5007600e806b073e26bc05a83850dd90076010806b003a01661338b38803b01ac02c830f0026203400e8b85007201940318bf280cb01ac01083d9073e16b44b69803325e52b4b684059802e01ac02c801d170a00e409e83ba80b301ac01d8b8507760ddc02c806916bd016603597bd004100ee0a080d2804300ec032806b00422f9402c8c51027201d60288b8480b3008401d806517ca01ac51d8a3d00b10196035814100d101462519814807301ac03480510025008601d801300d6008401c801d00d2014656f80650ca62fca01cc02100d600e409c8141177e01443bb403980d62e141c28074804301ac1ce80390041016e1f195051ed100e609c8b8500d60c9480083e28043004c0358089064a016c5c280210072322c0328c6080b701ac40685c500b60092044c06b09fe01ac1ce897d11ba4c1201dc06b007604e45c2805116be0e4c8354051870a01aa01dc06b007605045c28051070a31ea028c03b18da01ec0288c8680f701ac63683930282100c5c2405180d60e4c0a08b850aca621a01dc03b00a231b45df806b0026027c643857d024501460288b5e80b303841cf832500b216449954051854201aa01dc06b00a2016c5c2803b00d6014402d8b85177e31b42b88393310d014603580511ac231b4600839f01c2105a028c06b0e8201ac1bc87f100a2322a009c06b1712004c0a0807b15e201ac85a80d280f701ac09c80131711007602d801c80f302b45bf4075873a2064caa82670a6a163c9a5406d864a5012035c01716dd01a65c2992f026a2e14034976f05ba2bc2034c0690ca634ea034c017190e0e7c0098da1101a2e14032884f00d20e14644985d054a42ca009c013170901965c28065068204d43d183850fce3304034832315e24a5c3b496cf030619fc6644069870a0eec578406581a62e14024c0650b5a1f9c1c28cc100922302032c0651709019e9cf80f50b861e8c309805f305e5f5c04c965b004e02acb2240658ae21f9c1c283e71895018e00b83850fce2e1494b83bb19821da41918c1525362f4a027c041009e2e12020c06300ca2e142b780410df24b8cbc8878b2955018e3d78065170a01040318e8918c101966b58b8480c7005c926944510a5018600b83c30fda0dec1c78d0320e6234c46a8287328222b494690e72d4a096202ec37b19ce099cbb440598fce0e7c0804053802e6702028d95518a101065788031170a0104027c013171501261ce8d0e808304d40188b8100820124027953d1709013e3d783850ee201343f287f724ea357a026c017245650544298a2b002b1cdc00a4049901a34f45f98a51149e16b419998151236249494688dd2fce0e143b888c1299601a412083808083005c18d82c90f5e3a244648d5f2eda0d3c1c287712192431c42995792b9e0002018c13915e100be07285710632) (ReplayFast.packedGroup 6 0x3d42e180b102623994046801324822e6c001808f8afa2932001c1311cca02c421585c3017a081487590e5011e000c3a191a320e608dc821408f8926438c0919460811b161c9c68561173610a4372847d261d022609c802c810721dc07781f92935017628b84d3015a334a02dc0d30ed202940a0966100ba2ebc1c2805b0a760c34187832316da2d6c58c80ed2892020c16682dd3135017605280d302820e7c3b4857d070a1f9c1978653141e2d541ef83e1068203b4191811716262d04041825f0245016e0a080a5175e016c02083df0a6e5df202dcea101490126052811f01f60c940228035014a0e140a080d301c21da4020839f1d4101069328cb507bd00ce01a80a5070a001400e80410ee200cc88c4035800a171408f8019003a00c40248063011e00d43db8959251a055a024c0192ee600ce2bc801d2b6e520443d838b003600cc0aa947706de359201ac0050b8a0074031808f0caa495c00940338282034c2bc8005003a5cec00d81552946008c5b440318ee20072015c141003a2b6c19680d28047008c015838500621acc09c80ad15e500c6018813915d900c600e814101a60ccc002813915d265cc1c787712d8100ae2bc80050b7a1ad41c389d70005008e00e814116ea034a010c021003a04e4015814101a60ccc1c580050b8a008c1df803115b600cc03b80e1006900ce576997306f65da4bd04031803a05040698333000a21ec5768ae932e60dec02e83dd15e6235c92b89271fae2f8a011c02b071600c443d85c50282034c067803315b615e40114033866600cc03b8035ae76105c0568b6080630e2c3fb803515b600c43b78141019e034c2bb85c504ce01249308aea80931dbc03b80b3082e02b45a740358282033c06983330b8a00d45758b331b2e2f1c6918b50806b050406985770062099c1c28338806321ec574402b8716001443d8afa804300841e180a08043001403180290b7a1714047802122e600d440f84f300b2031c04686e11bc60a2c05686b51e8500860a080d300ca0384014800500c616f4009801f00ea0efc037812b00b213d4240803105a6569c414966c803f0b24050401d803a2dac00f814101a6001403c813915fa0224271401d80422ed400e801f0282034c03c8139077e2bf4a5180e128020a44a528ada803b007c09c8079070a2d6403c801f0282034c00e8b45000a02bc04480e306322bf41ca932b0b3233f40568b94803b007c00280af00f204e400e8afc8043007c20f801f0282034c03c8005015e2d14192959a803f2eb403c8021003e0cbc5da401f8042034c00f8afd00562ec45d680790b5a0e1417f853b16d600bc5ac801701ca118a010c01f01f6011200fc079070a00ac5d88079003e2d64141802116d600bc1de8027176a65ec877402186ae2eb42d68bad00f26514460401f80f22eb40248bb5026a2d1400f87890041012694c832e805f493400a831e80572eb402480d30e1600ac03c8055005e6054926892516d62374a178b4480931c2c5d68bb100f204d457e805b00922daa02dc02b00aa04d457e8bad176201e492682dd16b22e541cb85ff124a0224262402b976a2eb403c832f005603ec0178bb500f2025402d839f016e2bf202dc095175a15c402d8bb4816f01e45d68571016e49345da8b45073a016e5d8805b00f102de03c8bad0ae22ec45b580b7176a0e4c02dc089168a1b7c02d40b796d601e491587e506f64e24b7a8b950d6a02b2017c0d300f22eb45ac8319005e0d445b5402f96b200bc02280d300f20c645d68571176202e45da940f29461e2c1448071168900be069807916b20c645d68571005e02dc5b583c1176a02e60448398816f577403c402f8716034c03c8b59175a2bf4044802e812b0c9403c408b812a01a2043c189010e099404540b3875a1e4c190857701c2454c8d08957019222ec094823b17a902be2e2802500322ec200bc0170639029600b80b28143005c06f409f802e046a04ec0171459026e00b8a1c812f005c1174095802e13b2049c0170861024600b8c0e811f005c605408d802e123a045c01703e9022600b9830810f005cb0a407d802e58a203dc017050d01e600b8b7a80eb005c5a5406f802e2d72035c01716ed01a600b8b7080cb005c5774063802e2de202cc01716e5015600b8852809f005c1aa4041802e212a016c017109d00ae00b88508053005c59b4027802e2132006d8b7095200343128027094212940144027802e12a425084a5007e209c015854f0a3a145c1578767100e054c04d800d0502009ca2f807d2ae100ae25484a1094a034499b85a7002e62dc2e180c700560e0c2478de104323762015c017316e38641408189001a15642e1870b1c223a0c71c8737013620c43488a23005606f40dd965e805739b47128ddf2a9a39da014c0170052167c91380110f021e1c005857d24ae00ac140802d0cfe1efc2fd874e805700a42cf829f015e199c1b5802b2fb500b600b80130156029c3858281024a19fc12885d1088e08341a1805504461c440438737005a04d40b7931700dd00ce57590db15d900c6412881f19e90056394801480430e54969401380262d7c035802102722e142d6837b00620e3c46080328063018c018800b004204e45c2953d1a2900ce01980d280430084578403380c60084018801300d605040058b85026a31b4646856f06f6))) (q (ReplayFast.packedGroup 6 0x32e2015c009070a000402282ff15f200541cd83e10056002c4048bae805700241c28001008a0bfc57c839b07c22354946880517561acc35a8029815a2e4200fc015000201141a080ed0b161e8c004801f16260e1417f83231cb2431c8648e570f621f1c2b086b70bbe192cb0b401f802a0004022834101da162c07d8009065e007c0078b19070a0bfc19190c72192016c3d887c715b63f5486081a32c65007e00480150f46000402280ed06821704011951712364a3400585ad0b16007c3b492c9002e0efc18f971f32ea583402b8e2e804715942b68adb0026145cb3083a33119007e00a800b00020114b678adb0aca453448d928d003e3c4c00b401f877e4bda00bc0090b5a00041c28b6915da313c59a40158002005c0698141002a2be400e8a130011005600e8001002e034c0a08771001235ac2d6856f2a2e003c48d928d25922bb4926831f00aa0e1400a401b800a007400483330002006c5b4964f15f5006e011802a802f000407d8045001b00142de801d00120ccc0008385065a2b6c2bc803315f6003457999830071003600483330ee2000457d8b230159002600080a500ca002400e800d0282034c048832d006a2b6a006c009003a00040328d6b00d50026052801900d600240008065001a0b74037400d801a018c052801900d616b4004800100ca00a446680ac801b002c05240098002019415180a500d2002426d800d00f20064035808b09be0c2c02c400d80d2029403b85c509be022c04d8059014210b4a22895b0df201bc2d085a509724cd41c5987701a50026034800100ca002400e8077003a16cc0008065014a17142b7809f2b22028448c891b11ea4a34997806f063e511401486db280e0162004c0a5003200040228069014a002c03186b30032007c03a806b0b6603b417f858b0682045c6c5891b11e64a34a1092bb2f36200c204806f0fca5984beb83bf01020272001c0450003000400f80028003000c000800902722d9c1bd82c91ef20c3c464801d026a034c4818adb305e55a496687cb213d002600b80030592170c09a83c12eda1fdcc36835f01a604e400480970d4e6114a838adb0ad6003400d82932a29002600b8a31026a0f041af81390006034ca83801b15b5000600b8003026a034cc0a891d124e00040048a3129320072004c01700020d7cbb683c10b8a170c04b802f15b6145cb72801b0f3e60bcb2d857d00120b2c01f868a805f04d494180d2801b0d7c1e080ad0156029c4b08460800304d40698003302a249446e95dd002e00045b4936b16690006069831901c615c4c0a891d10fa0414493891b11e65774005801d268e454c3dd8adb0ed214c40068769239a004c5b093252ae60004400849a802f0a0c001865302722ebc32983850b5a657c4604003800601d41c2813916aa16b400b8b5b065e65c44604017805e000c03a838502722d54005801d002e1dc4bc8953d026a24745a480d300e6249c1e093a7002a41b2017c00302720a0c5ab807516aa63fc0284027870a012a00dc5170b861fdcc368c7f0d56009c2a5801b07a9009e3fb85c328e6503cbf680930a71000e09a80d3000615c401380a50786545c48d86630f56290c07a85c3282e2b6c28b802f0afa184c3f18ccb22de1fd4b05982f2faa1df40aa402f826a034c0018571004e0294a8b891b0cc6505c56d801d00ba54f40374027800616b409a80d30272605448d928d070a23041c59339005e0074b6187e5009a009cc0a892511ba0ccc1f2891b251a198c2d685c326664b54b618b4732da2b6c3f28241015a5a0488b402f826a034c00185ad070a23041c593390022605448d866301ea170c3d1803d005e5f5ca0b8adb0afa184c03380992abe485201ec7a3026a034c00185ad070a23041c59339302a246c33180f50b86026401e80c500be013a01ec00b026a04e401e87a301a6000c2d6838511820e2c99c80110ae203d4362851d2fae61cc0418061015a4cdc02987e518965bd43b486af305e09e402140618b5a230428781f7064a014485f9047010e0cfc1198b02807b02a4055803d09a6014c1d4829e809f184c586404b805a001a017d9a12c4e2db2001c13900d60e1409c800316ce4e7c5a0806b026a034c07a85c300962ebc3fb831f30da00bc3d5804d099e58b41928613074e0f92025c139077a01ac09a80d3101a1f9c1ce90ef004e4a241928adb217a1f2cc17400382722d0403587ed06f6000c0278a43175e65545d5804b18421b6c3728ca680972d04025806a809f013c001813900d60dec5a0838f016204c42158061175e0224025806b071e308483986e50e862e6c8b8800d801a02b2030c7a306f60e3c3f680f500162eacb168d0320e6234c03d88c5067e0c24182816d051201842c88360809f04e4035837b16820e3c3f68357026a034c00e833330562ebc1e18a430f56013404190ef217a207482190eb049208dc80d90730376013a001c13900d60dec5a0838f0fda2e442d98cfd1756000c5d7800b26820072001c7ed027201ac5a0838f06f62e4467e80db026a034c07a982b003a000c04687a30fda01ac5a0838f06f633f45d585b30ad22e6c37295d5184225d4cd3928d067e2d4a046c06b0fda2d041c780d31722036c0468123149902361bd87ed071e60ac047801c80071e8c09c8bab172201ac1bd8b41071e1fb41ab813501a6) (q (ReplayFast.packedGroup 5 0x44c0a8005000e00040018aeb1c5a0b74a8d8b4e8027001c001899b00022bac0088009016a0064007c2ef16b50016003800100062bac008800916925cec96b801d0192234c48c981516aa001400c8025285e2cca001c01101f60004009800300360112001c0130006003c008800906320064b278b67070a60ea009c00900060e5c0078011000203ec023801100120c64000800701f6033c00e8793008a0084a51828905be22ec4ab803122a5000e007801100120c640008013002a2bec001801900420074a518793051201c45744003802203ec0014015802203ec00080050089004e008800900022bb4aee8af90032006a007c0090ca6002400883190002001c07d80cf15fe003c1c298472a0e0104237801c8023002400a80d3002200041978aff000e2d6c1cb80e50025005600a80d28023001c0048001002a16b40088385002e2bac57682ff061e2fa495d401780120054008838505fe16b400380090a7649bc5a44011802e007400580110b161e7c00a85c10fee007c0118adb0a2e5b3cb3085b718fe0b7401f93bb0d3e13dc9c680852912028c08b9449242e26da011c015003e005c00e800b05ba15940048007070a37fc4f58b570d662d3a00fc017003a000417f8009000e2bac187838500162bec00a85ad15d265cc1ca96c12c664d2c359837315b5005e00a8007001200046b58aeb0ee2138200ac00102822be40038b5501ca00241cb8013870a0c3c17f8040801f001c0048397073e2d6a003c001001e0054003801915fe002400287af015e0e14cc5400f8012001c01d80e1185a003cc178014801f1da400a800700760064000800f15b6004c0248afe80271da40078adb002a001c01d80050f5e02bc00c800900020e14024998a801f16c40048015000e006401d8001070a01b48cf80e115fd001e00a80090002011407d801f000e0cbc00b800b0cfe003c17f853b068a2db402d82dd15b62e5c4ef96af0025005e004802700521da400480070b5a007c00a8001008a0d0407687a30b82008ca8b891b251a4b2400b87f7077e0c7cb6f925f114a0a3ca24807f10161ae2014c009000e007c00a8001008a0d04076858b0f460d1455c96cf21aa01f40168adb00460354c4f8016800f007c00a8001008a0d042c587a300122be417f8007068a2ae4b6790d50cfe2b6c01685b101aa58b45b397452f05001e0008af9003e005402280ed01f6001c31380290016016c66f8307036e5122014c001008a00241c282ff15f22eac5a0962d07360f8446a928d22da5e6c014400780120e1400a802b0f8e001a015c009070a000457c801f002a01141a08b41073600ac12d81dd006e) (ReplayFast.packedGroup 1 0x44003800100062bac002801d1ad600345aa4005800e000c4cd800115d6004400480b5002600145ab800b001d0016003800316aa00240008aeb2de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41653 : (runProg 6 (evenMask 217) (s41653,get4 s41653 0) p41653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h80 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z3176 62),(R Z7488 u64 64),(R u1 Z3 1)⟩,⟨Z1093,Z4112,Z1093,Z1093⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5003,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z6296,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3439,(R (R Z7659 u64 64) u94 94),Z182⟩,⟨(R (R Z1248 u72 72) u87 87),Z4560,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 Z1918 109),Z5272,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R (R Z6599 u64 64) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z587 u16 16),Z3708,(R Z7784 u94 94),(R Z587 u16 16)⟩,⟨Z1407,(R (R Z4784 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2087,(R Z5539 u87 87),Z2087,Z2087⟩,⟨(R Z2835 u87 87),(R Z6880 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z3974 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u62 Z1528 62),(R (R Z4869 u8 8) u72 72),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2273 107),Z5764,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7257 u74 74) u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3242,(R Z7534 u94 94),(R u65 Z30 65)⟩,⟨(R u70 Z1127 70),Z4252,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1779,Z5035,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6364,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,Z7689,(R u65 Z233 65)⟩,⟨(R u26 Z1309 26),Z4620,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u70 Z1976 70),Z5304,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2714 113),(R Z6709 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z738,Z3762,(R Z7817 u64 64),Z738⟩,⟨Z1423,(R (R Z4803 u8 8) u72 72),Z1423,Z1423⟩,⟨Z2175,(R Z5573 u87 87),Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R Z7117 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z1001,(R (R Z4004 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1583,(R (R Z4888 u8 8) u72 72),Z1583,Z1583⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3033 107),Z7400,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3300,(R Z7596 u64 64),(R u65 Z71 65)⟩,⟨Z1157,(R Z4402 u87 87),Z1157,Z1157⟩,⟨Z1850,Z5205,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z3578,(R Z7736 u94 94),Z344⟩,⟨(R u26 Z1325 26),Z4712,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2026,Z5362,Z2026,Z2026⟩,⟨Z2763,(R Z6792 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3816,(R Z7852 u64 64),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1449,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1449,Z1449⟩,⟨(R u43 Z2224 43),Z5682,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,(R Z7151 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z1023,(R (R Z4028 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1614,Z4929,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5859,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3080,(R Z7425 u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,(R Z7634 u94 94),(R u65 Z128 65)⟩,⟨Z1205,Z4520,Z1205,Z1205⟩,⟨Z1877,Z5249,Z1877,Z1877⟩,⟨Z2653,Z6562,Z2653,Z2653⟩⟩,⟨⟨(R u43 Z519 43),Z3632,(R Z7768 u64 64),(R u43 Z519 43)⟩,⟨Z1385,(R (R Z4748 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2052,Z5447,Z2052,Z2052⟩,⟨Z2797,(R Z6839 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z922,Z3866,Z922,Z922⟩,⟨Z1489,(R (R Z4851 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z5721,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R (R Z7206 u74 74) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1039,(R Z4068 u87 87),Z1039,Z1039⟩,⟨(R (R Z1649 u16 16) u64 64),Z4963,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6156,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3103,(R Z7453 u94 94),Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u62 Z3182 62) u64 64),(R Z7503 u94 94),(R u1 Z18 1)⟩,⟨Z1097,(R Z4200 u87 87),Z1097,Z1097⟩,⟨Z1731,Z5011,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6304,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3464,Z7671,(R Z190 u72 72)⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨(R u109 Z1931 109),Z5280,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z6622,Z2677,Z2677⟩⟩,⟨⟨(R u80 Z596 80),Z3715,(R Z7788 u94 94),(R u80 Z596 80)⟩,⟨Z1411,(R (R Z4789 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2098 u72 72),(R Z5548 u87 87),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2839 u87 87),Z7071,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z989,(R (R Z3983 u8 8) u72 72),Z989,Z989⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z4873 u8 8) u72 72),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u107 Z2277 107),Z5769,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7262 u74 74) u94 94),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3252,(R Z7545 u64 64),Z35⟩,⟨Z1134,Z4296,Z1134,Z1134⟩,⟨Z1784,Z5043,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3524,(R Z7697 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1313 26),Z4640,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u70 Z1988 70),Z5311,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2725 113),(R Z6749 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z749 u16 16),Z3767,Z7828,(R Z749 u16 16)⟩,⟨(R u26 Z1427 26),(R (R Z4807 u8 8) u72 72),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2195,Z5653,Z2195,Z2195⟩,⟨Z2868,Z7129,Z2868,Z2868⟩⟩,⟨⟨Z1005,(R (R Z4010 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1587,(R (R Z4893 u8 8) u72 72),Z1587,Z1587⟩,⟨(R u45 Z2330 45),Z5810,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),(R Z7410 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3311 u126 126),(R Z7600 u94 94),(R u1 Z91 1)⟩,⟨Z1161,(R Z4420 u87 87),Z1161,Z1161⟩,⟨Z1857,Z5221,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6480,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3593,(R (R Z7740 u64 64) u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨Z1360,(R (R Z4735 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2034,Z5384,Z2034,Z2034⟩,⟨Z2773,Z6801,Z2773,Z2773⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3821,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1459,(R (R Z4838 u8 8) u72 72),Z1459,Z1459⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,(R Z7189 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z1027,(R (R Z4035 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1621,Z4934,Z1621,Z1621⟩,⟨(R Z2457 u16 16),Z5867,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3090,Z7434,Z3090,Z3090⟩⟩⟩,⟨⟨⟨Z150,Z3353,Z7646,Z150⟩,⟨Z1212,Z4530,Z1212,Z1212⟩,⟨Z1881,Z5257,Z1881,Z1881⟩,⟨Z2661,(R Z6574 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z545 107),Z3641,(R Z7772 u94 94),(R u107 Z545 107)⟩,⟨Z1390,(R (R (R Z4770 u8 8) u72 72) u87 87),Z1390,Z1390⟩,⟨Z2060,Z5494,Z2060,Z2060⟩,⟨Z2809,(R Z6850 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R Z933 u90 90),Z3875,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1507,(R (R Z4855 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z5731,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R (R Z7226 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z1044,Z4088,Z1044,Z1044⟩,⟨(R u80 Z1657 80),(R Z4974 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2509 113),(R Z6174 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7457 u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R Z7513 u94 94),(R u65 Z22 65)⟩,⟨Z1104,Z4230,Z1104,Z1104⟩,⟨Z1756,Z5020,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6316 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3489,Z7675,Z194⟩,⟨Z1293,Z4588,Z1293,Z1293⟩,⟨Z1949,Z5287,Z1949,Z1949⟩,⟨Z2681,Z6674,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z609 80),Z3733,(R Z7792 u94 94),(R u80 Z609 80)⟩,⟨(R u26 Z1415 26),(R (R Z4793 u8 8) u72 72),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5554 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R Z7086 u94 94),Z2844,Z2844⟩⟩,⟨⟨Z993,(R (R Z3992 u8 8) u72 72),Z993,Z993⟩,⟨Z1575,(R (R Z4878 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z5775,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3007 43),(R (R Z7282 u64 64) u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3261,Z7574,(R u1 Z43 1)⟩,⟨Z1149,Z4358,Z1149,Z1149⟩,⟨(R u107 Z1819 107),Z5048,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2577 49),Z6410,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3546,(R Z7703 u94 94),Z300⟩,⟨(R u26 Z1317 26),Z4680,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2009,(R Z5333 u87 87),Z2009,Z2009⟩,⟨(R u62 Z2742 62),Z6779,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u80 Z758 80),Z3793,Z7837,(R u80 Z758 80)⟩,⟨Z1431,(R (R Z4812 u8 8) u72 72),Z1431,Z1431⟩,⟨(R (R Z2206 u74 74) u110 110),Z5666,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2872,(R Z7139 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z1009,(R (R Z4015 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1591,(R (R Z4898 u8 8) u72 72),Z1591,Z1591⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5828,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3054,(R Z7414 u94 94),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3315,(R (R Z7604 u64 64) u94 94),(R u1 Z104 1)⟩,⟨Z1165,Z4479,Z1165,Z1165⟩,⟨Z1864,(R Z5226 u87 87),Z1864,Z1864⟩,⟨Z2636,(R Z6492 u64 64),Z2636,Z2636⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3613,Z7746,(R (R Z455 u74 74) u77 77)⟩,⟨Z1368,(R (R Z4740 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2043,Z5409,Z2043,Z2043⟩,⟨(R Z2782 u126 126),(R Z6817 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3832,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1463 u90 90),(R (R Z4842 u8 8) u72 72),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2233 107),Z5701,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2888,(R (R Z7193 u74 74) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z1031,(R (R Z4039 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1625,Z4942,Z1625,Z1625⟩,⟨(R u80 Z2479 80),(R Z5994 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3095,Z7442,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3384,(R Z7651 u64 64),(R Z164 u8 8)⟩,⟨Z1223,Z4538,Z1223,Z1223⟩,⟨Z1885,Z5261,Z1885,Z1885⟩,⟨Z2665,(R Z6586 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u107 Z554 107),Z3660,(R Z7776 u94 94),(R u107 Z554 107)⟩,⟨Z1394,(R (R Z4775 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2070,(R Z5526 u87 87),Z2070,Z2070⟩,⟨Z2815,(R (R Z6855 u64 64) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z957,Z3880,Z957,Z957⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z4860 u8 8) u72 72),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u43 Z2249 43),Z5744,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7238 u74 74),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z1067,Z4098,Z1067,Z1067⟩,⟨(R u80 Z1661 80),Z4991,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2513 113),(R Z6190 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 Z3121 45),Z7464,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,(R Z7530 u64 64),(R u65 Z26 65)⟩,⟨Z1113,Z4238,Z1113,Z1113⟩,⟨Z1772,Z5026,Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6336,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3498,Z7683,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1304 u90 90),Z4608,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1967 u6 6),Z5299,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2700 49),Z6696,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u45 Z631 45),Z3758,(R (R Z7796 u64 64) u94 94),(R u45 Z631 45)⟩,⟨Z1419,(R (R Z4798 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5561 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z7099,Z2852,Z2852⟩⟩,⟨⟨Z997,(R (R (R Z3996 u8 8) u72 72) u87 87),Z997,Z997⟩,⟨Z1579,(R (R Z4883 u8 8) u72 72),Z1579,Z1579⟩,⟨(R u45 Z2311 45),Z5783,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3016 43),(R (R Z7291 u64 64) u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3296,Z7584,(R u65 Z64 65)⟩,⟨Z1153,(R Z4384 u87 87),Z1153,Z1153⟩,⟨Z1833,(R Z5194 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3569,(R Z7729 u64 64),(R Z323 u8 8)⟩,⟨(R u26 Z1321 26),Z4692,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2021,(R Z5339 u87 87),Z2021,Z2021⟩,⟨(R u62 Z2751 62),(R Z6784 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3800,Z7843,(R u80 (R u78 Z807 78) 80)⟩,⟨Z1445,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1445,Z1445⟩,⟨(R u43 Z2218 43),Z5671,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2876,(R Z7143 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z1019,(R (R Z4021 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1602,Z4925,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5849,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3075 u64 64),Z7419,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,Z7627,(R u65 Z118 65)⟩,⟨Z1173,Z4494,Z1173,Z1173⟩,⟨Z1870,(R Z5232 u87 87),Z1870,Z1870⟩,⟨Z2648,(R Z6536 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u26 Z473 26),Z3617,Z7759,(R u26 Z473 26)⟩,⟨Z1377,(R (R Z4744 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2048,(R Z5422 u87 87),Z2048,Z2048⟩,⟨(R Z2786 u126 126),Z6825,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 Z900 26),Z3859,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1467,(R (R Z4846 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u107 Z2237 107),Z5712,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2892,(R Z7199 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z1035,(R (R Z4047 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1636,Z4947,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6112,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3099,Z7448,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z175,Z3432,(R Z7655 u94 94),Z175⟩,⟨Z1238,Z4543,Z1238,Z1238⟩,⟨Z1889,Z5267,Z1889,Z1889⟩,⟨Z2669,(R Z6594 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z559,Z3684,(R Z7780 u94 94),Z559⟩,⟨Z1399,(R (R Z4779 u8 8) u72 72),Z1399,Z1399⟩,⟨Z2080,(R Z5533 u87 87),Z2080,Z2080⟩,⟨Z2821,Z6869,Z2821,Z2821⟩⟩,⟨⟨Z970,Z3884,Z970,Z970⟩,⟨Z1521,(R (R Z4864 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u107 Z2269 107),Z5756,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7247 u64 64) u74 74),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z1078,Z4104,Z1078,Z1078⟩,⟨(R u80 Z1671 80),Z4998,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2517 113),(R Z6214 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u62 Z3179 62) u64 64),(R Z7492 u94 94),(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),Z4118,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5007,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6298,Z2522,Z2522⟩⟩,⟨⟨Z187,Z3460,Z7663,Z187⟩,⟨(R (R Z1250 u72 72) u87 87),Z4566,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 Z1924 109),Z5274,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R (R Z6600 u64 64) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z588 u16 16),Z3710,(R Z7785 u94 94),(R Z588 u16 16)⟩,⟨Z1408,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1408,Z1408⟩,⟨Z2089,(R Z5542 u87 87),Z2089,Z2089⟩,⟨(R Z2836 u87 87),(R Z6883 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z3975 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u26 Z1530 26),(R (R Z4870 u8 8) u72 72),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2274 107),Z5765,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7258 u74 74) u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3244,(R Z7535 u94 94),(R u65 Z31 65)⟩,⟨Z1128,Z4272,Z1128,Z1128⟩,⟨Z1780,Z5039,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6366 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,Z7693,(R u65 Z239 65)⟩,⟨(R u26 Z1310 26),Z4636,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u70 Z1979 70),Z5306,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2718 113),(R Z6710 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z746 u16 16),Z3763,Z7821,(R Z746 u16 16)⟩,⟨(R u26 Z1424 26),(R (R Z4804 u8 8) u72 72),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2176,(R Z5578 u87 87),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R Z7119 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z1002,(R (R Z4006 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1584,(R (R Z4889 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3035 107),Z7401,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z88,Z3307,(R Z7597 u94 94),Z88⟩,⟨Z1158,(R Z4404 u87 87),Z1158,Z1158⟩,⟨Z1851,Z5207,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6466,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3579,(R Z7737 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1326 26),Z4720,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2028,Z5368,Z2028,Z2028⟩,⟨Z2764,Z6794,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3817,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1456,(R (R (R Z4822 u8 8) u72 72) u87 87),Z1456,Z1456⟩,⟨(R u43 Z2225 43),Z5687,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,Z7167,Z2881,Z2881⟩⟩,⟨⟨Z1024,(R (R Z4030 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1617,Z4931,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5861,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3085,Z7429,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R Z7642 u64 64),(R u65 Z130 65)⟩,⟨Z1206,Z4522,Z1206,Z1206⟩,⟨Z1878,Z5252,Z1878,Z1878⟩,⟨Z2654,(R Z6566 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u43 Z522 43),Z3633,(R Z7769 u94 94),(R u43 Z522 43)⟩,⟨Z1387,(R (R Z4750 u8 8) u72 72),Z1387,Z1387⟩,⟨Z2054,Z5459,Z2054,Z2054⟩,⟨Z2803,Z6842,Z2803,Z2803⟩⟩,⟨⟨(R Z930 u90 90),Z3868,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1490,(R (R Z4852 u8 8) u72 72),Z1490,Z1490⟩,⟨Z2242,Z5722,Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z7215 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1040,Z4074,Z1040,Z1040⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4968 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6158,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3104,(R Z7454 u94 94),Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u62 Z3184 62) u64 64),Z7504,(R u65 Z19 65)⟩,⟨Z1099,Z4206,Z1099,Z1099⟩,⟨Z1742,Z5013,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z6306,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3465,(R Z7672 u64 64),Z191⟩,⟨(R u26 Z1255 26),Z4578,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1939,Z5281,Z1939,Z1939⟩,⟨Z2678,Z6638,Z2678,Z2678⟩⟩,⟨⟨(R u80 Z597 80),Z3716,(R Z7789 u94 94),(R u80 Z597 80)⟩,⟨Z1412,(R (R Z4790 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2099 u72 72),(R Z5550 u87 87),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z7073 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z990,(R (R Z3984 u8 8) u72 72),Z990,Z990⟩,⟨Z1572,(R (R Z4875 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z5771,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2999,(R (R Z7263 u74 74) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3255,(R Z7566 u64 64),(R u1 Z37 1)⟩,⟨(R u70 Z1137 70),Z4312,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u43 Z1789 43),Z5044,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z6394,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3525,(R Z7700 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1314 26),Z4648,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z1990 u110 110),(R Z5313 u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2726 113),(R Z6753 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z750,Z3769,(R Z7832 u64 64),Z750⟩,⟨(R u26 Z1428 26),(R (R Z4808 u8 8) u72 72),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R Z2202 u110 110),Z5657,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2869,(R Z7136 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z1006,(R (R Z4011 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1588,(R (R Z4894 u8 8) u72 72),Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z5820,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3044 107),Z7411,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3312 u126 126),(R Z7601 u94 94),(R u1 Z92 1)⟩,⟨Z1162,Z4470,Z1162,Z1162⟩,⟨Z1858,(R Z5223 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6486,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3595,Z7741,(R Z352 u87 87)⟩,⟨Z1361,(R (R Z4736 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2035,Z5392,Z2035,Z2035⟩,⟨Z2776,(R Z6809 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3825,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1460 u90 90),(R (R Z4839 u8 8) u72 72),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2229 107),Z5694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R Z7190 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z1028,(R (R Z4036 u8 8) u72 72),Z1028,Z1028⟩,⟨(R Z1622 u87 87),Z4936,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5972,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3091,(R Z7435 u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z156,Z3357,Z7647,Z156⟩,⟨Z1214,Z4532,Z1214,Z1214⟩,⟨Z1882,Z5258,Z1882,Z1882⟩,⟨Z2662,(R Z6578 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u107 Z547 107),Z3652,(R Z7773 u94 94),(R u107 Z547 107)⟩,⟨Z1391,(R (R Z4772 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2061,Z5499,Z2061,Z2061⟩,⟨Z2810,(R Z6851 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z934 u90 90),Z3876,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1510,(R (R Z4856 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z5737,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2949,(R (R Z7229 u74 74) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z1063,Z4090,Z1063,Z1063⟩,⟨Z1658,(R Z4975 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2510 113),(R Z6176 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7458 u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨Z1106,Z4232,Z1106,Z1106⟩,⟨Z1768,Z5021,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3491,Z7678,(R u1 Z206 1)⟩,⟨Z1299,Z4592,Z1299,Z1299⟩,⟨Z1955,Z5289,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z610 80),Z3735,(R (R Z7793 u64 64) u94 94),(R u80 Z610 80)⟩,⟨(R u26 Z1416 26),(R (R Z4794 u8 8) u72 72),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5555 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2846,Z7087,Z2846,Z2846⟩⟩,⟨⟨Z994,(R (R (R Z3993 u8 8) u72 72) u87 87),Z994,Z994⟩,⟨Z1576,(R (R Z4879 u8 8) u72 72),Z1576,Z1576⟩,⟨(R u45 Z2308 45),Z5776,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3009 43),(R (R Z7286 u64 64) u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3262,Z7576,(R u1 Z44 1)⟩,⟨Z1150,(R Z4374 u87 87),Z1150,Z1150⟩,⟨(R u107 Z1827 107),Z5050,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6414 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3547,(R (R Z7704 u64 64) u94 94),Z317⟩,⟨(R u26 Z1318 26),Z4682,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2017,(R Z5335 u87 87),Z2017,Z2017⟩,⟨(R u62 Z2748 62),Z6780,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z776 u77 77),Z3794,Z7838,(R Z776 u77 77)⟩,⟨Z1432,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1432,Z1432⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,(R Z7140 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z1016,(R (R Z4016 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1592,(R (R Z4900 u8 8) u72 72),Z1592,Z1592⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5829,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3067,Z7415,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3316 u126 126),Z7608,(R u65 Z115 65)⟩,⟨Z1166,Z4480,Z1166,Z1166⟩,⟨Z1866,(R Z5227 u87 87),Z1866,Z1866⟩,⟨Z2642,(R Z6498 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R u26 Z462 26),Z3614,Z7754,(R u26 Z462 26)⟩,⟨Z1369,(R (R Z4741 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2044,Z5411,Z2044,Z2044⟩,⟨Z2783,(R Z6820 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1464,(R (R Z4843 u8 8) u72 72),Z1464,Z1464⟩,⟨(R u107 Z2234 107),Z5708,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,(R Z7196 u74 74),Z2889,Z2889⟩⟩,⟨⟨Z1032,(R (R Z4040 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1626,Z4943,Z1626,Z1626⟩,⟨(R u80 Z2480 80),Z6012,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3096,(R Z7443 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z165,Z3385,(R Z7652 u94 94),Z165⟩,⟨(R Z1224 u8 8),Z4540,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1886,Z5262,Z1886,Z1886⟩,⟨Z2666,(R Z6588 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z556 107),Z3672,(R Z7777 u94 94),(R u107 Z556 107)⟩,⟨Z1395,(R (R Z4776 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2076,(R Z5527 u87 87),Z2076,Z2076⟩,⟨Z2816,Z6857,Z2816,Z2816⟩⟩,⟨⟨Z958,Z3881,Z958,Z958⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R Z4861 u8 8) u72 72),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u43 Z2250 43),Z5746,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2960,(R (R Z7239 u74 74) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z1068,Z4099,Z1068,Z1068⟩,⟨(R u80 Z1668 80),Z4993,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2514 113),(R Z6196 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3143 109),(R Z7467 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3238,(R Z7531 u94 94),(R u65 Z27 65)⟩,⟨Z1122,Z4240,Z1122,Z1122⟩,⟨Z1774,Z5028,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z6346 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3500,(R Z7684 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1305 u90 90),Z4609,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1969 u6 6),Z5300,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2708 113),(R Z6698 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3759,Z7801,(R u45 Z633 45)⟩,⟨Z1420,(R (R (R Z4799 u8 8) u72 72) u87 87),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5563 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7103,Z2853,Z2853⟩⟩,⟨⟨Z998,(R (R Z4001 u8 8) u72 72),Z998,Z998⟩,⟨Z1580,(R (R Z4884 u8 8) u72 72),Z1580,Z1580⟩,⟨(R u45 Z2312 45),Z5787,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3018 43),(R (R Z7292 u64 64) u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3297,(R Z7587 u64 64),(R u65 Z65 65)⟩,⟨Z1154,(R Z4385 u87 87),Z1154,Z1154⟩,⟨Z1837,Z5196,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3572,(R Z7732 u64 64),(R Z324 u8 8)⟩,⟨(R u26 Z1322 26),Z4694,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2022,Z5353,Z2022,Z2022⟩,⟨(R u62 Z2752 62),Z6787,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u80 Z809 80),Z3810,(R Z7845 u64 64),(R u80 Z809 80)⟩,⟨Z1446,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1446,Z1446⟩,⟨(R u43 Z2221 43),Z5674,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,(R (R Z7144 u64 64) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z1020,(R (R Z4023 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1605,Z4926,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5854,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3077 u64 64),Z7420,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,Z7628,(R u65 Z125 65)⟩,⟨Z1201,Z4496,Z1201,Z1201⟩,⟨Z1873,(R Z5234 u87 87),Z1873,Z1873⟩,⟨Z2650,Z6540,Z2650,Z2650⟩⟩,⟨⟨Z474,Z3618,Z7761,Z474⟩,⟨Z1381,(R (R Z4745 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2049,(R Z5423 u87 87),Z2049,Z2049⟩,⟨Z2787,(R Z6828 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u26 Z901 26),Z3860,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1468,(R (R Z4848 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z5714,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2916,(R Z7200 u74 74),Z2916,Z2916⟩⟩,⟨⟨Z1036,(R (R Z4048 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1646 u16 16),Z4949,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2491 49),Z6126,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3100,Z7449,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z176,Z3433,(R Z7656 u94 94),Z176⟩,⟨Z1240,Z4544,Z1240,Z1240⟩,⟨Z1890,Z5268,Z1890,Z1890⟩,⟨Z2670,(R Z6596 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z565,Z3688,(R (R Z7781 u64 64) u94 94),Z565⟩,⟨Z1400,(R (R Z4780 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2081,(R Z5534 u87 87),Z2081,Z2081⟩,⟨Z2827,Z6870,Z2827,Z2827⟩⟩,⟨⟨Z971,Z3885,Z971,Z971⟩,⟨(R u62 Z1523 62),(R (R Z4865 u8 8) u72 72),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2270 107),Z5758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R (R Z7248 u74 74) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R Z1089 u87 87),Z4106,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1673 u94 94),Z4999,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2518 113),(R Z6218 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 Z3151 109),Z7483,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u62 Z3180 62) u64 64),Z7497,(R u1 Z8 1)⟩,⟨Z1095,Z4190,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5008,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6300,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3462,Z7665,(R Z188 u72 72)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4568,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 Z1925 109),Z5276,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,Z6608,Z2675,Z2675⟩⟩,⟨⟨(R Z590 u16 16),Z3712,(R (R Z7786 u64 64) u94 94),(R Z590 u16 16)⟩,⟨Z1409,(R (R Z4787 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2092,(R Z5546 u87 87),Z2092,Z2092⟩,⟨(R Z2837 u87 87),(R (R Z7044 u74 74) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z986,(R (R Z3976 u8 8) u72 72),Z986,Z986⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z4871 u8 8) u72 72),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u107 Z2275 107),Z5767,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2996 u90 90),(R (R Z7259 u74 74) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3246,(R Z7536 u94 94),(R u65 Z32 65)⟩,⟨(R u70 Z1131 70),Z4276,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1781,Z5041,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6368 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3519,Z7695,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1311 26),Z4637,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u70 Z1982 70),Z5307,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2719 113),Z6735,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3764,(R Z7822 u64 64),(R Z747 u16 16)⟩,⟨(R u26 Z1425 26),(R (R Z4805 u8 8) u72 72),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2177,(R Z5580 u87 87),Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7120,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z1003,(R (R Z4007 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1585,(R (R Z4890 u8 8) u72 72),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z5807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3037 107),(R Z7402 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3308,(R Z7598 u94 94),(R u1 Z89 1)⟩,⟨Z1159,(R Z4410 u87 87),Z1159,Z1159⟩,⟨Z1853,(R Z5208 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6476,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3589,(R Z7738 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),Z4728,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2029,Z5372,Z2029,Z2029⟩,⟨Z2770,(R Z6797 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z3818,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1457,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1457,Z1457⟩,⟨(R u107 Z2226 107),Z5690,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R Z7172 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z1025,(R (R Z4031 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1619 u87 87),Z4932,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,Z5863,Z2435,Z2435⟩,⟨Z3087,Z7430,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R Z7643 u94 94),Z139⟩,⟨Z1208,Z4524,Z1208,Z1208⟩,⟨Z1879,Z5253,Z1879,Z1879⟩,⟨Z2659,(R Z6570 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u43 Z531 43),Z3635,(R Z7770 u94 94),(R u43 Z531 43)⟩,⟨Z1388,(R (R Z4768 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2055,Z5483,Z2055,Z2055⟩,⟨Z2807,(R Z6847 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R Z931 u90 90),Z3873,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1503,(R (R Z4853 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z5724,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R Z7218 u74 74) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1041,Z4078,Z1041,Z1041⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4970 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6160,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3105,(R Z7455 u94 94),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z7507,(R u65 Z20 65)⟩,⟨Z1100,Z4208,Z1100,Z1100⟩,⟨Z1754,Z5016,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6312,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3467,Z7673,(R Z192 u72 72)⟩,⟨Z1280,Z4580,Z1280,Z1280⟩,⟨Z1943,Z5282,Z1943,Z1943⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z599,Z3719,(R (R Z7790 u64 64) u94 94),Z599⟩,⟨Z1413,(R (R Z4791 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2100 u72 72),(R Z5551 u87 87),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7078,Z2841,Z2841⟩⟩,⟨⟨Z991,(R (R Z3987 u8 8) u72 72),Z991,Z991⟩,⟨Z1573,(R (R Z4876 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z5773,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3258,(R Z7569 u94 94),(R u1 Z38 1)⟩,⟨(R u70 Z1140 70),Z4340,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1815 107),Z5046,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z6404,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3536,(R Z7701 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1315 26),Z4674,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z1996,(R Z5328 u87 87),Z1996,Z1996⟩,⟨Z2731,(R (R Z6755 u74 74) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z755 80),Z3773,Z7833,(R u80 Z755 80)⟩,⟨(R u26 Z1429 26),(R (R Z4809 u8 8) u72 72),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R (R Z2203 u74 74) u110 110),Z5658,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2870,(R Z7137 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z1007,(R (R Z4012 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1589,(R (R Z4895 u8 8) u72 72),Z1589,Z1589⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5823,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u107 Z3045 107),Z7412,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3313 u126 126),(R Z7602 u94 94),(R u1 Z100 1)⟩,⟨Z1163,Z4474,Z1163,Z1163⟩,⟨Z1859,(R Z5224 u87 87),Z1859,Z1859⟩,⟨Z2626,Z6488,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3596,Z7743,Z406⟩,⟨Z1362,(R (R (R Z4737 u8 8) u72 72) u87 87),Z1362,Z1362⟩,⟨Z2038,Z5399,Z2038,Z2038⟩,⟨Z2779,Z6812,Z2779,Z2779⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3829,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1461 u90 90),(R (R Z4840 u8 8) u72 72),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2230 107),Z5697,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,(R Z7191 u74 74),Z2886,Z2886⟩⟩,⟨⟨Z1029,(R (R Z4037 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1623 u87 87),Z4940,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5984,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3093,Z7437,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z161,Z3359,Z7648,Z161⟩,⟨Z1216,Z4534,Z1216,Z1216⟩,⟨Z1883,Z5259,Z1883,Z1883⟩,⟨Z2663,(R Z6580 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u107 Z548 107),Z3654,(R Z7774 u94 94),(R u107 Z548 107)⟩,⟨Z1392,(R (R Z4773 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2063,(R Z5521 u87 87),Z2063,Z2063⟩,⟨Z2811,(R Z6852 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z936,Z3878,Z936,Z936⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z4858 u8 8) u72 72),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u43 Z2247 43),Z5738,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7234 u74 74),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z1064,Z4092,Z1064,Z1064⟩,⟨(R u80 Z1659 80),(R Z4976 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2511 113),(R Z6182 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7459 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R Z7522 u94 94),(R u65 Z24 65)⟩,⟨Z1108,Z4234,Z1108,Z1108⟩,⟨Z1769,Z5023,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z6332,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3495,Z7679,(R u1 Z211 1)⟩,⟨(R Z1301 u90 90),Z4600,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1964,Z5291,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6682,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z611,Z3737,(R Z7794 u94 94),Z611⟩,⟨(R u26 Z1417 26),(R (R Z4795 u8 8) u72 72),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5556 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z7094 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z995,(R (R (R Z3994 u8 8) u72 72) u87 87),Z995,Z995⟩,⟨Z1577,(R (R Z4880 u8 8) u72 72),Z1577,Z1577⟩,⟨(R u45 Z2309 45),Z5780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R Z7288 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,(R Z7577 u64 64),(R u1 Z45 1)⟩,⟨Z1151,(R Z4378 u87 87),Z1151,Z1151⟩,⟨(R u107 Z1828 107),Z5053,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6416 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3551,Z7708,Z320⟩,⟨(R u26 Z1319 26),Z4684,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2018,(R Z5336 u87 87),Z2018,Z2018⟩,⟨(R u62 Z2749 62),Z6781,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3795,(R Z7839 u64 64),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1433,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1433,Z1433⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z7141 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z1017,(R (R Z4019 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1598,(R (R Z4902 u8 8) u72 72),Z1598,Z1598⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5831,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3073 u64 64),Z7417,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7619,(R u65 Z116 65)⟩,⟨Z1167,Z4484,Z1167,Z1167⟩,⟨Z1867,(R Z5229 u87 87),Z1867,Z1867⟩,⟨Z2645,Z6526,Z2645,Z2645⟩⟩,⟨⟨Z463,Z3615,Z7755,Z463⟩,⟨Z1371,(R (R Z4742 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2046,Z5414,Z2046,Z2046⟩,⟨(R Z2784 u126 126),Z6823,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1465 u90 90),(R (R Z4844 u8 8) u72 72),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2235 107),Z5709,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2890,(R Z7197 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z1033,(R (R Z4045 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1627,Z4944,Z1627,Z1627⟩,⟨(R u80 Z2481 80),(R Z6102 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3097,(R Z7444 u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3388,(R Z7653 u94 94),(R Z166 u8 8)⟩,⟨(R Z1226 u8 8),Z4541,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1887,Z5263,Z1887,Z1887⟩,⟨Z2667,(R Z6590 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z557 107),Z3680,(R Z7778 u94 94),(R u107 Z557 107)⟩,⟨Z1397,(R (R Z4777 u8 8) u72 72),Z1397,Z1397⟩,⟨Z2077,(R Z5531 u87 87),Z2077,Z2077⟩,⟨Z2818,(R Z6862 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z959,Z3882,Z959,Z959⟩,⟨(R Z1518 u77 77),(R (R Z4862 u8 8) u72 72),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u43 Z2251 43),Z5754,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u26 Z2962 26),(R Z7245 u74 74),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1076,Z4100,Z1076,Z1076⟩,⟨Z1669,Z4996,Z1669,Z1669⟩,⟨(R u113 Z2515 113),(R (R Z6198 u74 74) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3145 109),Z7475,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3239,(R Z7532 u94 94),(R u65 Z28 65)⟩,⟨(R u70 Z1124 70),Z4242,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1775,Z5031,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z6348 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3501,(R Z7687 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1306,Z4611,Z1306,Z1306⟩,⟨Z1970,Z5302,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z6700 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3760,(R Z7811 u64 64),(R u45 Z634 45)⟩,⟨Z1421,(R (R Z4801 u8 8) u72 72),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5566 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7109 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z999,(R (R Z4002 u8 8) u72 72),Z999,Z999⟩,⟨Z1581,(R (R Z4885 u8 8) u72 72),Z1581,Z1581⟩,⟨(R u109 Z2319 109),Z5792,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z7398,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3298,(R Z7588 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1155,(R Z4387 u87 87),Z1155,Z1155⟩,⟨Z1840,Z5197,Z1840,Z1840⟩,⟨(R u113 Z2603 113),(R Z6458 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3574,(R Z7733 u94 94),(R Z325 u8 8)⟩,⟨(R u26 Z1323 26),Z4698,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2023,Z5358,Z2023,Z2023⟩,⟨(R u62 Z2754 62),Z6788,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u80 Z813 80),Z3811,(R Z7848 u64 64),(R u80 Z813 80)⟩,⟨Z1447,(R (R (R Z4819 u8 8) u72 72) u87 87),Z1447,Z1447⟩,⟨(R u43 Z2222 43),Z5675,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z7149,Z2878,Z2878⟩⟩,⟨⟨Z1021,(R (R Z4024 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1610,Z4927,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3078 u64 64),(R Z7422 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R Z7629 u64 64),(R u65 Z126 65)⟩,⟨Z1202,Z4510,Z1202,Z1202⟩,⟨Z1875,Z5247,Z1875,Z1875⟩,⟨Z2651,Z6542,Z2651,Z2651⟩⟩,⟨⟨(R u26 Z475 26),Z3619,Z7764,(R u26 Z475 26)⟩,⟨Z1382,(R (R Z4746 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2050,(R Z5425 u87 87),Z2050,Z2050⟩,⟨Z2795,(R Z6830 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z906,Z3861,Z906,Z906⟩,⟨Z1471,(R (R Z4849 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z5719,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R (R Z7201 u64 64) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1037,Z4054,Z1037,Z1037⟩,⟨(R Z1647 u64 64),Z4960,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2495 49),(R Z6134 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3101,Z7451,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z177,Z3434,(R Z7657 u94 94),Z177⟩,⟨Z1242,Z4550,Z1242,Z1242⟩,⟨(R u45 Z1892 45),Z5269,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R (R Z6597 u64 64) u94 94),Z2671,Z2671⟩⟩,⟨⟨Z579,Z3694,(R Z7782 u94 94),Z579⟩,⟨Z1403,(R (R Z4781 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2083,(R Z5537 u87 87),Z2083,Z2083⟩,⟨Z2830,Z6872,Z2830,Z2830⟩⟩,⟨⟨Z982,Z3886,Z982,Z982⟩,⟨(R u26 Z1524 26),(R (R Z4867 u8 8) u72 72),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2271 107),Z5760,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2986,(R Z7253 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R Z1090 u87 87),Z4108,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5001,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6230 u64 64) u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3153 u126 126),Z7484,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u62 Z3181 62) u64 64),Z7502,(R u1 Z9 1)⟩,⟨Z1096,Z4192,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5009,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6302,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3463,(R Z7666 u64 64),(R Z189 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),Z4572,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 Z1930 109),Z5279,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,Z6616,Z2676,Z2676⟩⟩,⟨⟨(R Z591 u16 16),Z3713,(R Z7787 u94 94),(R Z591 u16 16)⟩,⟨Z1410,(R (R Z4788 u8 8) u72 72),Z1410,Z1410⟩,⟨(R Z2097 u72 72),(R Z5547 u87 87),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2838 u87 87),Z7069,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z3982 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u62 Z1534 62),(R (R Z4872 u8 8) u72 72),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2276 107),Z5768,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7261 u74 74) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3250,(R (R Z7538 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u70 Z1133 70),Z4280,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1782,Z5042,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3521,(R Z7696 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1312 26),Z4639,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u70 Z1985 70),Z5309,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2720 113),(R Z6739 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z748 u16 16),Z3765,Z7825,(R Z748 u16 16)⟩,⟨(R u26 Z1426 26),(R (R Z4806 u8 8) u72 72),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2178,(R Z5585 u87 87),Z2178,Z2178⟩,⟨Z2867,(R Z7128 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z1004,(R (R Z4008 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1586,(R (R Z4891 u8 8) u72 72),Z1586,Z1586⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5808,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u107 Z3041 107),Z7406,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3310,(R Z7599 u94 94),(R u1 Z90 1)⟩,⟨Z1160,(R Z4418 u87 87),Z1160,Z1160⟩,⟨Z1856,Z5211,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3591,(R Z7739 u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1330 26),(R (R Z4734 u8 8) u72 72),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2032,Z5379,Z2032,Z2032⟩,⟨Z2772,Z6800,Z2772,Z2772⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3820,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1458,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1458,Z1458⟩,⟨(R u107 Z2227 107),Z5692,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R Z7188 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z1026,(R (R Z4032 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1620 u87 87),Z4933,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2456 u64 64),Z5865,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3089,(R Z7433 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z141,Z3352,Z7644,Z141⟩,⟨Z1210,Z4526,Z1210,Z1210⟩,⟨Z1880,Z5255,Z1880,Z1880⟩,⟨Z2660,(R Z6572 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z542 107),Z3639,(R Z7771 u94 94),(R u107 Z542 107)⟩,⟨Z1389,(R (R Z4769 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2057,Z5491,Z2057,Z2057⟩,⟨Z2808,(R Z6849 u94 94),Z2808,Z2808⟩⟩,⟨⟨Z932,Z3874,Z932,Z932⟩,⟨Z1505,(R (R Z4854 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u43 Z2244 43),Z5727,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z7223 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z1042,Z4086,Z1042,Z1042⟩,⟨Z1656,(R Z4971 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2508 113),(R Z6166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7456 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3229,(R Z7511 u64 64),(R u65 Z21 65)⟩,⟨Z1102,Z4210,Z1102,Z1102⟩,⟨Z1755,Z5018,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6314 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3488,Z7674,(R Z193 u72 72)⟩,⟨Z1292,Z4586,Z1292,Z1292⟩,⟨Z1944,Z5284,Z1944,Z1944⟩,⟨Z2680,(R Z6672 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u80 Z608 80),Z3722,(R Z7791 u94 94),(R u80 Z608 80)⟩,⟨(R u26 Z1414 26),(R (R Z4792 u8 8) u72 72),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2101 u72 72),(R Z5553 u87 87),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,(R Z7081 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z992,(R (R Z3990 u8 8) u72 72),Z992,Z992⟩,⟨Z1574,(R (R Z4877 u8 8) u72 72),Z1574,Z1574⟩,⟨(R u45 Z2300 45),Z5774,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),(R (R Z7271 u64 64) u74 74),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3260,Z7570,(R u1 Z39 1)⟩,⟨(R Z1143 u94 94),Z4356,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1818 107),Z5047,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3545,(R Z7702 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1316 26),Z4676,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2006,(R Z5332 u87 87),Z2006,Z2006⟩,⟨Z2734,(R Z6758 u74 74),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z756 80),Z3774,Z7834,(R u80 Z756 80)⟩,⟨Z1430,(R (R Z4810 u8 8) u72 72),Z1430,Z1430⟩,⟨(R (R Z2204 u74 74) u110 110),Z5665,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2871,(R Z7138 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z1008,(R (R Z4013 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1590,(R (R Z4897 u8 8) u72 72),Z1590,Z1590⟩,⟨(R u45 Z2334 45),Z5825,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,Z7413,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3314 u126 126),(R Z7603 u94 94),(R u1 Z102 1)⟩,⟨Z1164,Z4477,Z1164,Z1164⟩,⟨Z1862,(R Z5225 u87 87),Z1862,Z1862⟩,⟨Z2628,(R Z6490 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3609,Z7744,(R u65 Z446 65)⟩,⟨Z1365,(R (R Z4739 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2041,Z5402,Z2041,Z2041⟩,⟨(R Z2781 u126 126),Z6814,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3830,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1462 u90 90),(R (R Z4841 u8 8) u72 72),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2232 107),Z5699,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,(R Z7192 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z1030,(R (R Z4038 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1624 u87 87),Z4941,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5992,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3094,Z7439,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3382,Z7650,(R Z162 u8 8)⟩,⟨Z1219,Z4536,Z1219,Z1219⟩,⟨Z1884,Z5260,Z1884,Z1884⟩,⟨Z2664,(R Z6582 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z551 107),Z3656,(R (R Z7775 u64 64) u94 94),(R u107 Z551 107)⟩,⟨Z1393,(R (R Z4774 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2066,(R Z5522 u87 87),Z2066,Z2066⟩,⟨Z2812,(R Z6853 u94 94),Z2812,Z2812⟩⟩,⟨⟨Z941,Z3879,Z941,Z941⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R Z4859 u8 8) u72 72),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u43 Z2248 43),Z5743,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u62 Z2958 62),(R Z7236 u74 74),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z1065,Z4097,Z1065,Z1065⟩,⟨Z1660,(R Z4978 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2512 113),(R Z6186 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3117 45),(R (R Z7460 u64 64) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3236 u64 64),Z7526,(R u65 Z25 65)⟩,⟨Z1110,Z4236,Z1110,Z1110⟩,⟨Z1771,Z5024,Z1771,Z1771⟩,⟨(R u113 Z2549 113),Z6334,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,Z7682,(R u1 Z213 1)⟩,⟨(R Z1302 u90 90),Z4604,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1965 u6 6),Z5298,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2694 49),Z6694,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z615 u74 74),Z3756,(R (R Z7795 u64 64) u94 94),(R Z615 u74 74)⟩,⟨Z1418,(R (R Z4796 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5558 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7098 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z996,(R (R (R Z3995 u8 8) u72 72) u87 87),Z996,Z996⟩,⟨Z1578,(R (R Z4882 u8 8) u72 72),Z1578,Z1578⟩,⟨(R u45 Z2310 45),Z5782,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3015 43),(R (R Z7289 u64 64) u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3295,(R Z7579 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1152,(R Z4382 u87 87),Z1152,Z1152⟩,⟨(R u107 Z1830 107),Z5055,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3553,(R Z7711 u64 64),(R Z321 u8 8)⟩,⟨(R u26 Z1320 26),Z4690,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2020,(R Z5337 u87 87),Z2020,Z2020⟩,⟨Z2750,Z6782,Z2750,Z2750⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3799,(R Z7842 u64 64),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1444,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1444,Z1444⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2875,(R Z7142 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z1018,(R (R Z4020 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1599,(R Z4923 u87 87),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5840,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3074 u64 64),Z7418,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,Z7623,(R u65 Z117 65)⟩,⟨Z1168,Z4492,Z1168,Z1168⟩,⟨Z1869,(R Z5230 u87 87),Z1869,Z1869⟩,⟨Z2646,(R Z6534 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u26 Z469 26),Z3616,(R Z7758 u64 64),(R u26 Z469 26)⟩,⟨Z1374,(R (R Z4743 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2047,(R Z5421 u87 87),Z2047,Z2047⟩,⟨(R Z2785 u126 126),Z6824,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u26 Z894 26),Z3858,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1466,(R (R Z4845 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z5711,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2891,(R Z7198 u74 74),Z2891,Z2891⟩⟩,⟨⟨Z1034,(R (R Z4046 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1630,Z4946,Z1630,Z1630⟩,⟨(R Z2482 u110 110),Z6110,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3098,Z7447,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3390,(R Z7654 u94 94),(R Z167 u8 8)⟩,⟨(R Z1227 u8 8),Z4542,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1888,Z5265,Z1888,Z1888⟩,⟨Z2668,(R Z6592 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u107 Z558 107),Z3683,(R Z7779 u94 94),(R u107 Z558 107)⟩,⟨Z1398,(R (R Z4778 u8 8) u72 72),Z1398,Z1398⟩,⟨Z2078,(R Z5532 u87 87),Z2078,Z2078⟩,⟨Z2819,Z6867,Z2819,Z2819⟩⟩,⟨⟨Z960,Z3883,Z960,Z960⟩,⟨(R u26 Z1520 26),(R (R Z4863 u8 8) u72 72),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2252 43),Z5755,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7246 u74 74),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z1077,Z4102,Z1077,Z1077⟩,⟨(R u80 Z1670 80),Z4997,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2516 113),(R (R Z6200 u74 74) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3147 109),(R Z7478 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3241,(R Z7533 u94 94),(R u65 Z29 65)⟩,⟨Z1125,Z4250,Z1125,Z1125⟩,⟨Z1778,Z5033,Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z6356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R Z7688 u94 94),(R u65 Z232 65)⟩,⟨(R u26 Z1308 26),Z4612,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u70 Z1973 70),Z5303,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2713 113),(R Z6706 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z724,Z3761,(R Z7814 u64 64),Z724⟩,⟨Z1422,(R (R Z4802 u8 8) u72 72),Z1422,Z1422⟩,⟨Z2155,(R Z5572 u87 87),Z2155,Z2155⟩,⟨Z2859,Z7110,Z2859,Z2859⟩⟩,⟨⟨Z1000,(R (R Z4003 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1582,(R (R Z4886 u8 8) u72 72),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z5793,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),Z7399,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3299,Z7593,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1156,(R Z4400 u87 87),Z1156,Z1156⟩,⟨Z1849,Z5203,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z6460 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3575,(R Z7735 u94 94),Z341⟩,⟨(R u26 Z1324 26),Z4708,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2025,Z5360,Z2025,Z2025⟩,⟨Z2757,Z6789,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3813,(R Z7851 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1448,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1448,Z1448⟩,⟨(R u43 Z2223 43),Z5679,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,Z7150,Z2879,Z2879⟩⟩,⟨⟨Z1022,(R (R Z4026 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1611,Z4928,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5857,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3079,Z7424,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3327,(R Z7632 u64 64),(R u65 Z127 65)⟩,⟨Z1203,Z4518,Z1203,Z1203⟩,⟨Z1876,Z5248,Z1876,Z1876⟩,⟨Z2652,Z6552,Z2652,Z2652⟩⟩,⟨⟨Z512,Z3620,(R Z7765 u64 64),Z512⟩,⟨Z1383,(R (R Z4747 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2051,(R Z5427 u87 87),Z2051,Z2051⟩,⟨Z2796,Z6833,Z2796,Z2796⟩⟩,⟨⟨Z921,Z3863,Z921,Z921⟩,⟨Z1477,(R (R Z4850 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z5720,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z7204 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1038,Z4056,Z1038,Z1038⟩,⟨(R (R Z1648 u16 16) u64 64),Z4961,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6136 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3102,(R Z7452 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z181,Z3437,(R Z7658 u94 94),Z181⟩,⟨Z1245,Z4556,Z1245,Z1245⟩,⟨(R u45 Z1899 45),Z5271,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2672,(R (R Z6598 u64 64) u94 94),Z2672,Z2672⟩⟩,⟨⟨(R Z586 u16 16),Z3707,(R Z7783 u94 94),(R Z586 u16 16)⟩,⟨Z1404,(R (R Z4783 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2086,(R Z5538 u87 87),Z2086,Z2086⟩,⟨Z2834,(R Z6873 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z3895 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z4868 u8 8) u72 72),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u107 Z2272 107),Z5763,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2993 u126 126),(R Z7255 u74 74),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z1091 u87 87),Z4110,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5002,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u62 Z3163 62),(R Z7485 u64 64),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41653 ok41653)
