import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31792 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214393) (lf 32791128120) (lf 3589)) (node (lf 23532490375) (lf 28476215312) (lf 23532490375) (lf 23532490375)) (node (lf 8740691487) (lf 12529512246312) (lf 8740691487) (lf 8740691487)) (node (lf 17074802255) (lf 15971283161130) (lf 17074802255) (lf 17074802255))) (node (node (lf 9808654857) (lf 25812566044) (lf 31703724080) (lf 9808654857)) (node (lf 8199099917) (lf 6415945641256984) (lf 8199099917) (lf 8199099917)) (node (lf 11547632701049924) (lf 8951422158153772) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 16271069753) (lf 21510512648) (lf 16271069753) (lf 16271069753))) (node (node (lf 18693983049736) (lf 13218584756278) (lf 18693983049736) (lf 18693983049736)) (node (lf 8737018385) (lf 23105919004) (lf 8737018385) (lf 8737018385)) (node (lf 47699) (lf 17479207787574) (lf 47699) (lf 47699)) (node (lf 220433) (lf 6625950753114124) (lf 220433) (lf 220433))) (node (node (lf 7616019) (lf 33317468176) (lf 7616019) (lf 7616019)) (node (lf 8470160935) (lf 7470927861274654) (lf 8470160935) (lf 8470160935)) (node (lf 30722597) (lf 28356669452) (lf 30722597) (lf 30722597)) (node (lf 209815) (lf 12940775290900) (lf 209815) (lf 209815)))) (node (node (node (lf 75403) (lf 26212315152) (lf 8315216164049956) (lf 75403)) (node (lf 14103629349) (lf 12389920552984) (lf 14103629349) (lf 14103629349)) (node (lf 34276212383) (lf 17477328738344) (lf 34276212383) (lf 34276212383)) (node (lf 62511336) (lf 16795918985266) (lf 62511336) (lf 62511336))) (node (node (lf 11278859) (lf 13423424854046) (lf 13494268229688) (lf 11278859)) (node (lf 31859235499) (lf 13214560583704) (lf 31859235499) (lf 31859235499)) (node (lf 11759152057322510) (lf 23374368814) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 128755) (lf 11700577260552) (lf 128755) (lf 128755))) (node (node (lf 11422415381) (lf 17068653080640) (lf 11422415381) (lf 11422415381)) (node (lf 48064147) (lf 24179140636) (lf 48064147) (lf 48064147)) (node (lf 104091) (lf 8740318608402496) (lf 104091) (lf 104091)) (node (lf 213279) (lf 18805186572) (lf 213279) (lf 213279))) (node (node (lf 10069194215795726) (lf 13216704909328) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16257413687) (lf 8949221255833630) (lf 16257413687) (lf 16257413687)) (node (lf 62771943) (lf 28361959444) (lf 62771943) (lf 62771943)) (node (lf 221513) (lf 16787446980628) (lf 221513) (lf 221513)))) (node (node (node (lf 18106885) (lf 33337176080) (lf 8175715625236516) (lf 18106885)) (node (lf 14107824649) (lf 10878098881560) (lf 14107824649) (lf 14107824649)) (node (lf 17071665) (lf 12392610162732) (lf 17071665) (lf 17071665)) (node (lf 33484564181) (lf 15971289976900) (lf 33484564181) (lf 33484564181))) (node (node (lf 10342375949) (lf 13423427475496) (lf 10342375949) (lf 10342375949)) (node (lf 6589009423) (lf 8740313239693336) (lf 6589009423) (lf 6589009423)) (node (lf 8600134121530564) (lf 13218318680116) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6885977045520137278) (lf 9776968768524) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14592728181380) (lf 28496930894) (lf 14592728181380) (lf 14592728181380)) (node (lf 15719494197) (lf 17480549957660) (lf 15719494197) (lf 15719494197)) (node (lf 57782432) (lf 17483234322508) (lf 57782432) (lf 57782432)) (node (lf 199979) (lf 8597924872222732) (lf 199979) (lf 199979))) (node (node (lf 18979) (lf 12392873352208) (lf 18979) (lf 18979)) (node (lf 50166451) (lf 14589757526046) (lf 50166451) (lf 50166451)) (node (lf 65393383) (lf 55394352) (lf 65393383) (lf 65393383)) (node (lf 221525) (lf 11704364717092) (lf 221525) (lf 221525)))) (node (node (node (lf 39654023) (lf 26212342808) (lf 13079533871146) (lf 39654023)) (node (lf 45963947) (lf 6415395885439000) (lf 45963947) (lf 45963947)) (node (lf 100933) (lf 7472304129867820) (lf 100933) (lf 100933)) (node (lf 33353271) (lf 9638995040264) (lf 33353271) (lf 33353271))) (node (node (lf 6316368399) (lf 17065558470700) (lf 6316368399) (lf 6316368399)) (node (lf 32128196267) (lf 11979749609500) (lf 32128196267) (lf 32128196267)) (node (lf 126675) (lf 8951423231895604) (lf 126675) (lf 126675)) (node (lf 220075) (lf 8595176093132812) (lf 220075) (lf 220075))) (node (node (lf 7656975881) (lf 20421029904) (lf 7656975881) (lf 7656975881)) (node (lf 25414683285) (lf 6063278089326622) (lf 25414683285) (lf 25414683285)) (node (lf 124647) (lf 28355616776) (lf 124647) (lf 124647)) (node (lf 208179) (lf 6626363338413070) (lf 208179) (lf 208179))) (node (node (lf 30781297317) (lf 17478939338768) (lf 30781297317) (lf 30781297317)) (node (lf 17070645) (lf 6767241756432424) (lf 17070645) (lf 17070645)) (node (lf 65920747) (lf 28363481126) (lf 65920747) (lf 65920747)) (node (lf 201065) (lf 16378094476330) (lf 201065) (lf 201065))))) (node (node (node (node (lf 9739) (lf 211325) (lf 16381584137284) (lf 9739)) (node (lf 31048683143) (lf 33317492752) (lf 31048683143) (lf 31048683143)) (node (lf 17062194735) (lf 8949360036965416) (lf 17062194735) (lf 17062194735)) (node (lf 66969323) (lf 28366627888) (lf 66969323) (lf 66969323))) (node (node (lf 4758337233298133508) (lf 42768412) (lf 16792815695920) (lf 4758337233298133508)) (node (lf 6588484109) (lf 12389927381016) (lf 6588484109) (lf 6588484109)) (node (lf 20748875) (lf 12392879646766) (lf 20748875) (lf 20748875)) (node (lf 33485089513) (lf 15964429144072) (lf 33485089513) (lf 33485089513))) (node (node (lf 18698144585736) (lf 14592999467062) (lf 18698144585736) (lf 18698144585736)) (node (lf 10700453750263824) (lf 12392873352220) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 42571) (lf 25789763648) (lf 42571) (lf 42571)) (node (lf 211225) (lf 5992769489751052) (lf 211225) (lf 211225))) (node (node (lf 81563) (lf 12390725860368) (lf 81563) (lf 81563)) (node (lf 13081309170838) (lf 6767377853209630) (lf 13081309170838) (lf 13081309170838)) (node (lf 61196997) (lf 16795909023756) (lf 61196997) (lf 61196997)) (node (lf 219457) (lf 16789066016788) (lf 219457) (lf 219457)))) (node (node (node (lf 99987) (lf 26213891088) (lf 13078728564772) (lf 99987)) (node (lf 7661178377) (lf 20421031960) (lf 7661178377) (lf 7661178377)) (node (lf 50159263) (lf 8951421621282856) (lf 50159263) (lf 50159263)) (node (lf 65923827) (lf 31193878584) (lf 65923827) (lf 65923827))) (node (node (lf 40704651) (lf 13426109218846) (lf 8316593774820412) (lf 40704651)) (node (lf 31859235469) (lf 8950045084254232) (lf 31859235469) (lf 31859235469)) (node (lf 109267) (lf 14591905012782) (lf 109267) (lf 109267)) (node (lf 60013) (lf 13487288901640) (lf 60013) (lf 60013))) (node (node (lf 4974933053049678340) (lf 42769480) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8202250803) (lf 17478939338780) (lf 8202250803) (lf 8202250803)) (node (lf 24422989) (lf 28476217416) (lf 24422989) (lf 24422989)) (node (lf 220447) (lf 15961736372236) (lf 220447) (lf 220447))) (node (node (lf 5155429569463331854) (lf 17065010286608) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8739121705) (lf 12528171641886) (lf 8739121705) (lf 8739121705)) (node (lf 62770887) (lf 28358762516) (lf 62770887) (lf 62770887)) (node (lf 216397) (lf 12939141607444) (lf 216397) (lf 216397)))) (node (node (node (lf 51712645) (lf 34142485520) (lf 8389845516341284) (lf 51712645)) (node (lf 31317117577) (lf 6063277284020248) (lf 31317117577) (lf 31317117577)) (node (lf 17068593) (lf 8738116900775980) (lf 17068593) (lf 17068593)) (node (lf 33484556981) (lf 16248990390376) (lf 33484556981) (lf 33484556981))) (node (node (lf 4829408839209325572) (lf 11980317154348) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14911036943) (lf 11840967949340) (lf 14911036943) (lf 14911036943)) (node (lf 8600133718083732) (lf 8950048842350644) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34290130110) (lf 6694807669316620) (lf 34290130110) (lf 34290130110))) (node (node (lf 14433815) (lf 17483252431956) (lf 14433815) (lf 14433815)) (node (lf 8201194005) (lf 33317490716) (lf 8201194005) (lf 8201194005)) (node (lf 54887) (lf 17488066179150) (lf 54887) (lf 54887)) (node (lf 208171) (lf 6624851509913614) (lf 208171) (lf 208171))) (node (node (lf 84643) (lf 23373831184) (lf 84643) (lf 84643)) (node (lf 65895083) (lf 14589757528094) (lf 65895083) (lf 65895083)) (node (lf 61196969) (lf 14522132745252) (lf 61196969) (lf 61196969)) (node (lf 221527) (lf 12941315307556) (lf 221527) (lf 221527)))) (node (node (node (lf 43851399) (lf 17480959458328) (lf 16378081337386) (lf 43851399)) (node (lf 61692587) (lf 11840171563032) (lf 61692587) (lf 61692587)) (node (lf 5840189336398889988) (lf 23105933356) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65400551) (lf 8313150821636104) (lf 65400551) (lf 65400551))) (node (node (lf 23529856651) (lf 13424771230766) (lf 23529856651) (lf 23529856651)) (node (lf 32123997839) (lf 22567473180) (lf 32123997839) (lf 32123997839)) (node (lf 23374409) (lf 13218587639862) (lf 23374409) (lf 23374409)) (node (lf 201993) (lf 21511561228) (lf 201993) (lf 201993))) (node (node (lf 9857679021583380) (lf 17475181228048) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 12943601780884) (lf 11566097387550) (lf 12943601780884) (lf 12943601780884)) (node (lf 120515) (lf 14525078206472) (lf 120515) (lf 120515)) (node (lf 210231) (lf 13075775778830) (lf 210231) (lf 210231))) (node (node (lf 30783396517) (lf 24448101392) (lf 30783396517) (lf 30783396517)) (node (lf 16017965) (lf 7470929203451944) (lf 16017965) (lf 16017965)) (node (lf 61707947) (lf 14525354507302) (lf 61707947) (lf 61707947)) (node (lf 209257) (lf 25274906672) (lf 209257) (lf 209257))))) (node (node (node (node (lf 71301) (lf 217469) (lf 11429459545124) (lf 71301)) (node (lf 8104935923207842) (lf 34124373008) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 50691759) (lf 7472303592996904) (lf 50691759) (lf 50691759)) (node (lf 66969263) (lf 31999188016) (lf 66969263) (lf 66969263))) (node (node (lf 20437077124) (lf 28505319452) (lf 16791473516594) (lf 20437077124)) (node (lf 14642600461) (lf 6767926803721240) (lf 14642600461) (lf 14642600461)) (node (lf 11688645605233732) (lf 6767929756511278) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 17144231350488) (lf 11288260397064) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 47000211) (lf 26222825536) (lf 47000211) (lf 47000211)) (node (lf 10774259140945442) (lf 23373831196) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 63003) (lf 17480549961792) (lf 63003) (lf 63003)) (node (lf 220441) (lf 11701116228620) (lf 220441) (lf 220441))) (node (node (lf 8194894349) (lf 21226339344) (lf 8194894349) (lf 8194894349)) (node (lf 16930540702870) (lf 8737702704864286) (lf 16930540702870) (lf 16930540702870)) (node (lf 62245541) (lf 14522663851022) (lf 62245541) (lf 62245541)) (node (lf 202053) (lf 8596276678510612) (lf 202053) (lf 202053)))) (node (node (node (lf 5509637) (lf 26218093584) (lf 16377276031012) (lf 5509637)) (node (lf 6587435529) (lf 17475181230104) (lf 6587435529) (lf 6587435529)) (node (lf 34275684015) (lf 11980293299244) (lf 34275684015) (lf 34275684015)) (node (lf 125557) (lf 32804497464) (lf 125557) (lf 125557))) (node (node (lf 44899979) (lf 26213914654) (lf 8601229849581628) (lf 44899979)) (node (lf 16243074880652) (lf 17475181252632) (lf 16243074880652) (lf 16243074880652)) (node (lf 109141) (lf 8953896327770158) (lf 109141) (lf 109141)) (node (lf 30726717) (lf 15961199505416) (lf 30726717) (lf 30726717))) (node (node (lf 28628560517) (lf 34142485576) (lf 28628560517) (lf 28628560517)) (node (lf 8201201189) (lf 14592978742300) (lf 8201201189) (lf 8201201189)) (node (lf 24418845) (lf 34124373064) (lf 24418845) (lf 24418845)) (node (lf 204069) (lf 6626912825795596) (lf 204069) (lf 204069))) (node (node (lf 13078217176206) (lf 12530044393488) (lf 13078217176206) (lf 13078217176206)) (node (lf 16255314457) (lf 13215364841502) (lf 16255314457) (lf 16255314457)) (node (lf 8671741968485542) (lf 14525349788692) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 215375) (lf 8316450967156756) (lf 215375) (lf 215375)))) (node (node (node (lf 43330181) (lf 13421544225816) (lf 16240104988710) (lf 43330181)) (node (lf 31182900360) (lf 6766964731039768) (lf 31182900360) (lf 31182900360)) (node (lf 50691260) (lf 12530050165804) (lf 50691260) (lf 50691260)) (node (lf 17075377129652) (lf 16799283079276) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 37033092) (lf 23128215596) (lf 37033092) (lf 37033092)) (node (lf 8468057615) (lf 13215362726940) (lf 8468057615) (lf 8468057615)) (node (lf 42567) (lf 17478939349044) (lf 42567) (lf 42567)) (node (lf 62017) (lf 11015017211916) (lf 62017) (lf 62017))) (node (node (lf 48050839) (lf 10878086295568) (lf 48050839) (lf 48050839)) (node (lf 5552520258781471764) (lf 33317492764) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 58947) (lf 14518635730952) (lf 58947) (lf 58947)) (node (lf 203057) (lf 12940773718030) (lf 203057) (lf 203057))) (node (node (lf 84517) (lf 17478134029328) (lf 84517) (lf 84517)) (node (lf 13081980261530) (lf 17063668128798) (lf 13081980261530) (lf 13081980261530)) (node (lf 120427) (lf 14525085546532) (lf 120427) (lf 120427)) (node (lf 207763) (lf 15965240741926) (lf 207763) (lf 207763)))) (node (node (node (lf 70153) (lf 26217568284) (lf 8316453919946794) (lf 70153)) (node (lf 88621) (lf 6345164579691544) (lf 88621) (lf 88621)) (node (lf 30653383812) (lf 23105935404) (lf 30653383812) (lf 30653383812)) (node (lf 66973415) (lf 6624438387743752) (lf 66973415) (lf 66973415))) (node (node (lf 23391442054) (lf 14591925725230) (lf 23391442054) (lf 23391442054)) (node (lf 16380782793870) (lf 17065010286620) (lf 16380782793870) (lf 16380782793870)) (node (lf 23368217) (lf 24447586358) (lf 23368217) (lf 23368217)) (node (lf 199949) (lf 13490529011724) (lf 199949) (lf 199949))) (node (node (lf 11015690987656) (lf 23365957648) (lf 11015690987656) (lf 11015690987656)) (node (lf 8597930391455892) (lf 8948396622106654) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 8530729332999330) (lf 15971274248200) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198969) (lf 6909212706765838) (lf 198969) (lf 198969))) (node (node (lf 8034429470852228) (lf 25788710928) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50690741) (lf 6767379195386920) (lf 50690741) (lf 50690741)) (node (lf 28625485) (lf 16383598976038) (lf 28625485) (lf 28625485)) (node (lf 207213) (lf 31717382192) (lf 207213) (lf 207213))))) (node (node (node (node (lf 71303) (lf 211867) (lf 6626366291203108) (lf 71303)) (node (lf 86569) (lf 10878086297624) (lf 86569) (lf 86569)) (node (lf 25954184863) (lf 17065010303016) (lf 25954184863) (lf 25954184863)) (node (lf 62773993) (lf 14526162962482) (lf 62773993) (lf 62773993))) (node (node (lf 22588494468) (lf 34142485532) (lf 8597929972496434) (lf 22588494468)) (node (lf 14645746189) (lf 7471614250740760) (lf 14645746189) (lf 14645746189)) (node (lf 11688645605230604) (lf 13217513898030) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 65147) (lf 11425699351560) (lf 65147) (lf 65147))) (node (node (lf 7121154581) (lf 26222828608) (lf 7121154581) (lf 7121154581)) (node (lf 24609384083) (lf 17478134029340) (lf 24609384083) (lf 24609384083)) (node (lf 113307) (lf 17480549963840) (lf 113307) (lf 113307)) (node (lf 217373) (lf 8174475453420556) (lf 217373) (lf 217373))) (node (node (lf 9998691925767180) (lf 17475986537488) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 7664855577) (lf 12390732163102) (lf 7664855577) (lf 7664855577)) (node (lf 118375) (lf 14525348215822) (lf 118375) (lf 118375)) (node (lf 211273) (lf 12939141603348) (lf 211273) (lf 211273)))) (node (node (node (lf 9705989) (lf 42766352) (lf 12941289091108) (lf 9705989)) (node (lf 14103628297) (lf 6344065068055576) (lf 14103628297) (lf 14103628297)) (node (lf 98881) (lf 8737704583912492) (lf 98881) (lf 98881)) (node (lf 16271059509) (lf 16246165788732) (lf 16271059509) (lf 16271059509))) (node (node (lf 7118946179815563) (lf 17068644167710) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8468586027) (lf 17475181254680) (lf 8468586027) (lf 8468586027)) (node (lf 6128138514200037396) (lf 7471618008837172) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33355327) (lf 8597924335351816) (lf 33355327) (lf 33355327))) (node (node (lf 14588969297028) (lf 33337176140) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717393957) (lf 25789759516) (lf 15717393957) (lf 15717393957)) (node (lf 65119) (lf 28476218444) (lf 65119) (lf 65119)) (node (lf 200999) (lf 6909074999375884) (lf 200999) (lf 200999))) (node (node (lf 42286745) (lf 23105918992) (lf 42286745) (lf 42286745)) (node (lf 5622748059043647512) (lf 8738939655454750) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 12673603213496360) (lf 16383594257428) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 211285) (lf 8387369467676692) (lf 211285) (lf 211285)))) (node (node (node (lf 3936775) (lf 26212339736) (lf 15965226037286) (lf 3936775)) (node (lf 10492233332577826) (lf 7470652178059288) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 35395) (lf 8949360573836332) (lf 35395) (lf 35395)) (node (lf 17075373451444) (lf 11013942417416) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 45161092) (lf 23128218668) (lf 45161092) (lf 45161092)) (node (lf 25681548967) (lf 14589757504540) (lf 25681548967) (lf 25681548967)) (node (lf 111315) (lf 17478939351092) (lf 111315) (lf 111315)) (node (lf 203659) (lf 6273007517968396) (lf 203659) (lf 203659))) (node (node (lf 48053911) (lf 12389920550928) (lf 48053911) (lf 48053911)) (node (lf 32932981427) (lf 34124373020) (lf 32932981427) (lf 32932981427)) (node (lf 124645) (lf 28361953288) (lf 124645) (lf 124645)) (node (lf 199987) (lf 6625951021549582) (lf 199987) (lf 199987))) (node (node (lf 5263726380768838660) (lf 24179140624) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17205148865690) (lf 8953894180286494) (lf 17205148865690) (lf 17205148865690)) (node (lf 62773995) (lf 16246159497252) (lf 62773995) (lf 62773995)) (node (lf 202083) (lf 12942120613930) (lf 202083) (lf 202083)))) (node (node (node (lf 9808646663) (lf 26219669532) (lf 15966836646960) (lf 9808646663)) (node (lf 14642600491) (lf 11977609993240) (lf 14642600491) (lf 14642600491)) (node (lf 30922343558) (lf 14591636577324) (lf 30922343558) (lf 30922343558)) (node (lf 127609) (lf 6906325683415048) (lf 127609) (lf 127609))) (node (node (lf 2285640201) (lf 24201960500) (lf 2285640201) (lf 2285640201)) (node (lf 6589010449) (lf 12530044393500) (lf 6589010449) (lf 6589010449)) (node (lf 56994457) (lf 17066889353270) (lf 56994457) (lf 56994457)) (node (lf 213265) (lf 16789063919628) (lf 213265) (lf 213265))) (node (node (lf 14864921996424) (lf 18888720) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664854567) (lf 6767240414255134) (lf 7664854567) (lf 7664854567)) (node (lf 27576869) (lf 9776977943564) (lf 27576869) (lf 27576869)) (node (lf 198973) (lf 11703824700436) (lf 198973) (lf 198973))) (node (node (lf 5299825684777029154) (lf 17068231524368) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25819441324) (lf 12392074864680) (lf 25819441324) (lf 25819441324)) (node (lf 62245549) (lf 28364533802) (lf 62245549) (lf 62245549)) (node (lf 218023) (lf 25274906680) (lf 218023) (lf 218023)))))) (node (node (node (node (node (lf 5637) (lf 215971) (lf 16243071440956) (lf 5637)) (node (lf 31050257063) (lf 33317490704) (lf 31050257063) (lf 31050257063)) (node (lf 17062723119) (lf 12529513294888) (lf 17062723119) (lf 17062723119)) (node (lf 17074789935) (lf 16246161070122) (lf 17074789935) (lf 17074789935))) (node (node (lf 4757210232804084740) (lf 25787400220) (lf 13494268229680) (lf 4757210232804084740)) (node (lf 14645746219) (lf 6767789364766744) (lf 14645746219) (lf 14645746219)) (node (lf 11546531175368712) (lf 8953896059334700) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 31773241) (lf 21510516744) (lf 31773241) (lf 31773241))) (node (node (lf 9573450028423176) (lf 13426115510326) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5478632320136138768) (lf 14591636559900) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 47691) (lf 8740317266225206) (lf 47691) (lf 47691)) (node (lf 198933) (lf 6696319497816076) (lf 198933) (lf 198933))) (node (node (lf 7616011) (lf 34124347408) (lf 7616011) (lf 7616011)) (node (lf 5588619561984091158) (lf 8737565265909790) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 26511909) (lf 14525079255052) (lf 26511909) (lf 26511909)) (node (lf 211265) (lf 13078214245396) (lf 211265) (lf 211265)))) (node (node (node (lf 83595) (lf 42743824) (lf 8385584908751908) (lf 83595)) (node (lf 7663276583) (lf 12527360030744) (lf 7663276583) (lf 7663276583)) (node (lf 50163375) (lf 14591099706408) (lf 50163375) (lf 50163375)) (node (lf 124531) (lf 28369254456) (lf 124531) (lf 124531))) (node (node (lf 19667467) (lf 13423693290526) (lf 15968178829368) (lf 19667467)) (node (lf 25412586125) (lf 13214561107992) (lf 25412586125) (lf 25412586125)) (node (lf 6020685853350202382) (lf 14591905011758) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 128747) (lf 6626362533106696) (lf 128747) (lf 128747))) (node (node (lf 4973805503337735172) (lf 17480559688768) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 63794867) (lf 24179664924) (lf 63794867) (lf 63794867)) (node (lf 128667) (lf 8951424842508352) (lf 128667) (lf 128667)) (node (lf 215327) (lf 12938067861516) (lf 215327) (lf 215327))) (node (node (lf 10069198377858070) (lf 22568521744) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 7664849433) (lf 6767927609027614) (lf 7664849433) (lf 7664849433)) (node (lf 64869095) (lf 14521860114452) (lf 64869095) (lf 64869095)) (node (lf 211277) (lf 12251945788436) (lf 211277) (lf 211277)))) (node (node (node (lf 37032581) (lf 34124350992) (lf 8316453114640420) (lf 37032581)) (node (lf 22726658697) (lf 7469964983286808) (lf 22726658697) (lf 22726658697)) (node (lf 8740172337) (lf 12392611211308) (lf 8740172337) (lf 8740172337)) (node (lf 33484564149) (lf 16246167885892) (lf 33484564149) (lf 33484564149))) (node (node (lf 10346570253) (lf 26216534056) (lf 10346570253) (lf 10346570253)) (node (lf 14911036967) (lf 8951419473799192) (lf 14911036967) (lf 14911036967)) (node (lf 7755433910044820) (lf 13218319204404) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34291182830) (lf 6272595201104908) (lf 34291182830) (lf 34291182830))) (node (node (lf 77335) (lf 28505319502) (lf 77335) (lf 77335)) (node (lf 7664323093) (lf 19959836) (lf 7664323093) (lf 7664323093)) (node (lf 52837) (lf 17488066179148) (lf 52837) (lf 52837)) (node (lf 203051) (lf 8316587332369420) (lf 203051) (lf 203051))) (node (node (lf 20003) (lf 12530312829968) (lf 20003) (lf 20003)) (node (lf 50166443) (lf 17063668125726) (lf 50166443) (lf 50166443)) (node (lf 61197993) (lf 28366684210) (lf 61197993) (lf 61197993)) (node (lf 210263) (lf 22053675044) (lf 210263) (lf 210263)))) (node (node (node (lf 43848327) (lf 14590446446616) (lf 13491852304426) (lf 43848327)) (node (lf 23533541003) (lf 6767239608948760) (lf 23533541003) (lf 23533541003)) (node (lf 11428729413) (lf 8738941534502956) (lf 11428729413) (lf 11428729413)) (node (lf 31247927) (lf 6624300948789256) (lf 31247927) (lf 31247927))) (node (node (lf 10611335695) (lf 17065547171372) (lf 10611335695) (lf 10611335695)) (node (lf 32123999887) (lf 12392068042780) (lf 32123999887) (lf 32123999887)) (node (lf 108183) (lf 8953897133076532) (lf 108183) (lf 108183)) (node (lf 222127) (lf 11291505739788) (lf 222127) (lf 222127))) (node (node (lf 7656974857) (lf 20421554192) (lf 7656974857) (lf 7656974857)) (node (lf 32932981413) (lf 6344753068134430) (lf 32932981413) (lf 32932981413)) (node (lf 118467) (lf 14523736024072) (lf 118467) (lf 118467)) (node (lf 212277) (lf 6696732083115022) (lf 212277) (lf 212277))) (node (node (lf 24337795717) (lf 13218583964688) (lf 24337795717) (lf 24337795717)) (node (lf 8740166173) (lf 11842317473832) (lf 8740166173) (lf 8740166173)) (node (lf 62772939) (lf 14523743888422) (lf 62772939) (lf 62772939)) (node (lf 202089) (lf 16790411339818) (lf 202089) (lf 202089))))) (node (node (node (node (lf 34323) (lf 212349) (lf 16793901000772) (lf 34323)) (node (lf 24607805063) (lf 34124371984) (lf 24607805063) (lf 24607805063)) (node (lf 17062194719) (lf 13216707018792) (lf 17062194719) (lf 17062194719)) (node (lf 62772911) (lf 55341104) (lf 62772911) (lf 62772911))) (node (node (lf 22722974343) (lf 51157020) (lf 16244131530800) (lf 22722974343)) (node (lf 14642600485) (lf 7471476811786264) (lf 14642600485) (lf 14642600485)) (node (lf 31460263050) (lf 12392880171054) (lf 31460263050) (lf 31460263050)) (node (lf 17144231350488) (lf 16239307053064) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 13380115) (lf 17066889348662) (lf 13380115) (lf 13380115)) (node (lf 10700453749739536) (lf 12530312829980) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42523) (lf 25790287936) (lf 42523) (lf 42523)) (node (lf 213273) (lf 11426236222476) (lf 213273) (lf 213273))) (node (node (lf 79507) (lf 12528165338128) (lf 79507) (lf 79507)) (node (lf 16930540709030) (lf 11978414251038) (lf 16930540709030) (lf 16930540709030)) (node (lf 61196965) (lf 14519711049742) (lf 61196965) (lf 61196965)) (node (lf 222127) (lf 6274108103346196) (lf 222127) (lf 222127)))) (node (node (node (lf 6836920372497540) (lf 26216517648) (lf 13491046998052) (lf 6836920372497540)) (node (lf 14107824679) (lf 20421556248) (lf 14107824679) (lf 14107824679)) (node (lf 66944687) (lf 8953895522463784) (lf 66944687) (lf 66944687)) (node (lf 64349875) (lf 31730751544) (lf 64349875) (lf 64349875))) (node (node (lf 44898955) (lf 21918945310) (lf 8317006091683900) (lf 44898955)) (node (lf 12942525941900) (lf 20421054488) (lf 12942525941900) (lf 12942525941900)) (node (lf 108227) (lf 17065815612462) (lf 108227) (lf 108227)) (node (lf 59965) (lf 15961199501320) (lf 59965) (lf 59965))) (node (node (lf 24333593235) (lf 51158088) (lf 24333593235) (lf 24333593235)) (node (lf 7664330277) (lf 13218583964700) (lf 7664330277) (lf 7664330277)) (node (lf 47701) (lf 33317492808) (lf 47701) (lf 47701)) (node (lf 198949) (lf 16236615327756) (lf 198949) (lf 198949))) (node (node (lf 25677872783) (lf 17477328719888) (lf 25677872783) (lf 25677872783)) (node (lf 8739121689) (lf 7471615056047134) (lf 8739121689) (lf 8739121689)) (node (lf 62770855) (lf 14523739169812) (lf 62770855) (lf 62770855)) (node (lf 218445) (lf 13076581085204) (lf 218445) (lf 218445)))) (node (node (node (lf 39131781) (lf 21917349912) (lf 22294847526) (lf 39131781)) (node (lf 22726396040) (lf 6133646028722200) (lf 22726396040) (lf 22726396040)) (node (lf 11263474171670576) (lf 8949223134881836) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 33484548789) (lf 16386429344872) (lf 33484548789) (lf 33484548789))) (node (node (lf 4830535838627795972) (lf 13423696960556) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6319525391) (lf 11978407427100) (lf 6319525391) (lf 6319525391)) (node (lf 45639) (lf 24179150900) (lf 45639) (lf 45639)) (node (lf 65145) (lf 8172551308057612) (lf 65145) (lf 65145))) (node (node (lf 40185491) (lf 17488075881592) (lf 40185491) (lf 40185491)) (node (lf 15719492133) (lf 34124369948) (lf 15719492133) (lf 15719492133)) (node (lf 58983) (lf 8953901428043860) (lf 58983) (lf 58983)) (node (lf 216367) (lf 11291506264078) (lf 216367) (lf 216367))) (node (node (lf 85667) (lf 23374355472) (lf 85667) (lf 85667)) (node (lf 50161323) (lf 17063668127774) (lf 50161323) (lf 50161323)) (node (lf 33481411241) (lf 14522669618212) (lf 33481411241) (lf 33481411241)) (node (lf 210267) (lf 15964972306468) (lf 210267) (lf 210267)))) (node (node (node (lf 52240007) (lf 21918923804) (lf 16790399770666) (lf 52240007)) (node (lf 45962891) (lf 7470927055968280) (lf 45962891) (lf 45962891)) (node (lf 5840189336935760900) (lf 14591636574252) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65400503) (lf 8383519566338056) (lf 65400503) (lf 65400503))) (node (node (lf 23529856647) (lf 13217536180270) (lf 23529856647) (lf 23529856647)) (node (lf 32128196239) (lf 22568521756) (lf 32128196239) (lf 32128196239)) (node (lf 31765077) (lf 7472305472045110) (lf 31765077) (lf 31765077)) (node (lf 206089) (lf 12253578421260) (lf 206089) (lf 206089))) (node (node (lf 9857679021583368) (lf 21214279696) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16792832795812) (lf 11566098436126) (lf 16792832795812) (lf 16792832795812)) (node (lf 120483) (lf 13074975980552) (lf 120483) (lf 120483)) (node (lf 213303) (lf 13488094212110) (lf 213303) (lf 213303))) (node (node (lf 8034429471640226) (lf 14592978742288) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 16017949) (lf 8737566608087080) (lf 16017949) (lf 16017949)) (node (lf 8812479994762410) (lf 14526159816742) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 199021) (lf 25543343152) (lf 199021) (lf 199021))))) (node (node (node (node (lf 75397) (lf 219517) (lf 8174203796737060) (lf 75397)) (node (lf 8104385361822854) (lf 17070915889168) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 50691743) (lf 8738940997632040) (lf 50691743) (lf 50691743)) (node (lf 34288293551) (lf 28366630962) (lf 34288293551) (lf 34288293551))) (node (node (lf 22584560772) (lf 33328787484) (lf 6697973865543730) (lf 22584560772)) (node (lf 8199096845) (lf 12527364762648) (lf 8199096845) (lf 8199096845)) (node (lf 11687544079550476) (lf 8738254608165934) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 33484820696) (lf 11288262494216) (lf 33484820696) (lf 33484820696))) (node (node (lf 7400970914441363) (lf 25812572224) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5516420680164066322) (lf 23374355484) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6237280849675981850) (lf 25790289984) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 211229) (lf 6626363069977612) (lf 211229) (lf 211229))) (node (node (lf 9996488740972556) (lf 21226863632) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8668436843023510) (lf 8948808938970142) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 64342725) (lf 14523737596942) (lf 64342725) (lf 64342725)) (node (lf 204101) (lf 11702187873300) (lf 204101) (lf 204101)))) (node (node (node (lf 9703941) (lf 26220194832) (lf 12254093272100) (lf 9703941)) (node (lf 14105727525) (lf 5921852599843864) (lf 14105727525) (lf 14105727525)) (node (lf 34275683999) (lf 11980294347820) (lf 34275683999) (lf 34275683999)) (node (lf 30729813) (lf 14525360274492) (lf 30729813) (lf 30729813))) (node (node (lf 53288587) (lf 26213915678) (lf 53288587) (lf 53288587)) (node (lf 16243074877580) (lf 20421580824) (lf 16243074877580) (lf 16243074877580)) (node (lf 15727897157) (lf 6767930561817652) (lf 15727897157) (lf 15727897157)) (node (lf 13378460767533116) (lf 16236078460936) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 28635902613) (lf 51158092) (lf 28635902613) (lf 28635902613)) (node (lf 8201201173) (lf 17066889341980) (lf 8201201173) (lf 8201201173)) (node (lf 47645) (lf 17070915889224) (lf 47645) (lf 47645)) (node (lf 207141) (lf 12938067865612) (lf 207141) (lf 207141))) (node (node (lf 13078217174158) (lf 13217241782288) (lf 13078217174158) (lf 13078217174158)) (node (lf 8739115545) (lf 13215365890078) (lf 8739115545) (lf 8739115545)) (node (lf 119401) (lf 14526155098132) (lf 119401) (lf 119401)) (node (lf 216399) (lf 8597925945964564) (lf 216399) (lf 216399)))) (node (node (node (lf 51718789) (lf 13216056901656) (lf 16789862899750) (lf 51718789)) (node (lf 31182899336) (lf 11565292081176) (lf 31182899336) (lf 31182899336)) (node (lf 25953925280) (lf 12530050690092) (lf 25953925280) (lf 25953925280)) (node (lf 17075377121460) (lf 16799551514734) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 23122482308) (lf 26217582636) (lf 23122482308) (lf 23122482308)) (node (lf 14914706983) (lf 21225290780) (lf 14914706983) (lf 14914706983)) (node (lf 36375) (lf 24179677236) (lf 36375) (lf 36375)) (node (lf 197891) (lf 5780426305054732) (lf 197891) (lf 197891))) (node (node (lf 41758355) (lf 11565283684368) (lf 41758355) (lf 41758355)) (node (lf 5552520258781464596) (lf 34124371996) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 6381115388755739682) (lf 9776441072648) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 204081) (lf 13490529536014) (lf 204081) (lf 204081))) (node (node (lf 5262036981152760836) (lf 12531118139408) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17205419926698) (lf 17475986562078) (lf 17205419926698) (lf 17205419926698)) (node (lf 29153899) (lf 14525353983012) (lf 29153899) (lf 29153899)) (node (lf 220075) (lf 22858981418) (lf 220075) (lf 220075)))) (node (node (node (lf 9802355207) (lf 23396637724) (lf 8597928898754602) (lf 9802355207)) (node (lf 6588487205) (lf 6415533324393496) (lf 6588487205) (lf 6588487205)) (node (lf 15696546595972) (lf 14591636576300) (lf 15696546595972) (lf 15696546595972)) (node (lf 66973367) (lf 11015016163336) (lf 66973367) (lf 66973367))) (node (node (lf 23395376778) (lf 13218341486644) (lf 23395376778) (lf 23395376778)) (node (lf 16380782791822) (lf 17477328719900) (lf 16380782791822) (lf 16380782791822)) (node (lf 31765017) (lf 24448110646) (lf 31765017) (lf 31765017)) (node (lf 203021) (lf 15964430192652) (lf 203021) (lf 203021))) (node (node (lf 7610840062175368) (lf 24172836880) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16792832788628) (lf 6133921711937566) (lf 16792832788628) (lf 16792832788628)) (node (lf 28627557) (lf 16246152157192) (lf 28627557) (lf 28627557)) (node (lf 201017) (lf 8316587600804878) (lf 201017) (lf 201017))) (node (node (lf 85543) (lf 25789759504) (lf 85543) (lf 85543)) (node (lf 50690733) (lf 11979756428328) (lf 50690733) (lf 50690733)) (node (lf 28613165) (lf 16795915839526) (lf 28613165) (lf 28613165)) (node (lf 209261) (lf 31985818672) (lf 209261) (lf 209261))))) (node (node (node (node (lf 75399) (lf 217471) (lf 6696735035905060) (lf 75399)) (node (lf 6587436581) (lf 11565283686424) (lf 6587436581) (lf 6587436581)) (node (lf 34276212407) (lf 17477328736296) (lf 34276212407) (lf 34276212407)) (node (lf 122605) (lf 15971285258290) (lf 122605) (lf 122605))) (node (node (lf 71179) (lf 11566791020574) (lf 8176267260102706) (lf 71179)) (node (lf 25412589221) (lf 8738251655375896) (lf 25412589221) (lf 25412589221)) (node (lf 11759152057324614) (lf 7472304398303278) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 66975475) (lf 11425701448712) (lf 66975475) (lf 66975475))) (node (node (lf 11416121877) (lf 14594341644352) (lf 11416121877) (lf 11416121877)) (node (lf 32662973107) (lf 12531118139420) (lf 32662973107) (lf 32662973107)) (node (lf 108235) (lf 14594320931904) (lf 108235) (lf 108235)) (node (lf 218397) (lf 8315212942824460) (lf 218397) (lf 218397))) (node (node (lf 5119330265992800268) (lf 11842310131728) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16255315509) (lf 12390732687390) (lf 16255315509) (lf 16255315509)) (node (lf 29151847) (lf 16246153730062) (lf 29151847) (lf 29151847)) (node (lf 213321) (lf 13488899514388) (lf 213321) (lf 213321)))) (node (node (node (lf 18094597) (lf 51154960) (lf 13078728568868) (lf 18094597)) (node (lf 7663276553) (lf 6766277536267288) (lf 7663276553) (lf 7663276553)) (node (lf 8740698673) (lf 8948810818018348) (lf 8740698673) (lf 8740698673)) (node (lf 30722645) (lf 16383604743228) (lf 30722645) (lf 30722645))) (node (node (lf 72205) (lf 17476666063902) (lf 72205) (lf 72205)) (node (lf 6589011471) (lf 14588952222744) (lf 6589011471) (lf 6589011471)) (node (lf 6128983214411523092) (lf 8738255413472308) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353327) (lf 8601222870259720) (lf 33353327) (lf 33353327))) (node (node (lf 14592728181394) (lf 34124372003) (lf 14592728181394) (lf 14592728181394)) (node (lf 15717393941) (lf 25790283804) (lf 15717393941) (lf 15717393941)) (node (lf 48671) (lf 33317493836) (lf 48671) (lf 48671)) (node (lf 202023) (lf 8175712404011020) (lf 202023) (lf 202023))) (node (node (lf 50676383) (lf 14591636559888) (lf 50676383) (lf 50676383)) (node (lf 5624718865320142888) (lf 8950045889560606) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 6489412817325690920) (lf 16795911120916) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 212309) (lf 8598475701782548) (lf 212309) (lf 212309)))) (node (node (node (lf 10228231) (lf 21917374488) (lf 8316453383075878) (lf 10228231)) (node (lf 5372023466279846922) (lf 8737289582694424) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 13217243889708) (lf 101059) (lf 101059)) (node (lf 126583) (lf 5779876012365832) (lf 126583) (lf 126583))) (node (node (lf 73231) (lf 26217585708) (lf 73231) (lf 73231)) (node (lf 23533014671) (lf 17063668104220) (lf 23533014671) (lf 23533014671)) (node (lf 126681) (lf 14592710319156) (lf 126681) (lf 126681)) (node (lf 205711) (lf 6624851241478156) (lf 205711) (lf 205711))) (node (node (lf 48049799) (lf 12527360028688) (lf 48049799) (lf 48049799)) (node (lf 24340417173) (lf 17070915889180) (lf 24340417173) (lf 24340417173)) (node (lf 117443) (lf 14521856968712) (lf 117443) (lf 117443)) (node (lf 202035) (lf 11426504657934) (lf 202035) (lf 202035))) (node (node (lf 5263726381305709572) (lf 24179664912) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17205417301146) (lf 6133923054114856) (lf 17205417301146) (lf 17205417301146)) (node (lf 65919723) (lf 16383598451748) (lf 65919723) (lf 65919723)) (node (lf 207203) (lf 13491876431914) (lf 207203) (lf 207203)))) (node (node (node (lf 5509489161) (lf 24470383644) (lf 25248690224) (lf 5509489161)) (node (lf 8199099941) (lf 7471064494922776) (lf 8199099941) (lf 8199099941)) (node (lf 9816541705) (lf 17065547177004) (lf 9816541705) (lf 9816541705)) (node (lf 16271594041) (lf 11291504691208) (lf 16271594041) (lf 16271594041))) (node (node (lf 6581132813) (lf 26219682868) (lf 6581132813) (lf 6581132813)) (node (lf 8737021457) (lf 13217241782300) (lf 8737021457) (lf 8737021457)) (node (lf 127705) (lf 17479207786550) (lf 127705) (lf 127705)) (node (lf 215313) (lf 5992632050796556) (lf 215313) (lf 215313))) (node (node (lf 14864921995400) (lf 19937296) (lf 14864921995400) (lf 14864921995400)) (node (lf 7664854551) (lf 11840975296542) (lf 7664854551) (lf 7664854551)) (node (lf 28625477) (lf 14522663326732) (lf 28625477) (lf 28625477)) (node (lf 203069) (lf 21513658388) (lf 203069) (lf 203069))) (node (node (lf 5299825134215644166) (lf 17480549957648) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 97855) (lf 7471478959269928) (lf 97855) (lf 97855)) (node (lf 31871060140) (lf 14525087119402) (lf 31871060140) (lf 31871060140)) (node (lf 199029) (lf 25543343160) (lf 199029) (lf 199029)))))) (node (node (node (node (node (lf 5639) (lf 199555) (lf 16792827258940) (lf 5639)) (node (lf 24606232199) (lf 34124369936) (lf 24606232199) (lf 24606232199)) (node (lf 17062723103) (lf 7471616398224424) (lf 17062723103) (lf 17062723103)) (node (lf 12886153764588590) (lf 16383600024618) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 4758337232222555140) (lf 26222821404) (lf 15968178829360) (lf 4758337232222555140)) (node (lf 14641550861) (lf 12389925808152) (lf 14641550861) (lf 14641550861)) (node (lf 11547632701049864) (lf 6415948594047022) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 31765049) (lf 12940772145160) (lf 31765049) (lf 31765049))) (node (node (lf 18698144586764) (lf 26220204086) (lf 18698144586764) (lf 18698144586764)) (node (lf 10700453750265896) (lf 17065547159580) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 63069) (lf 8951423500331062) (lf 63069) (lf 63069)) (node (lf 202005) (lf 8174063136557068) (lf 202005) (lf 202005))) (node (node (lf 41760403) (lf 11566088993808) (lf 41760403) (lf 41760403)) (node (lf 5588619561984085014) (lf 8948671500015646) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 62247653) (lf 15971275296780) (lf 62247653) (lf 62247653)) (node (lf 213313) (lf 13490531108884) (lf 213313) (lf 213313)))) (node (node (node (lf 99979) (lf 51132432) (lf 22026412068) (lf 99979)) (node (lf 6587436553) (lf 13214557419544) (lf 6587436553) (lf 6587436553)) (node (lf 50163359) (lf 17065010306088) (lf 50163359) (lf 50163359)) (node (lf 30729779) (lf 28369779768) (lf 30729779) (lf 30729779))) (node (node (lf 11279883) (lf 13424498599966) (lf 16243057784888) (lf 11279883)) (node (lf 31859235493) (lf 7472301445513240) (lf 31859235493) (lf 31859235493)) (node (lf 108115) (lf 17065815611438) (lf 108115) (lf 108115)) (node (lf 32303677) (lf 18268315656) (lf 32303677) (lf 32303677))) (node (node (lf 4974933052512019460) (lf 17480969944128) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8527149196461202) (lf 14592710305820) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 17209452237978) (lf 8953898743689280) (lf 17209452237978) (lf 17209452237978)) (node (lf 217375) (lf 13075507339276) (lf 217375) (lf 217375))) (node (node (lf 10069198377858062) (lf 22569046032) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16255315497) (lf 12528170069022) (lf 16255315497) (lf 16255315497)) (node (lf 61198023) (lf 14522128550932) (lf 61198023) (lf 61198023)) (node (lf 212301) (lf 6626913899537428) (lf 212301) (lf 212301)))) (node (node (node (lf 39129733) (lf 34134096912) (lf 8597928093448228) (lf 39129733)) (node (lf 31317118629) (lf 8736602387921944) (lf 31317118629) (lf 31317118629)) (node (lf 17070649) (lf 12392611735596) (lf 17070649) (lf 17070649)) (node (lf 32947153589) (lf 16383606840388) (lf 32947153589) (lf 32947153589))) (node (node (lf 10342373893) (lf 26216537128) (lf 10342373893) (lf 10342373893)) (node (lf 8468585999) (lf 8953893374980120) (lf 8468585999) (lf 8468585999)) (node (lf 8600134121530516) (lf 7472305203609652) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34291182782) (lf 9776970865676) (lf 34291182782) (lf 34291182782))) (node (node (lf 8139287) (lf 33337176142) (lf 8139287) (lf 8139287)) (node (lf 15718443557) (lf 20484124) (lf 15718443557) (lf 15718443557)) (node (lf 54885) (lf 17070915889230) (lf 54885) (lf 54885)) (node (lf 204075) (lf 8316999649232908) (lf 204075) (lf 204075))) (node (node (lf 22051) (lf 13217510218768) (lf 22051) (lf 22051)) (node (lf 49637035) (lf 17475986559006) (lf 49637035) (lf 49637035)) (node (lf 33481412265) (lf 55394360) (lf 33481412265) (lf 33481412265)) (node (lf 214359) (lf 12254120535076) (lf 214359) (lf 214359)))) (node (node (node (lf 52236935) (lf 14594741413912) (lf 15965762904106) (lf 52236935)) (node (lf 31587130027) (lf 11840169990168) (lf 31587130027) (lf 31587130027)) (node (lf 10353936901) (lf 8950047768608812) (lf 10353936901) (lf 10353936901)) (node (lf 65400563) (lf 6694669693491208) (lf 65400563) (lf 65400563))) (node (node (lf 10615529999) (lf 17068647837740) (lf 10615529999) (lf 10615529999)) (node (lf 25681546895) (lf 12529507520540) (lf 25681546895) (lf 25681546895)) (node (lf 126615) (lf 13218586066998) (lf 126615) (lf 126615)) (node (lf 198921) (lf 11428944694284) (lf 198921) (lf 198921))) (node (node (lf 9855475836790792) (lf 14588952195088) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 32932981397) (lf 6415121812836382) (lf 32932981397) (lf 32932981397)) (node (lf 118435) (lf 18275397640) (lf 118435) (lf 118435)) (node (lf 214325) (lf 12938336296974) (lf 214325) (lf 214325))) (node (node (lf 30783394469) (lf 24446528528) (lf 30783394469) (lf 30783394469)) (node (lf 17070621) (lf 11842318522408) (lf 17070621) (lf 17070621)) (node (lf 62772907) (lf 28363485222) (lf 62772907) (lf 62772907)) (node (lf 204137) (lf 23932724272) (lf 204137) (lf 204137))))) (node (node (node (node (lf 4650039322884967428) (lf 213919) (lf 16386952846444) (lf 4650039322884967428)) (node (lf 31052357287) (lf 28476218384) (lf 31052357287) (lf 31052357287)) (node (lf 17062190623) (lf 13216708067368) (lf 17062190623) (lf 17062190623)) (node (lf 66969319) (lf 28369254448) (lf 66969319) (lf 66969319))) (node (node (lf 22722974341) (lf 51158044) (lf 16799258171440) (lf 22722974341)) (node (lf 8200149517) (lf 8738114216421400) (lf 8200149517) (lf 8200149517)) (node (lf 10354461197) (lf 8738117169211438) (lf 10354461197) (lf 10354461197)) (node (lf 33484826856) (lf 16789062871048) (lf 33484826856) (lf 33484826856))) (node (node (lf 39660179) (lf 17480967322678) (lf 39660179) (lf 39660179)) (node (lf 91699) (lf 13217510218780) (lf 91699) (lf 91699)) (node (lf 63051) (lf 14594320928832) (lf 63051) (lf 63051)) (node (lf 214297) (lf 6626088192068620) (lf 214297) (lf 214297))) (node (node (lf 79499) (lf 13215362726928) (lf 79499) (lf 79499)) (node (lf 16930540709014) (lf 11978415299614) (lf 16930540709014) (lf 16930540709014)) (node (lf 64346853) (lf 14521858541582) (lf 64346853) (lf 64346853)) (node (lf 198981) (lf 11289873106964) (lf 198981) (lf 198981)))) (node (node (node (lf 68101) (lf 23128201232) (lf 15964957597732) (lf 68101)) (node (lf 14103629321) (lf 14588952197144) (lf 14103629321) (lf 14103629321)) (node (lf 66944671) (lf 6345167264046124) (lf 66944671) (lf 66944671)) (node (lf 65922739) (lf 31999188024) (lf 65922739) (lf 65922739))) (node (node (lf 53287563) (lf 26213912606) (lf 8319479992864828) (lf 53287563)) (node (lf 16243074880676) (lf 20421578776) (lf 16243074880676) (lf 16243074880676)) (node (lf 124627) (lf 8740316192483374) (lf 124627) (lf 124627)) (node (lf 55869) (lf 12250335175688) (lf 55869) (lf 55869))) (node (node (lf 28635900563) (lf 28505319496) (lf 28635900563) (lf 28635900563)) (node (lf 7664330261) (lf 24447577116) (lf 7664330261) (lf 7664330261)) (node (lf 24422941) (lf 34124372040) (lf 24422941) (lf 24422941)) (node (lf 199973) (lf 16374054805516) (lf 199973) (lf 199973))) (node (node (lf 11016497343630) (lf 11980286482448) (lf 11016497343630) (lf 11016497343630)) (node (lf 16257413685) (lf 8738252460682270) (lf 16257413685) (lf 16257413685)) (node (lf 64868007) (lf 28358766612) (lf 64868007) (lf 64868007)) (node (lf 210255) (lf 16787446984724) (lf 210255) (lf 210255)))) (node (node (node (lf 43326085) (lf 26212317208) (lf 12941557522470) (lf 43326085)) (node (lf 31182900388) (lf 6344752262828056) (lf 31182900388) (lf 31182900388)) (node (lf 25954187937) (lf 6767929488075820) (lf 25954187937) (lf 25954187937)) (node (lf 32943483573) (lf 16798746208360) (lf 32943483573) (lf 32943483573))) (node (node (lf 4830535840239196676) (lf 12392634017836) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 14910510631) (lf 12390725860380) (lf 14910510631) (lf 14910510631)) (node (lf 61017) (lf 14592710316084) (lf 61017) (lf 61017)) (node (lf 65089) (lf 8313288797461516) (lf 65089) (lf 65089))) (node (node (lf 41759383) (lf 17488084270200) (lf 41759383) (lf 41759383)) (node (lf 15719492117) (lf 20486172) (lf 15719492117) (lf 15719492117)) (node (lf 58987) (lf 28364553770) (lf 58987) (lf 58987)) (node (lf 198961) (lf 21512085518) (lf 198961) (lf 198961))) (node (node (lf 87715) (lf 14591904996368) (lf 87715) (lf 87715)) (node (lf 50157211) (lf 17475986561054) (lf 50157211) (lf 50157211)) (node (lf 65393321) (lf 14523743364132) (lf 65393321) (lf 65393321)) (node (lf 212315) (lf 22322110502) (lf 212315) (lf 212315)))) (node (node (node (lf 43855495) (lf 26213891100) (lf 6909079025907754) (lf 43855495)) (node (lf 61693611) (lf 8737564460603416) (lf 61693611) (lf 61693611)) (node (lf 30657317570) (lf 17065547173932) (lf 30657317570) (lf 30657317570)) (node (lf 66973427) (lf 11014210853896) (lf 66973427) (lf 66973427))) (node (node (lf 11978432910470) (lf 26218108974) (lf 11978432910470) (lf 11978432910470)) (node (lf 16380782793894) (lf 22569046044) (lf 16380782793894) (lf 16380782793894)) (node (lf 23374361) (lf 8738942876680246) (lf 23374361) (lf 23374361)) (node (lf 208137) (lf 21511565324) (lf 208137) (lf 208137))) (node (node (lf 9857679021582344) (lf 22559078416) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16792832795796) (lf 7470652983365662) (lf 16792832795796) (lf 16792832795796)) (node (lf 124611) (lf 14525346642952) (lf 124611) (lf 124611)) (node (lf 214327) (lf 16236883767310) (lf 214327) (lf 214327))) (node (node (lf 8033879178167428) (lf 17066889341968) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 16013853) (lf 8948672842192936) (lf 16013853) (lf 16013853)) (node (lf 121453) (lf 15971282112550) (lf 121453) (lf 121453)) (node (lf 200045) (lf 26348652592) (lf 200045) (lf 200045))))) (node (node (node (node (lf 83589) (lf 221565) (lf 11704335356964) (lf 83589)) (node (lf 8104935117636742) (lf 17483234322448) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 66945727) (lf 8950047231737896) (lf 66945727) (lf 66945727)) (node (lf 34288291503) (lf 14525089216562) (lf 34288291503) (lf 34288291503))) (node (node (lf 11565309168772) (lf 33337176092) (lf 8175717504284722) (lf 11565309168772)) (node (lf 14645746213) (lf 12527365811224) (lf 14645746213) (lf 14645746213)) (node (lf 11688643591178252) (lf 13217512325166) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 33484296408) (lf 6625950216243208) (lf 33484296408) (lf 33484296408))) (node (node (lf 76309) (lf 26222827584) (lf 76309) (lf 76309)) (node (lf 10774258872239122) (lf 14591904996380) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 113363) (lf 14594320930880) (lf 113363) (lf 113363)) (node (lf 212253) (lf 6696731814679564) (lf 212253) (lf 212253))) (node (node (lf 9998687764228108) (lf 14589757504528) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739122741) (lf 6767790170073118) (lf 8739122741) (lf 8739122741)) (node (lf 64342693) (lf 28357193742) (lf 64342693) (lf 64342693)) (node (lf 206149) (lf 6626364143719444) (lf 206149) (lf 206149)))) (node (node (node (lf 18092549) (lf 25812566032) (lf 6626916047021092) (lf 18092549)) (node (lf 7661177353) (lf 6062590089247768) (lf 7661177353) (lf 7661177353)) (node (lf 34275679903) (lf 11980294872108) (lf 34275679903) (lf 34275679903)) (node (lf 31779413) (lf 14526165583932) (lf 31779413) (lf 31779413))) (node (node (lf 44906123) (lf 14590448019486) (lf 44906123) (lf 44906123)) (node (lf 89647) (lf 14588952221720) (lf 89647) (lf 89647)) (node (lf 15725791765) (lf 12531123907636) (lf 15725791765) (lf 15725791765)) (node (lf 130687) (lf 8175711867140104) (lf 130687) (lf 130687))) (node (node (lf 28635900549) (lf 28496930892) (lf 28635900549) (lf 28635900549)) (node (lf 15719492147) (lf 17479207775260) (lf 15719492147) (lf 15719492147)) (node (lf 113365) (lf 17483234322504) (lf 113365) (lf 113365)) (node (lf 208165) (lf 16236615331852) (lf 208165) (lf 208165))) (node (node (lf 13078081645710) (lf 23104346128) (lf 13078081645710) (lf 13078081645710)) (node (lf 16257413657) (lf 13215366414366) (lf 16257413657) (lf 16257413657)) (node (lf 16267907625) (lf 15971277393940) (lf 16267907625) (lf 16267907625)) (node (lf 218447) (lf 8598063384919060) (lf 218447) (lf 218447)))) (node (node (node (lf 51726981) (lf 13426107645976) (lf 6626916315456550) (lf 51726981)) (node (lf 87595) (lf 11565293129752) (lf 87595) (lf 87595)) (node (lf 50691232) (lf 7471616935095340) (lf 50691232) (lf 50691232)) (node (lf 8742593090398388) (lf 5005819820644360) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 45161098) (lf 23128217644) (lf 45161098) (lf 45161098)) (node (lf 14910508559) (lf 21226339356) (lf 14910508559) (lf 14910508559)) (node (lf 60951) (lf 14592710318132) (lf 60951) (lf 60951)) (node (lf 199555) (lf 5991532539160588) (lf 199555) (lf 199555))) (node (node (lf 48049811) (lf 11840162639888) (lf 48049811) (lf 48049811)) (node (lf 25414690469) (lf 28476218396) (lf 25414690469) (lf 25414690469)) (node (lf 118501) (lf 14518904167432) (lf 118501) (lf 118501)) (node (lf 208177) (lf 16376747580430) (lf 208177) (lf 208177))) (node (node (lf 5263726381306497570) (lf 13218315528208) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17205419926682) (lf 8740314044999710) (lf 17205419926682) (lf 17205419926682)) (node (lf 28628523) (lf 14526159292452) (lf 28628523) (lf 28628523)) (node (lf 197987) (lf 12254925841450) (lf 197987) (lf 197987)))) (node (node (node (lf 5509485063) (lf 26218093596) (lf 12943168136240) (lf 5509485063)) (node (lf 8200149547) (lf 6767377047903256) (lf 8200149547) (lf 8200149547)) (node (lf 15696546595972) (lf 17065547175980) (lf 15696546595972) (lf 15696546595972)) (node (lf 64868023) (lf 10188750858248) (lf 64868023) (lf 64868023))) (node (node (lf 23395376774) (lf 26219679796) (lf 23395376774) (lf 23395376774)) (node (lf 6589012497) (lf 11980286482460) (lf 6589012497) (lf 6589012497)) (node (lf 111317) (lf 17479207784502) (lf 111317) (lf 111317)) (node (lf 206093) (lf 16239308101644) (lf 206093) (lf 206093))) (node (node (lf 14864921996436) (lf 24441796624) (lf 14864921996436) (lf 14864921996436)) (node (lf 93751) (lf 6345027946043422) (lf 93751) (lf 93751)) (node (lf 30724709) (lf 16383591111688) (lf 30724709) (lf 30724709)) (node (lf 202041) (lf 8598062579612686) (lf 202041) (lf 202041))) (node (node (lf 7394316839) (lf 25790283792) (lf 7394316839) (lf 7394316839)) (node (lf 49638061) (lf 8948810281147432) (lf 49638061) (lf 49638061)) (node (lf 12814616116631596) (lf 28364529706) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 197999) (lf 32791128112) (lf 197999) (lf 197999))))) (node (node (node (node (lf 83591) (lf 219519) (lf 6907841270010916) (lf 83591)) (node (lf 7661178405) (lf 11840162641944) (lf 7661178405) (lf 7661178405)) (node (lf 25954180767) (lf 14591099705384) (lf 25954180767) (lf 25954180767)) (node (lf 122601) (lf 16246163167282) (lf 122601) (lf 122601))) (node (node (lf 3938827) (lf 13422887981086) (lf 8387373494208562) (lf 3938827)) (node (lf 23264578189) (lf 8949357889481752) (lf 23264578189) (lf 23264578189)) (node (lf 11758050531118094) (lf 8738941802938414) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 66975467) (lf 6626087655197704) (lf 66975467) (lf 66975467))) (node (node (lf 11415071237) (lf 14594751899712) (lf 11415071237) (lf 11415071237)) (node (lf 47539859) (lf 13218315528220) (lf 47539859) (lf 47539859)) (node (lf 128723) (lf 17068231531584) (lf 128723) (lf 128723)) (node (lf 220445) (lf 8385581687526412) (lf 220445) (lf 220445))) (node (node (lf 9998691925764108) (lf 11979749609488) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8739122729) (lf 7471477617092638) (lf 8739122729) (lf 8739122729)) (node (lf 27577895) (lf 16383592684558) (lf 27577895) (lf 27577895)) (node (lf 214345) (lf 15962810114068) (lf 214345) (lf 214345)))) (node (node (node (lf 9710085) (lf 51157008) (lf 15964957601828) (lf 9710085)) (node (lf 14107828777) (lf 10878097308696) (lf 14107828777) (lf 14107828777)) (node (lf 8740696625) (lf 6415948325611564) (lf 8740696625) (lf 8740696625)) (node (lf 30714421) (lf 16795921606716) (lf 30714421) (lf 30714421))) (node (node (lf 3896777221) (lf 17480961031198) (lf 3896777221) (lf 3896777221)) (node (lf 14911036971) (lf 17062862822424) (lf 14911036971) (lf 14911036971)) (node (lf 6128983214008076308) (lf 8949361647578164) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33353279) (lf 11014211902476) (lf 33353279) (lf 33353279))) (node (node (lf 7471476828873860) (lf 34124372035) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8202250789) (lf 14594320924700) (lf 8202250789) (lf 8202250789)) (node (lf 113313) (lf 34124373068) (lf 113313) (lf 113313)) (node (lf 207143) (lf 8316449893414924) (lf 207143) (lf 207143))) (node (node (lf 50676377) (lf 17065547159568) (lf 50676377) (lf 50676377)) (node (lf 5624718383880622104) (lf 21226360862) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 12674634408824872) (lf 28363538470) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 214357) (lf 8600949602963476) (lf 214357) (lf 214357)))) (node (node (node (lf 10231303) (lf 26212341784) (lf 22831718442) (lf 10231303)) (node (lf 10492233063875594) (lf 8948395816800280) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 102083) (lf 13217244938284) (lf 102083) (lf 102083)) (node (lf 31780407) (lf 5990982246471688) (lf 31780407) (lf 31780407))) (node (node (lf 10607664651) (lf 14591657289772) (lf 10607664651) (lf 10607664651)) (node (lf 32123999911) (lf 17475986537500) (lf 32123999911) (lf 32123999911)) (node (lf 111255) (lf 17478939352116) (lf 111255) (lf 111255)) (node (lf 206083) (lf 6906326220285964) (lf 206083) (lf 206083))) (node (node (lf 6414433838244998) (lf 13214557417488) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32930883237) (lf 17483234322460) (lf 32930883237) (lf 32930883237)) (node (lf 117411) (lf 14522125405192) (lf 117411) (lf 117411)) (node (lf 205107) (lf 11426506755086) (lf 205107) (lf 205107))) (node (node (lf 24338846373) (lf 14592710305808) (lf 24338846373) (lf 24338846373)) (node (lf 96829) (lf 6345029288220712) (lf 96829) (lf 96829)) (node (lf 62248651) (lf 16795915315236) (lf 62248651) (lf 62248651)) (node (lf 209251) (lf 15965777612842) (lf 209251) (lf 209251)))) (node (node (node (lf 9804456457) (lf 26220194844) (lf 25517649968) (lf 9804456457)) (node (lf 6051088909) (lf 8737701899557912) (lf 6051088909) (lf 6051088909)) (node (lf 11964549641) (lf 17477865610284) (lf 11964549641) (lf 11964549641)) (node (lf 31779433) (lf 11428943645704) (lf 31779433) (lf 31779433))) (node (node (lf 6581132809) (lf 17480966798388) (lf 6581132809) (lf 6581132809)) (node (lf 6588486161) (lf 23104346140) (lf 6588486161) (lf 6588486161)) (node (lf 111257) (lf 14592978754614) (lf 111257) (lf 111257)) (node (lf 216337) (lf 11288797267980) (lf 216337) (lf 216337))) (node (node (lf 79387) (lf 20461584) (lf 79387) (lf 79387)) (node (lf 15986880051) (lf 11840976345118) (lf 15986880051) (lf 15986880051)) (node (lf 28625445) (lf 28356665356) (lf 28625445) (lf 28625445)) (node (lf 205117) (lf 12253580518420) (lf 205117) (lf 205117))) (node (node (lf 5299825683971458054) (lf 19959824) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740695599) (lf 8738116363905064) (lf 8740695599) (lf 8740695599)) (node (lf 122479) (lf 14525355555882) (lf 122479) (lf 122479)) (node (lf 205173) (lf 31180509240) (lf 205173) (lf 205173)))))) (node (node (node (node (node (lf 9735) (lf 201607) (lf 13494560786494) (lf 9735)) (node (lf 31052354215) (lf 28476217360) (lf 31052354215) (lf 31052354215)) (node (lf 8470158879) (lf 8738253802859560) (lf 8470158879) (lf 8470158879)) (node (lf 12885122300288046) (lf 16795916888106) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 4758337233298133510) (lf 51154972) (lf 16243057784880) (lf 4758337233298133510)) (node (lf 8200149541) (lf 12389926856728) (lf 8200149541) (lf 8200149541)) (node (lf 11547632701048840) (lf 6767792317556782) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 6777679273082794040) (lf 13490527963144) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 18698144586760) (lf 26220207158) (lf 18698144586760) (lf 18698144586760)) (node (lf 10699422554935312) (lf 17477865592860) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 47643) (lf 8953897401511990) (lf 47643) (lf 47643)) (node (lf 205077) (lf 8314800625960972) (lf 205077) (lf 205077))) (node (node (lf 41760395) (lf 11840967949328) (lf 41760395) (lf 41760395)) (node (lf 25683650215) (lf 6345165384997918) (lf 25683650215) (lf 25683650215)) (node (lf 64344805) (lf 16246153205772) (lf 64344805) (lf 64344805)) (node (lf 215361) (lf 16239310198804) (lf 215361) (lf 215361)))) (node (node (node (lf 83603) (lf 21918923792) (lf 12941289087012) (lf 83603)) (node (lf 14105727527) (lf 20419983384) (lf 14105727527) (lf 14105727527)) (node (lf 66944695) (lf 8740315387177000) (lf 66944695) (lf 66944695)) (node (lf 64875251) (lf 28371355704) (lf 64875251) (lf 64875251))) (node (node (lf 37558923) (lf 13216058474526) (lf 16792815695928) (lf 37558923)) (node (lf 31855037069) (lf 8738938850148376) (lf 31855037069) (lf 31855037069)) (node (lf 43603) (lf 17478134044718) (lf 43603) (lf 43603)) (node (lf 32299581) (lf 12937530990600) (lf 32299581) (lf 32299581))) (node (node (lf 4974933053048890372) (lf 51157064) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 92725) (lf 17066620905500) (lf 92725) (lf 92725)) (node (lf 113245) (lf 20486216) (lf 113245) (lf 113245)) (node (lf 218399) (lf 13487825772556) (lf 218399) (lf 218399))) (node (node (lf 10069198377856014) (lf 14591099686928) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16255315481) (lf 12528171117598) (lf 16255315481) (lf 16255315481)) (node (lf 61197991) (lf 14522665423892) (lf 61197991) (lf 61197991)) (node (lf 215373) (lf 8597238751192084) (lf 215373) (lf 215373)))) (node (node (node (lf 43324037) (lf 34124367376) (lf 8387371615160356) (lf 43324037)) (node (lf 31317118601) (lf 8947708622027800) (lf 31317118601) (lf 31317118601)) (node (lf 17070641) (lf 7471479496140844) (lf 17070641) (lf 17070641)) (node (lf 33484557013) (lf 16795923703876) (lf 33484557013) (lf 33484557013))) (node (node (lf 10346576397) (lf 17480963652648) (lf 10346576397) (lf 10346576397)) (node (lf 14914708015) (lf 11566088993820) (lf 14914708015) (lf 14914708015)) (node (lf 8599858840176788) (lf 8738942608244788) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34291178686) (lf 6624438924614668) (lf 34291178686) (lf 34291178686))) (node (node (lf 14430743) (lf 34142485582) (lf 14430743) (lf 14430743)) (node (lf 15718443541) (lf 28476215324) (lf 15718443541) (lf 15718443541)) (node (lf 58981) (lf 17483234322510) (lf 58981) (lf 58981)) (node (lf 207147) (lf 8601223407130636) (lf 207147) (lf 207147))) (node (node (lf 26147) (lf 23372782608) (lf 26147) (lf 26147)) (node (lf 65895091) (lf 21226887198) (lf 65895091) (lf 65895091)) (node (lf 65393381) (lf 28369305660) (lf 65393381) (lf 65393381)) (node (lf 217431) (lf 22053679140) (lf 217431) (lf 217431)))) (node (node (node (lf 39657095) (lf 17068642594840) (lf 16240641859626) (lf 39657095)) (node (lf 45438603) (lf 11840171038744) (lf 45438603) (lf 45438603)) (node (lf 5840188786643076100) (lf 23105409068) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 66974455) (lf 6905775927597064) (lf 66974455) (lf 66974455))) (node (node (lf 10615537167) (lf 12530316241966) (lf 10615537167) (lf 10615537167)) (node (lf 32128196263) (lf 13216704909340) (lf 32128196263) (lf 32128196263)) (node (lf 16934037458070) (lf 13218587115574) (lf 16934037458070) (lf 16934037458070)) (node (lf 200969) (lf 11703822603276) (lf 200969) (lf 200969))) (node (node (lf 9857674860046344) (lf 17062862794768) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32930876053) (lf 6766965536346142) (lf 32930876053) (lf 32930876053)) (node (lf 124651) (lf 28355620872) (lf 124651) (lf 124651)) (node (lf 219445) (lf 6626913094231054) (lf 219445) (lf 219445))) (node (node (lf 24338844293) (lf 24447577104) (lf 24338844293) (lf 24338844293)) (node (lf 8201198109) (lf 11842319046696) (lf 8201198109) (lf 8201198109)) (node (lf 65918635) (lf 14525086070822) (lf 65918635) (lf 65918635)) (node (lf 207209) (lf 41971760) (lf 207209) (lf 207209))))) (node (node (node (node (lf 69253) (lf 215421) (lf 11429457447972) (lf 69253)) (node (lf 6415535501558918) (lf 33317493776) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 50691767) (lf 13216708591656) (lf 50691767) (lf 50691767)) (node (lf 62770863) (lf 31730751536) (lf 62770863) (lf 62770863))) (node (node (lf 11565309168772) (lf 28496930844) (lf 12943168139314) (lf 11565309168772)) (node (lf 14645748269) (lf 8949220450527256) (lf 14645748269) (lf 14645748269)) (node (lf 14649952781) (lf 8949223403317294) (lf 14649952781) (lf 14649952781)) (node (lf 33484826840) (lf 5851894024521736) (lf 33484826840) (lf 33484826840))) (node (node (lf 40708755) (lf 25812570176) (lf 40708755) (lf 40708755)) (node (lf 10770135703634962) (lf 23372782620) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 38427) (lf 17068231528512) (lf 38427) (lf 38427)) (node (lf 217369) (lf 11701114131468) (lf 217369) (lf 217369))) (node (node (lf 3899402765) (lf 21225290768) (lf 3899402765) (lf 3899402765)) (node (lf 16929599868054) (lf 7471065300229150) (lf 16929599868054) (lf 16929599868054)) (node (lf 62245573) (lf 14522126978062) (lf 62245573) (lf 62245573)) (node (lf 200005) (lf 6625951826855956) (lf 200005) (lf 200005)))) (node (node (node (lf 3412485) (lf 26217568272) (lf 16239836553252) (lf 3412485)) (node (lf 7663276581) (lf 17062862796824) (lf 7663276581) (lf 7663276581)) (node (lf 25683648159) (lf 6415536008748076) (lf 25683648159) (lf 25683648159)) (node (lf 8813030826419378) (lf 32779576888) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40705675) (lf 21918947358) (lf 8390123615475772) (lf 40705675)) (node (lf 16241060825228) (lf 14588952219672) (lf 16241060825228) (lf 16241060825228)) (node (lf 108179) (lf 8951422426589230) (lf 108179) (lf 108179)) (node (lf 47677) (lf 12937530994696) (lf 47677) (lf 47677))) (node (node (lf 24333593221) (lf 33337176136) (lf 24333593221) (lf 24333593221)) (node (lf 15718443571) (lf 24448101404) (lf 15718443571) (lf 15718443571)) (node (lf 47693) (lf 28476218440) (lf 47693) (lf 47693)) (node (lf 202021) (lf 16786373238796) (lf 202021) (lf 202021))) (node (node (lf 13078217176214) (lf 12392604915728) (lf 13078217176214) (lf 13078217176214)) (node (lf 7664325145) (lf 8949358694788126) (lf 7664325145) (lf 7664325145)) (node (lf 60657319) (lf 14525081352212) (lf 60657319) (lf 60657319)) (node (lf 213327) (lf 6909076073117716) (lf 213327) (lf 213327)))) (node (node (node (lf 51714693) (lf 11222520970264) (lf 15965226033190) (lf 51714693)) (node (lf 15965644998792) (lf 6415121007530008) (lf 15965644998792) (lf 15965644998792)) (node (lf 25953925280) (lf 12530049117228) (lf 25953925280) (lf 25953925280)) (node (lf 17075377129684) (lf 16386966215788) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 23122482308) (lf 13424502269996) (lf 23122482308) (lf 23122482308)) (node (lf 14910510607) (lf 12528165338140) (lf 14910510607) (lf 14910510607)) (node (lf 45591) (lf 17066620915764) (lf 45591) (lf 45591)) (node (lf 33354305) (lf 8594763776269324) (lf 33354305) (lf 33354305))) (node (node (lf 40185479) (lf 20408446992) (lf 40185479) (lf 40185479)) (node (lf 15717386773) (lf 28476217372) (lf 15717386773) (lf 15717386773)) (node (lf 54851) (lf 9639002118152) (lf 54851) (lf 54851)) (node (lf 201009) (lf 21512089614) (lf 201009) (lf 201009))) (node (node (lf 91811) (lf 17065815596048) (lf 91811) (lf 91811)) (node (lf 65896107) (lf 14589757529118) (lf 65896107) (lf 65896107)) (node (lf 17073763371176) (lf 28362960932) (lf 17073763371176) (lf 17073763371176)) (node (lf 215387) (lf 22322114598) (lf 215387) (lf 215387)))) (node (node (node (lf 52252295) (lf 23128201244) (lf 8175716430542890) (lf 52252295)) (node (lf 8245123388097674) (lf 8948670694709272) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28505900164) (lf 17477865607212) (lf 28505900164) (lf 28505900164)) (node (lf 64874167) (lf 9776433994760) (lf 64874167) (lf 64874167))) (node (node (lf 21243958406) (lf 26218109998) (lf 21243958406) (lf 21243958406)) (node (lf 16378768215182) (lf 14591099686940) (lf 16378768215182) (lf 16378768215182)) (node (lf 31765065) (lf 8950049110786102) (lf 31765065) (lf 31765065)) (node (lf 198925) (lf 12940773193740) (lf 198925) (lf 198925))) (node (node (lf 21649238665) (lf 23096997904) (lf 21649238665) (lf 21649238665)) (node (lf 16791892478100) (lf 8737290388000798) (lf 16791892478100) (lf 16791892478100)) (node (lf 124579) (lf 14526151952392) (lf 124579) (lf 124579)) (node (lf 219447) (lf 8316450161850382) (lf 219447) (lf 219447))) (node (node (lf 8034428933981316) (lf 17479207775248) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 11122667827517468) (lf 6415535471877160) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 28628557) (lf 16246160021542) (lf 28628557) (lf 28628557)) (node (lf 203117) (lf 31180509232) (lf 203117) (lf 203117))))) (node (node (node (node (lf 99973) (lf 210303) (lf 11704337454116) (lf 99973)) (node (lf 8104935922943110) (lf 17488066179088) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954184879) (lf 14591099703336) (lf 25954184879) (lf 25954184879)) (node (lf 17486886587566) (lf 14525357653042) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 22588494470) (lf 34134096924) (lf 8386823738390578) (lf 22588494470)) (node (lf 14641547789) (lf 12527366335512) (lf 14641547789) (lf 14641547789)) (node (lf 11688645605233676) (lf 13217513373742) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 128635) (lf 8174062599686152) (lf 128635) (lf 128635))) (node (node (lf 11415071251) (lf 25812573248) (lf 11415071251) (lf 11415071251)) (node (lf 48065203) (lf 17065815596060) (lf 48065203) (lf 48065203)) (node (lf 128733) (lf 17068231530560) (lf 128733) (lf 128733)) (node (lf 215325) (lf 6907838048785420) (lf 215325) (lf 215325))) (node (node (lf 9998691925767188) (lf 17063668104208) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 7664855593) (lf 12390731114526) (lf 7664855593) (lf 7664855593)) (node (lf 60132005) (lf 14525079779342) (lf 60132005) (lf 60132005)) (node (lf 209221) (lf 6907839122527252) (lf 209221) (lf 209221)))) (node (node (node (lf 5511685) (lf 26222821392) (lf 8597240898675748) (lf 5511685)) (node (lf 14107824677) (lf 6132958833949720) (lf 14107824677) (lf 14107824677)) (node (lf 8950050333482142) (lf 7471067179277356) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 31779381) (lf 15971287879740) (lf 31779381) (lf 31779381))) (node (node (lf 53302923) (lf 14594742986782) (lf 53302923) (lf 53302923)) (node (lf 6589011495) (lf 17062862821400) (lf 6589011495) (lf 6589011495)) (node (lf 6128983214411523140) (lf 12531124431924) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33355375) (lf 8316449356544008) (lf 33355375) (lf 33355375))) (node (node (lf 12389946041476) (lf 28505319500) (lf 12389946041476) (lf 12389946041476)) (node (lf 7126927893) (lf 25788710940) (lf 7126927893) (lf 7126927893)) (node (lf 48719) (lf 17488066179144) (lf 48719) (lf 48719)) (node (lf 197927) (lf 16786373242892) (lf 197927) (lf 197927))) (node (node (lf 25946308249) (lf 23105394704) (lf 25946308249) (lf 25946308249)) (node (lf 16255308313) (lf 7472302250819614) (lf 16255308313) (lf 16255308313)) (node (lf 12674634408839208) (lf 16246155302932) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 221519) (lf 8176263233570836) (lf 221519) (lf 221519)))) (node (node (node (lf 69127) (lf 21917372440) (lf 13078997004326) (lf 69127)) (node (lf 10488109895271434) (lf 11565293654040) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 50690208) (lf 8738254339730476) (lf 50690208) (lf 50690208)) (node (lf 16868812368052) (lf 5216926054750216) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 23122482308) (lf 26217584684) (lf 23122482308) (lf 23122482308)) (node (lf 5444222897855679502) (lf 21226863644) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6165082517612825622) (lf 17066620917812) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 201987) (lf 10189285632012) (lf 201987) (lf 201987))) (node (node (lf 41758343) (lf 11977602117648) (lf 41758343) (lf 41758343)) (node (lf 25414690453) (lf 33317493788) (lf 25414690453) (lf 25414690453)) (node (lf 120549) (lf 14519709476872) (lf 120549) (lf 120549)) (node (lf 197939) (lf 11289065703438) (lf 197939) (lf 197939))) (node (node (lf 5263725831013024772) (lf 24178092048) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17205419922586) (lf 8951420279105566) (lf 17205419922586) (lf 17205419922586)) (node (lf 29152811) (lf 15971281588260) (lf 29152811) (lf 29152811)) (node (lf 200035) (lf 22858985514) (lf 200035) (lf 200035)))) (node (node (node (lf 9804452359) (lf 24201947164) (lf 13492926047280) (lf 9804452359)) (node (lf 6588487181) (lf 11977608944664) (lf 6588487181) (lf 6588487181)) (node (lf 20746823) (lf 17477865609260) (lf 20746823) (lf 20746823)) (node (lf 8953906156129462) (lf 6624850704607240) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11978432910470) (lf 26219681844) (lf 11978432910470) (lf 11978432910470)) (node (lf 8737021481) (lf 12392604915740) (lf 8737021481) (lf 8737021481)) (node (lf 65385173) (lf 14592978753590) (lf 65385173) (lf 65385173)) (node (lf 211217) (lf 16376747056140) (lf 211217) (lf 211217))) (node (node (lf 14863981684872) (lf 25786595344) (lf 14863981684872) (lf 14863981684872)) (node (lf 8470687283) (lf 6415396690745374) (lf 8470687283) (lf 8470687283)) (node (lf 27576901) (lf 16795907975176) (lf 27576901) (lf 27576901)) (node (lf 205113) (lf 11291507836948) (lf 205113) (lf 205113))) (node (node (lf 5298136284355380230) (lf 14594320924688) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25953659565) (lf 12392074340392) (lf 25953659565) (lf 25953659565)) (node (lf 62248621) (lf 14523744937002) (lf 62248621) (lf 62248621)) (node (lf 205711) (lf 12943194355762) (lf 205711) (lf 205711))))) (node (node (node (node (lf 99975) (lf 221567) (lf 8174478674646052) (lf 99975)) (node (lf 5513169417) (lf 11977602119704) (lf 5513169417) (lf 5513169417)) (node (lf 34276212399) (lf 17065010305064) (lf 34276212399) (lf 34276212399)) (node (lf 121577) (lf 16383602121778) (lf 121577) (lf 121577))) (node (node (lf 7084555) (lf 11841668929566) (lf 13081949796408) (lf 7084555)) (node (lf 31855040165) (lf 13214559535128) (lf 31855040165) (lf 31855040165)) (node (lf 11759152057324558) (lf 8950048037044270) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 130811) (lf 8174200038640648) (lf 130811) (lf 130811))) (node (node (lf 11422413333) (lf 17068242825280) (lf 11422413333) (lf 11422413333)) (node (lf 63793843) (lf 24178092060) (lf 63793843) (lf 63793843)) (node (lf 108187) (lf 17480549964864) (lf 108187) (lf 108187)) (node (lf 210207) (lf 8596687921632268) (lf 210207) (lf 210207))) (node (node (lf 81439) (lf 12392068042768) (lf 81439) (lf 81439)) (node (lf 8739122713) (lf 8738115021727774) (lf 8739122713) (lf 8739122713)) (node (lf 29150759) (lf 16786641692174) (lf 29150759) (lf 29150759)) (node (lf 216393) (lf 16237689069588) (lf 216393) (lf 216393)))) (node (node (node (lf 18098693) (lf 51158032) (lf 16789594468388) (lf 18098693)) (node (lf 14105727497) (lf 10878098357272) (lf 14105727497) (lf 14105727497)) (node (lf 17071673) (lf 6767792049121324) (lf 17071673) (lf 17071673)) (node (lf 6705586425683814452) (lf 16246166313022) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 6047408653) (lf 11842341328936) (lf 6047408653) (lf 6047408653)) (node (lf 8468586023) (lf 17475181255704) (lf 8468586023) (lf 8468586023)) (node (lf 32939281045) (lf 13218317631540) (lf 32939281045) (lf 32939281045)) (node (lf 33349183) (lf 5780013988191244) (lf 33349183) (lf 33349183))) (node (node (lf 14592727393412) (lf 34142485580) (lf 14592727393412) (lf 14592727393412)) (node (lf 8202250773) (lf 17068231524380) (lf 8202250773) (lf 8202250773)) (node (lf 111265) (lf 17070915889228) (lf 111265) (lf 111265)) (node (lf 197931) (lf 8386818638116876) (lf 197931) (lf 197931))) (node (node (lf 25812090008) (lf 17477865592848) (lf 25812090008) (lf 25812090008)) (node (lf 5624718865319612440) (lf 21226885150) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 12674634408300584) (lf 28364587050) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 217429) (lf 11429486808100) (lf 217429) (lf 217429)))) (node (node (node (lf 37556871) (lf 21917375512) (lf 12942094393386) (lf 37556871)) (node (lf 10492233332311050) (lf 6133920906631192) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 104131) (lf 13217245462572) (lf 104131) (lf 104131)) (node (lf 31254071) (lf 9638992943112) (lf 31254071) (lf 31254071))) (node (node (lf 10607664647) (lf 14594746656812) (lf 10607664647) (lf 10607664647)) (node (lf 25681548943) (lf 11842310131740) (lf 25681548943) (lf 25681548943)) (node (lf 108231) (lf 8740316997789748) (lf 108231) (lf 108231)) (node (lf 209815) (lf 8313701114325004) (lf 209815) (lf 209815))) (node (node (lf 78361) (lf 20419981328) (lf 78361) (lf 78361)) (node (lf 32930883221) (lf 17488066179100) (lf 32930883221) (lf 32930883221)) (node (lf 120551) (lf 14522662278152) (lf 120551) (lf 120551)) (node (lf 207155) (lf 11701384664078) (lf 207155) (lf 207155))) (node (node (lf 23264053893) (lf 17066620905488) (lf 23264053893) (lf 23264053893)) (node (lf 8740170269) (lf 6415398032922664) (lf 8740170269) (lf 8740170269)) (node (lf 62248619) (lf 14522670142502) (lf 62248619) (lf 62248619)) (node (lf 199017) (lf 16240655521834) (lf 199017) (lf 199017)))) (node (node (node (lf 9808650761) (lf 25786598940) (lf 31165804592) (lf 9808650761)) (node (lf 14641550885) (lf 8948808133663768) (lf 14641550885) (lf 14641550885)) (node (lf 14112033289) (lf 8740315924047916) (lf 14112033289) (lf 14112033289)) (node (lf 31779385) (lf 11703821554696) (lf 31779385) (lf 31779385))) (node (node (lf 6581131785) (lf 13218609922102) (lf 6581131785) (lf 6581131785)) (node (lf 8737020433) (lf 23105394716) (lf 8737020433) (lf 8737020433)) (node (lf 65385113) (lf 17066889354294) (lf 65385113) (lf 65385113)) (node (lf 218385) (lf 11288799365132) (lf 218385) (lf 218385))) (node (node (lf 8141339) (lf 28476192784) (lf 8141339) (lf 8141339)) (node (lf 8470687271) (lf 11840976869406) (lf 8470687271) (lf 8470687271)) (node (lf 30722629) (lf 18812268556) (lf 30722629) (lf 30722629)) (node (lf 207165) (lf 21513662484) (lf 207165) (lf 207165))) (node (node (lf 24607806119) (lf 20484112) (lf 24607806119) (lf 24607806119)) (node (lf 8740695583) (lf 8949222598010920) (lf 8740695583) (lf 8740695583)) (node (lf 17074804303) (lf 14526160865322) (lf 17074804303) (lf 17074804303)) (node (lf 203659) (lf 31717382200) (lf 203659) (lf 203659)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241639721987198e4cc863248ae18e3ce2a8c797d98e2c2368c4c94e8c462ef3498b0e32b57bb03397ba22b97c15eed7ba5b08e2a5f689f62a08cce28b885a36257bb0338e2a5f689f63338a8228b8d8a36195be8bb97be1f28a6a5f48a4e45f91828ba82425ee8c86324a3818bbc7ca21897b68bb9fd18e1c62e1e863833048c1a2b8637f27f82e920cc8328dec2b20d7637732d8d258dcca6a0de8a818cacfa638d832d38ace2a8ca63431d5a3418c9c9da253a3258d7cfa63c4634325389da0a2823e0b48e1238590324068e3e3dd8346283897538ace2a56f4f7b2ef84dd38ae35e5b08e2a5f4894e29c80ce3188a5a0bf8f7a8d08d325f288a61fd881e5ef815a38f8e4240c901a3898f723e6832a25ea36f2468a2540bd03240b4f7b8d796c238a97d23188a720bf8a5a253a3420de933652489da0a289763dd8f7a40690063908e1638b83420b3a36b07c83298d7e35e36683765f0636733582b28d8c62e1c6635f0338d9a5f08826229635b1368ae138acc965ee95be38aa3298d5c84a0aca1798d4c41a1c94e2b1f58a6629ca34a0dd837a4cd96c238a9491033c0ce5f48c968d497ba1ee95be1fc8a660dd837a4cd96c25248a7638ac28a0bf82320cb8e2a4068e420d081c65f3635303397d28d2c9ee8d1ca6a2a0630b213a2c58bcccce8c250174069015033c7ba31895be8bc89f68d196c20dd8a8228c97ca8d29492209836285e80ce4cd81aa5f1812e8d3c18203e9cb18d2c29a209835d8d1d5be8d08a5a25382fe8c3897627497c58d0c9f6296894e08a8236524837a0ba82e227280e25f28d262d997c627488c625ba33f243a33b3dda3374068f358ccd0063de632f36697d98bce2f25f6a32b36697c18c9c9760b4a3233dd901a38562f356f8a5a1ee8cce34fa31e5f089f6362885a215884e5b097be8ba82425ee8c86324a2f2349631f34f8cce8c6c82a36263173dd901a390631325da30f3de900638b832d8c2cd268c1ccce2e08ae234e8c1236163033e98e4d8bfd01a38a62fb38f90323c162f70a88ce61c662f345f918221b8d862d08c122b862ef17d93358bac2fe85fa2e70cba2e338f903238962df0a6a1798b6ccce8b5cc968b4c9ee34762cf0c3835d0ebc0820eb62cb2d78b5a27362c734fa2c33398d898afcaea33e8b6d86dc3962d7a1b58aec09606b62b71328ae18acc15606762af22086098aac4c21fc62a73888e5587be1ee39645a71bf8b3e169629f2d3a29d06ccb1a2fd41ab06a802206c62a327f82ed880cb562f2a20210b629f034842d8a6c91e2fa62972c98ca13becfee3be4597052859612d629329a8989169c38210e85a60fc628f22c891e235628b39f8e553cacfa23ca628739b8e558a0c22289fc09609b627b22c896a23462770c8a27304e81f6064497f029897e09f626f2fb8ae186dc0de10a4d2b029a1b5346cd1a26d8d2989acea23f1cffe3f162670c6831601562630e2887688361e73a18db28794da73698019897c5b603484de2af842d896c1f618162571638609894c3861bc8621893e232184624b22c8afe25a88d5891c39202886c20f84eaf1388bf5388d00a3ab4dc73718e21890ceb63ff8e853fecffa3ab48eb22d88e988fc0de2734ffb4028ef136dcbbe2fd4dab0858c4a0e38f1a3c98daa36d8eae3838ffa1898c7e1d382493f9cbaa0e281422478fe588ec0d21094de3378a1ef4038e9d3f9e1ee12d4dbf36f8fe539bd00a39b4e770e480aa2cb83dd36ccdb239d4fbb2a98dbe3ee4b5322e80d62d488f12eecbb62ee8a4988dc60a88cce6e4028e9988bc2b61c8622b0e48b2a31583e20098649889cc5632862232238609887c87a182621b39c8e834038e81885c01e00884262af84dd884c2161874ebb36d8eb9883c32205085021f784ae39f8ef1377ce7e377620b22d80aa2cb88e1239c8b602a8b2e2394e7f4028e7d881cb3a2db4eb339c900e3ac61bb0e384561bca1ba0038625880c03213761ff3f88deb3e88de93c8cffe3c861fb0e480aa2cb83d987dc96a5354e5f3ff8e5d87ccafa01e83b53eccdb23ec8aa587bcbea39f900a3f561eb2cd8b6d879c38a02e85960fd61e337ba1df40c8e3d07acb2623641e7079803207a61db4ef8c7a50961d705b8a49874cc562c38c9d3cfcff23cf4bc700f801e2f161cf25489ea27361cb27d8a812f3cbce13761c71eca1c33518d422b861bf0c3805586ecb3a0fe61b722d897e2f1cb2623a4bc32f18bc22924b7f4068f752decb7e2a18b7986cca5a25ca1af0caa1ab3de900638b4f6b2448925370cdc23da61a70de95a1868c4c2178619f34f8d8d866c85253a619774c9d4a1159d55864c2d6863ce3e40c8e11862c9fe0bc47a73938fa640e42f72f48a490b8c2f626e82e11e8c7a629187a1861c2a60c28369860c5d210b617f29d82fe85d617b0c4835d85dc7fe056617385da1726768732663617755395361ca951985cc7561cf9975056c2920d14153054815a292616f088864985ac3820eb616702581a1) (ReplayFast.packedGroup 6 0xd1ca760d1617729da175928c9fe928624b01fa2498a7c3968a7623b0e5a23988ac6ba88a4bcf0e68bcd0f8c3920f843df0e483dd236c8b62364c5f2568c5d089c95e08943d70e483d50f6c3920f6442b0e5842910bc39610b44270e58425108c396108441f0e5841d264c95226449872548985263c952263491722f8915237c8b623748e322d88e123cc8ba23c44df0e684dd192c39e192616f0e7a16d940c2a286257db21297d993fc7f68dc64fb231890593dc34228789398dec8668de64f31a3869e81c64ef21282b21c664eb1d1828e8c964e73338d25932cc7a93264e34098f573e98f55935c0ce62d98c2299a4d5937cc6234664db2998e2e3d383323568931935c9d262e936662f88c603f8182934c8ee3da89068cde3363d264cf0a882ed92cccce3478d263218e298f9e33a2404bc76318bc603394c61db98b6040936604b81aa92c98b93d6c9e6299a3e52f1c9fa63180ce3d68a6a6308c6a29e8bc5932ca661f5a47d2f1d8ba63080ce4d981aa62d80fe06088c672c9df277880922f18125931c29a8cb64c35ee82c992fc3720ba64bb0dca3558b7c3728b74f5b2a083725bc8f5a4d963f3099a3f18dcca760a283458d7c3928dc4f3b4018f393c5c1827914e4f393a35e2254e3b3c58e3992dc1024da64b30609cc192bc86a90764231cea4213adcffe3ad64ab1d7987d929ce2e38682c9928ccd6349649f231890d926c8668b064979118f3125cc94e25c64930608331923c37e2a0648b296a48708da3253a5cff23a585ad90ae44637b57c329897c13d6ca7690a98b662f98ba3cc81c623b891240c8f5990ad8b690a98bd8c4ca5a8c4648327f8d1d91fc2428c4647b3338d1d91dc2420cb64733918eda1c24dbb0068fa236e62f7213a2f591bcb0a2b8646b0a282d1919c4367f3646303d82d5917d36206098a1056ca762058159916ca762038159915e2fe37c64533cf8e1d906ca629064e033c58e01913ce1a37d644b03581e13d6cf5a24e644740c8f593dec0f603f94c90b6c39a3de42cb0b6899e0b26443204a40590fc3725b0638f345a38e38a643b2888a0a0cb64373868f0d266c99e266870990cc94e275824231c8a5a25d642f060820990acb6a27780fe909c8ee242642317b87fa225641f3088d8d906c1820ce641726e89ca34764133348b82345640f23c89cd8bdc62e8bd640b17ba0f5460c9da4606197827848286564070fa8709900d0368ffcff23a563fb08d832d8fdca6608ca3c245f82d18f9c94e08da3e58b1c26a09680555f6c2b25f5c3120da57c306083291c5c2422968c728c44713207a2c507ac7122728715033d7c207a881e03397d68b18d965f663f30a889f20ba63ef28b8a321ea63eb253a3e731a89758deca328de57c7213a3615efc94e231896d5edc8c63da4ed340c8ed15b0c9fa2a04c27309933556fc14e015549323b8f8740c8f8626b53373368ce22b84f6740d8e3f3fc8f6507ad7be56f81ea5f080ce5f583765b08a760bf82924cd837a524874e36597da5f18e1240c8e3e05687f620397b68f3cc2286757c703397d627982d603e97c55f4c0fa0b557cb06080fa73041eb56f97be03397d68f396c20a481ea27e89ea524a3da5f4518308d82d107ad5be03397d64608a8229a97d25f281aa4cd97c631a81822319df207a9de18f8c18277a63cf56f80ce5f597be8f389fa27a94925f4a3df0a3a3db1d3a3d729682368f4cc6a8c963cf8f497da5f088428f357c303397d636897c18f4c0ce36597d58f3ca8228b8a32362a36f272835d8cbc85a85e630718b86d98a4c95a29257cf3358d1d033e3065f68a7203395be8cb97ce524a36e27d837634793365b089c233582fe5ef88160568e3e40c8e268a48a660ca81825f2629308a82368a497d18f0c2321f5832d8dbd7ce52495be8c197da29c80ce8f096c20bf89f68d28a8234797d22938cd6253823627697ca34c97be205815a38f8e4240c901a3898f723e6832a8db89718f2c0fa0b363c38cb80ce27da3c234763732c583d55f3c9fe8cb95be8c197da29c80ce3478cd65efa3ca5b088160bf8d32299815a390901a3e6a3725f4894e28997ca24497cd8f2e32e0db80ce27f8d1e27282ea0bc808a0338d1e2728a8228c835a8f1c0be04963c3272a3bf209a1798eecbfa17863b7254a291394cf16394632f5f0a3068cb4edb4018ed9386d00638663b331ea3258ebccd23328ae18eac9ae38490323e163a7210835e2918d898e8cd3a34d8ae18e3c95a34d8c5d262c952262498325489818c1c0ce863ccce27d8d1d5eec32e45fe2fe3854f770bf828a8b9834504ce18e0b4412f04b801e04c4e2b2e3a305033ce2a5f68d3e3dd94928e397c25ee8e2a5f68cce0338d8656f917e5f3837230896c24cd97b607981c617d9ec98e7cb66349517f8e387ca5f04c2b3098c2a2b84f7738a97da45f91823dd97d28e6cc82323a2f327da2f13ddcf7608d95bd3ddc9da295894e31889763dd901a3cd97ca5f193365f388c623b80fa)) (q (ReplayFast.packedGroup 6 0x20888a199bcb9634662ef339a66e8bba47999bccd691e88363498d8a3648c922d0a3a199ac9ca0da66671058055998cb422c38ae1997c80e996c1c20d3665702683e193cc3fe12644031008495935cb1a630cbb22b858bf0ff84a161fc1c661f893d62ec4da1eb58b707182015bcc1c60d055f73cb8e694d9cc7a57b4bc72f189fa5bc8a8229a95f6630a4d662e936662d98be06089d2231a4f298e56f32f189fa0dc93665bc95f60bf98ba298818262da65629a98be24488ee071893a3d7a2fe3d2832a96f8f69995cbc657da4d60dc96f20bf98ba4d9818263098b627488c6298a4da8cca4f225b66532c788e1993c8c6090900d98bcd863628bfa1fda62e250415b0bf8159992c2fe0d1664723c89cd990c1c6953663f25ba53624c663b2948f6a94d896d98de1f224b66332319de198bcf6e394834998acca6989cc7a09087d67d96623389a1de91198c76318341987e1de0d2661b2b08ca1985cb262364c533148ca1286ca1a24b6613045829e8a8660f2448f91982c09e237660727fa5f6980c9ca0ba65ff2c988e997ec8ee91f65f727fa5f32e68d2597bc36a97ac1d207580553e9c0d23e961b323ba1b1979c9ca34965e33338d8594bcb962b84b2f2cb88e9874c6d287486e5937c9ca0bc63470a682f1631c9a624e587f28783412f1d87e2f198c25edc9ea8d154c703184992f1d5f629994c64d9987e62d80fa2f198c694ba4f52f1d5f653182364d98bc62e6a4de62e98be3d381825ed65df8bf832995fc18295f65db0a3874e46065d7219835d974c8c2249633f2318a528cf8971973c09e23865cb89784a5971c28a07182ce970ce1a957659b2df897593ccc6231a98c68eacb9a3465aff23b81c66bfa55d8e5e4f225d5aff3ce8909632c23e93c989b295823e31e897561fd4c662d89e24d980fa57d837e2998a7a29f98ba06a98be0608a6e23ba4d223088c66308986260987e32586be6318d966329afe62682b2339a3956bfc28e1d38cba9549afe8ea587f57d94c64d998b603e987e1fc87d69669cc596fc8c208a898596ec9a60b565b71038cea2d865b3024812196bc92e96acf5238c64df53189da8cca4de25d65a702f8121968c28a86cc1c686c659f216a58d966e25e965c122964c03609b658f34f8d89962cd8a36187f62fe834e961c93e960ce3e392657f298a2fe3d2832a95eca1e24965778c882c988bc85e88b4fab2e98ae62dc8bea3ea8fc195ccb7e25b656f022812195ac04209b65672b08c9d243c90e8cee33a25b656336ba55f3918f6286c655b02181a600c81212f0cbc224565570a387320b565530a3874e0b5654f23b89393e5cb6e3e58fc10adc09223742ab0ad82a9951e5463dc61af299823686b8f59952c28a0bf8341951e1de0d065438b8834194fc6c612949373d9893594ec8c625c892294dcf523df63e729488c68f989718cdc9028cd892194cc3120d6652f0a3828a626a3565bc652b2d98d2132ccb262384ca732c8ab2329652785aa1ee18565232448939947ca1e24e651b2bca169945c2a6089638b298823646088c68e2651336e8f99943cb1223864f727982363d6a4f38c882cd88bc3fe1c8440b102a22d92ac0aa2cb83e191fc91224d644318b81e98f0c0a6238638b8c889718d0cbda310628f2c488d9883c01a3794bc757da4d629a80ce531936603d8a662f189ee62d89e262e98be060a4d2230a20e26089863858c9608aa2fe61f87d60ce620f27b89828838985898c75e0b2625f022809226162170ada21303289cd883c22a325a4aa0b242ab0aa8055880c92224da1f39118f4586cca6e93d61a727fa4b1860ca5a91f4f7729d8f7540cca5a8e24dab1978da9406c38a883500f253a1b1402ccc2910500729da341400ca668f04fe71428fe515cc5728984fff1a6a4f10ebcb060eb4ff30e6a25d165c3861654fef2bda28d3fac39a8804fdb0e3a2113f4c39a8854fb70e0a1f13ebc372869434b29d83490fbc3860fb4fa70e5a181189c38e18946230e3862118ac38e18a461f0e3861d0fdc3860fd43f30e183f112dc38a12d44af0e284ad12ec38a12e44b30e284b112fc38a12f48cf22c88cd234c8b223448d722c88d50eac3820ea43b70e083b524eca6e24e4977253897525bc94e25b497b25389790d4ca760d4434329d83410d3ca760d34d8329c8d81251ca6e251494329b894124dca6e24d493f29b893d0ecc3820ec43a70e083a537fcfa637f4e373e98e35006cffe0064e0b3ff8e09374cffe3744eeb3ff8ee93e5d00e3e54f1f4038f1d396d00e3964fab4038fd93d4cff23d44dfb3fc8df936bd00636b4fa340190013b2d0063b24f8f4068f8d3d2d01a3d24ec74068ec53e4d0323e44f033c08fd13cbcf023cb4dd73e88dd53bbcfee3bb4e0f3fb8e0d2a9d00a2a94da74028da53e7d00a3fa4aa73ea8aa53e6cfb62a94f973eb8aa5289cf9e2894f933e58a253e3cf9a28949af3e389ad3e2cf9226b4daf3e289ad006cdae006650b2ce83fb0e183f9941c292) (ReplayFast.packedGroup 6 0x28c87ad9cacc223648d8e26d8ce228b89862628b268e8672700781a19a8e2ca10b631b060820186fc8120d84937025809e261436330188ee244893636042af0a983660d882ae86f53374cd8d917fbc09a9a85f8b2039ee97bec14e0784c273628c263635eef34fa3192dccb723c08e690c2c30a7bb866e1999f910c2defa7fb86927e242a70c282a60d7672357d88cd945c30a945671f20983619c6c2a68ef632708ca3259c5cdd63f3671302181a19c3c91224f66df08fa6dd9c2c4c21e86327296a325951c28e9514c5b31686497c1c8267c167070609da165dcc7a65d413308d89da0bf81319c0c8c69bfc18298e66fb0a488ee203a6e19bdc9d6277955d8e9cd96518636f0a3828a56748432108a8226d89ba8e9484328c8a2e210a36e2108d899bcca7229b94219bbca6e52466eb3cf89ad921ca5a0a3a4859b9c2fe8dc655327980fa95464ff08fa4fd8c0c9162924edf8c08edd9b8c1ce9a7e69e0d45f6b31e9f6998fca52231a63d7bbdf021989eed9b7ca568c941330a4813294165c723ba5c59b4e6d29b8a6de82f852678766e313985121439e259b7c4f613e9e459b4e6d28139dfa140a0299b4e6d277d851a80c66db1398516143a0e19b5c4f613fa10d9b4c4ee13a9e01835e112797850283566bb028a6ab2ca83e19a9c28a04ca371971c0fa9714b4b2d28b4627366a32c8854e0f842d30a382d19a5c8c625c66877fa81f677c4bcf1ea8bce1e8659b276989a2f9a3324078d65951c28a5d664ff295a69592dc8c698e63db052857612b62ef2089cdb13087ad57bcc6a65d53673a08e9d40edd7a73681fe7a643472f193660d18376535903a62a95ee5c0a2ee63f87128f462ef535828a29d937646e91be27d8cd68bb8d2664098e606a98d62e6818203e812e6a78c3a63c9cd607188ee35da56140ed4d640e95ef27898d540ec3765c0828a0bfa3b2623903a63f874e57ba3d3365990157bd7024dd882a9a495ee61b63b31cca3f540ec9f646e91be92c990234c8cc2205815a8c0903a360a69261b8c0663c587b3088d913b9c2329a143474d98bc60dd8ee651a92aa29683465308712537987a36594d986bc81e1f8862e8fb587b27da6ae3358c6234994ce5328b662e688c627480ce3de890d0d1c2fe61e94da0d1989336594dd0d1ccba275829229d894e0d18e4636b94ca23b94d10d1c2920d1a65e1fda3ce52f587b0bf8a76296894e533a31e5378d320568e423e3891253456ef8bf83313b9cbc60dd8ee64d951432fe8c4144fd7ba0b34ee72f1913e45096ee3b98d965c14ee72f189da93f987a31a828a0bf86ea27682362968bc631da4ca624a1ae3908e468bf8b7e386832a25c91820b3817a0608ee586be372206a69261c587b31a93795bbc9da08d89f69ab8cd63188d262d98b9a03396ee4c396fa5bd80f68cf56ef2768236296828a8daa4b68e551432768236296987a4508c6286b96ee4c3828e8e580fa5bd61af08d8a5a27689763dca1de8da815a4d8587b08d8a5a61ea3d25c1587b08d8a5a0a2987a8daa6a28c9587b08d8a5a31aa6d262b514306a91425bb930e5be81823468b9a033812e1d180f67305143276823629682fe450987a205a59a056587b9329879450c2fe27682362969142966a371450e692205881a617513f8eca1ae8f6a6ae318a5465c2913e450a2ed951e36a9aa61af8eca1ae1c4970986be3b286ba6a58f6c71264163b38f6a6ba27da3b29b58c62951970a44f914292c65478daa5458ecc236296a3b25bba6965ba63b308d8a5a0a2a31e8ec63db08d8a5a8f6a3d38f496ed8f6e3da86b93618f6c28a8f666bb62b99065c189da20aa19e308a6ba61c66d727689f6346a47a2e698ee5c298b203398de0a287468e266d32058d563dd42831d89f5909dc28200982759b3c74e5bb66cb207a6bd9a5c28e31ea6959b1c82622863d30a3874e8f466c3355832d9aec23629682fe203a6b99afc7e2228668f2d3842d8ece68e8ec989593fc2fe08d8a5a25d90323dc87ba877a4fe22866bb916a59b3dd8e42355a5999adc64618b8cad9acc02204862ef33988363628d3627da2ed9abc9f65f3636b0a282fe2768236296a39625d8f723e0a1de38ea36a0d066ab95193799a9c7124df653b274a5398c5c3468c58975951e31e4df61af0a282fe86b8f5a93d81f29514ee703d80fa1dd88ce3c78ee53fcc1623fc66a34d8874e4de669b20788a19a3d8961cc98b14d9cbc60dd943a58195924b79366582a68e9a695f19a7e582250669b1c4a6999a3c74e9a3a69b365960d9a3d5924b78d3e20a8d8e30895ea57bc1e620381c27b4536729589da27d95fe4d995f23358d1e34995fa3188b6603e88c62435367295828a9a3936657b823e9a5c7328c9668f27d828a43890de92c960e34ca68e57aa6931f8a6719a3c816330a65e8c0903a3608c06580668b20b88a19a1c7320b464631dba4613b4ced238448bf22f8a499a0c1ce0d0667f20aa3cd99ec7f6228667703f820d996c81a9966673))) (q (q (ReplayFast.packedGroup 6 0xa69c14ea6769a30a88721a67c0be076699b52c80fe4b2699723788da88280922c484a5a64cc36361698f24488eea62cdae289698702883dda60c0a2a50697f0ee86e5a5ecaaa33b69771078422036a2c9a5cc9ea8ed8cb2a25696f89788e124cc3920e6855524ac92a2818931a5ac3ba15563eb275a3e9a59e966547874e65e69671d8873654e69632c883dda57caae2b38ca1a56c0be04762c356188c6558483720da2c1a55caae2b38c9d3fecffa1f769531058721a53cb2602788e9a52cce6364694730181ca9c369432c883e1a4fcb2a0f7693b877a65da4dcb1a327693323ba8f9a4bc4c2176692b2d9a341a49c82a8676923023a5a5531d4c6129691f3299f59531d4c6048691b20a88a5999c5e699985e1a45cbe6061892da44c82a228690f0318125875cd3e87587ada42c3921b469070708349a40e25e0b968ff007802207668fb24481c60d08a1b9608939282ca0a2866443211a441a3de05e9b5a0cda3ccc6e31a998918ec8ba25589cd089c63a0895e5f797896a76b42270a58225980c9b698068ef0e783961c767cb841a11225a9f318cec94e2948f8d447d11e4488055240d0fa43d8055044e33a240410f0438002044617b214a1799a5ca529a54b731198b7188cc44e88c66df31ea6dd924ca6292458cb27698c93b9c28e3b96463279a4618cfc9d28cf63e7274a3e5343c9e634367c711ba7c59e8c65e9e8678b2bca7899dbc68e9f266d7139a6d5997c29299762ef1f9a2ed9dacb569da66f70a6a76d975c9e69bd589b0aca5d50ebc9da62643830e083ad3fbc0763fb4feb16e8fe90dbc29a0db689727aa895210c37621066bb1b3a6b9a3acb5287368e70a8a7b5a38c37a5ed436f0dba3bd8e8cce2336a3a28e08d8d2f0ca4a0598bc15f1cce65f16203244a201a37c6e61b48c563274d0f32e874e34368db244a54da35c95622e89fe33389cda34e14a799891e85068cf27a8a6a26068cb333a7cda31c8b62b68ab627c8986260826632867979d79f5a1959f21747dd1e9e5479b1e68a49a30ce3a0cd6317296a31576ec18276e68b3339a8b1a2fde4279a84f278868bb27b8985a2dc9fe25588ba335a8b30a889cda2bc29a8df631709082fe8c568a71efa8a5a2ac3ba12968a70908a5a8ba68a348a88c648e689f49f9262231929190ee2fe405a43a359689b2fe8b66310689729a8985a24c17e06096f9a23c7ea13083d2155688b215a58d94bcb8a94b50332769031a21e88661a81c24dc688707381c64d667bb0588bca9ee68830278b1e23a687f3078c162b8687b2f58ae13cbc0ba3cb62a78a98629a1dc0c60476777026a775a1ccb1602683d9a1be28a9f4686b12580cda19cc4a18a68632c58492a17c08e0f66843123a841a16ce66375810589dc06e89d68579a28429a14c74604c684f2d38429a12c0c602f85dd999c4c699968475db88c65d84fe72bd8fe5a10cb4e0318429a0fcbaa12d683b01c83b5a0dcb561086833034841da0bd9320719389a0ad93e3659939a09c08a04968230318425a07cb4e109681b07d8615a05c1f202c81051e9c7a6360681336695e5a03c0b69f8680b1bb8621a01c6fe0fc680302d83f99ffc0c612381259fecbae12d67f72eb84b12dccaf22cd8b720ea45ab02e85aa9f867f303180559fbe2360fc67eb1fa85599f9cc3e15667e32cf83f54d9cbae4d967df3498d1e2e0a3919e7cc969e767db1ad87b14d9d36618167d72d5a2399f4c0720e967cf27f8d259f2c67e1a1a0897dac2427da67c7119847275267c305885b613767bf88288e202484a54d9d36612d623302ea2319eec5c613762332ce8f2f160860e88c83f5376cf2e3765f479ee9f461a4a0659eec6661989f199edc9fa0de82e99eccc561926757021a7559ebcb1202488e99e7c9fe099a79e26367ab25da1aa5f0663f274a63d057c21e05780559e9de46813852e84367a3312a2519e7ccd60a88d220bba79b024a50d9e5e79681ea0261149d2d9e5e79610e846a74f6797758843e82c632b00a80460675d1f8ca8466113847e747632b8ca84721109d318cae32a748679300981a1782de0a8209e76144a109782e792794850e7826793149851a816678f33e896a613678b11083a99e1c02201082719e0c01e00d82719dfc04a00b81ad9dec08e9ddcb220f667733419e65917e45e57c676f0db835d9dac5ba108676706082110f5cb2a0f56763063817e4f356ef5bb8e418cac45a8074ecf1a8a32a3b3590b010827d538d90a1d38736538590b5398762642675f9d7a76281b868e7c567631a286867d3675f8489f461a7a0651c5c9d61c54fa72c883d5283ca6206383350cecb563e943270c98a0e0ce4a132848dad9d6c09e9d5c14e068675305581a19d3c0a2264674b02880aa26167471f683319d0ce4a38f8e4629d81c623b8dae9cfca1224e65df3908182298a5dd9cdc9ea29a8222315a16e9cd673b3158b1a328673327a8a6a260a73226267373288b2626142232628982088a733029826d9cbca2e) (ReplayFast.packedGroup 6 0x7bf9f02802868e7fc5effab59efe1a09f11ab5c67e1a6a001a66e99a500ead604080f6500699ba66955d23acb1223a6a271ba8fd986dce863978eb6a8961332ea84b9822e1b610a80da273606f00c80220495f4f14fa861199c66684cabb21a586627d34667aed8666822867681a4667199869a81b6bb77c59f1e19a9f21aece1327d286727d961331a7869219ba131aebc2160926bab3128625ae9cb021a7807a0ec6ba300c802210984c60f66b9f2bc83b1376c6f23766b9b10e83b10fdc3f600284b5ae5ca460da42d31cf82d1ae4c1ceae3c2920d357d327897d1ae2cf729046b8702f9ef9a7ac1c661fa9e9ae0c37a5b0657795da411adfc23e95d83adaa5e44687782feaa56a13298a3b6a33822a230aa120c96b7b151a871091c2160916b772c9a5cd85bc6be85b6b7300d804207868c3a308f81adbc7e622b6b33129849a031842d7e5eb327e568032168312963a19e272a7ba0da4ddb39b8e22a008a9618948cf2bb88fe0438dda233415f0bc82ea02f808a0576b6b023ab672c583ddad8c95e254827da40dc5233f9c99098c9f2098a901a61c6cea616b5f02c805e07c81098b1e2c68ed6b5b90c82423e0ab5738e83259e9c0be048a66b00881e1780e7a678061d7216831234fa1d52f0cbc299a6b5326789a62426807111a805848eb5281ba13219ea121ad4eb5282286568536b53194866281f6b4f8bd837dad2ca561f2aafdad1c7569b745af0fa85adad0ccaea2e8ca1acfc06e0c88191acec0ba16083f5acde04a81e844e8085f977e19f8e11e9f957c6df1a19da07d9e9eb369e9850e1449e799e9eb3679585269e96b3714a852e1459e45780eb367809dfa14ca7a5780c51e7806b378179e0e146a085acceb32119845e7fe6b337f7846e7f366478b2a645540c872540a171acbe87e3104f7708c8f75acae44687798c524fc912072893eac9e42a90b62c38b09571087c21e09b6b23254895a32b64070dc829a94c474b32e874a9016b1f2858351ac6c34e0d289a626a8a1e28889463d98d810d9c29a0dc8365ac5cd3e3616b1305284ad7d4df527d686967c66b0f934818257a6b0b333a5f5ac1cd9a2f14bd32f484ddac0c2369a963e306aa3e1abfc2363dd6afb1fd834947fd1feabdc2a2335a8ed9a5c72a225587f911a1de61f6677180a675907c83e9076413274a695903e41290367ab296a7a990eca6690e61bf330a1bd8ecc28e8ec490f274890d8e2c9da8e2664f274a64d8e5c9da8e564f31ae98bf3158cad102c82e93c98be102808e048595707181c26556af31ff88026496a4b071aa4a24f6aef34fa5e1abacc7a4ed4e9717c83ea3a58e49ab9cb8e3486ae32858f85ab7c8563646adb308a5e1780c5227806ad74d380fa60b6ad310184a1ab3c7821c86acb2e684a5ab1c95e2568649ab0c802202991d402c7464026abf94b84a5aaec0f61d182d53e6cc6631d8f99aadcb8e346651f911a1de071834e0d289a694769efa7b95061cd9521aacc2860bb6aaf63b83ba610420f17c820daaacbe624b48bf25588bd885e216049690b0e7a909aa9c5fe18080cd179c41a1794f1f3c78fc1aa8e9ca159587f071987e2698941aa7c0fa0836a9b038a4cd8a4cae2870a291aa5c912631c1c66316a9303e8201aa3c76e1d39805aa2c80e0bfa505937c9b693742970a582560b96353211a351aa1c23625d6a8305481ad246c91a8ce499388289918e8e3a23626a7f0198afa0ec6a7b028827da9dc98632c8989089c2560896a730a487fe0d36a6f0e783961c96a2318baa21a9ac44aa036a67594823e5ae6a630e7839a1e86a5f1f1aa35a96c8ee2416a570348429901c292203a405a94cb1e2c6898191cc292203a45a0faa471a93c09609c6a4b3db8e520d06a4745fa469a90cbfa97e67eb0ee84c29fa65d3244a5d1a8fc2920d461930a2a1920d06a3b02f8055403c182231900d0c5c59e12f42270c58225281ca060cc4ff72a98ff5a8dca620638331a8cc1c27a96a2f878820da76e9da0d261ff065a1fe2fa6a2b17d820da80c7eaa806a2718a8a8e0ed6a23211aa19a87c8021ff9615a86c7ea9c269c3231a9c297e6a1724d81a1a84c91296a89258faca568fa661f9878f058a5c9868a58989a78c8c2a78662307189129888331a83c4c21576a0b57086024b86a0738e8f6d370cdc23c46a03130a72d540c7421d6876a54069fb23ba9f1a70e9c2a7e69ff231a9fb2758a5225b61d78758a49a7cc1c6244a9f1a7dcb1e23669f3286834d875cd3e87587ae245cbd22456643244a6418f3c8568f363b727aa3b5a7bc7621d39965a7acdee08269e70ffa441a78c22aa25587b27a8936a5c4863339886261e69df0ff8495a76e1e208269d729d8912071a8fa0d089a23e38e41a74c8c2318a8cda73c9128ce69cb1b98b1aa3769c736e8e79a70ce3e3df69bf244a4463e489a291f69bb2ae8ade32869b7026a93d986caaa98669b3853869281f5f477d1a072847866e7d469af2ad8ada32869ab2b18ada33b8639)) (q (ReplayFast.packedGroup 6 0x7f484e22c8a2467bd896a01b814226389ba27b84bea5086aa7f29fce36aa24a061818e33f930112fcafe2c8a2467bd896a0239d0212f86aa0f19fca7f38b9e36a9fde23fa27912fc08e7408afe2c8a2467bd8fa61fc84328ef859e12f8e8636c8f22a03a27a7e688fe1229fdd167c022007856a16781da7a66c132b386c60f5ab2aa578cae10c80aa0238cf22e689627f69d027f78f1f2bb88fe2348f1e2de6c0f2b38bf5b02c4e206a5fbf3f18e85281c4e27ef81aa2816b2b1b1a6a92cbcb2e7ed5fbf7ef85221429fa57efdfbe13b9fe1281ddd277a84f2773420b07182fe05f85fe0828dee37cab2a8bf8a059b5c37a9b56c070de88a957dcb0623495f60e06c037e69f8610f9d01afbebee904674f02aa74d04cc7fe1cf8131affc1862f9892920fc83e22a58770a48cc22059875afec8ee2506917244a9158e3ccce8e35bc37059c121bc9bc1afdc8528b7497308d8971afbcf72ad4e44697e658f333a58dac9ca5aaa16b0f08ca4a792983259eac236276a7a962dc182aa58dee62d6aa73698f1a2356a9b21497d5a6cc086048a98700c81a10caca5a08d8329a46c3765ed69073018d81a3cca620608f69920e1de992611f346a4822d9a11d92dc9de31aa4b5046c11a0bb68bb070a74720683499c7c22a5f066230bf81829886703aa58e259b5c7e2a46652b05fa7453c4c802a414dff37f8f11940cb1234564e30a6815d937cb2aa6141eb0e7839607a64770c48d3e21687ad0fdcb3e2eb859a0fd6397244ab2624e4a133928e3e3918a7623b81ce28489458ddccd627fa4a23478b0e62f45af17c85ad8d9e6d21558bc5876c0d216d841d847e602937822a038a33d80cc76608d810295d489f207889d618c7f6963585b61898597e2c39e0e687b561de7420d4586b31e9a7d619d8625cf416705981e1618cc6e31e97a9617ddd207c9d01616cc6a5ce56e7142a02952fe1da31a92fd4d6e8f26908c7a66351970e5839a177519308aaa993c5d6e652f985a61d9f8a0de8bc657a935a465919236887ca61ca1a6ac287f261981aaaa98f15616df8a0deab055b9d5ea5b98bc680c987227d82be7e2935a0df986a0a3985e335986203e986e616875608c82ca3878f3e8e7ab5161bc84a8d9586b7e296e64d68bc680c987227d8a7a61889e203e986661a8a6206088ee885a4d2847986e2308e2ea25822a1f283258c5ccd68b5621723b8a6e278894e08d8a5a8e582ce3188e123878f863cf8cb694aa425847c9e23ce8e1a24182ce230822a08da8ba61b56e7618a03261c9f8a57a83765b982fe27d935a03e89e20a2986a819d6f26bfa7422d9a37580cd8627e2a03257a83765b982fe0a2935a619a93261a60333688bc5280c28e3b982321ef8e123858f868bf8a16280832d3e2ce3a3e25f8b6199f8a52f97b661b98622768a52231935a03eab0e61a5f8b4d69f8a61c986629797b6618986a57a986e23181822748f6a9348f4e03fa332033a41208aa6057e2c9fa2a08a6a61b8c6a27595ea619986261aa7024d64a2b94082a28df808a33589fa872a5f628aa2157d4df529b6a6d682f5f53813a08613ca03150ac9da0a282fe0908f769a986828c554278b893d5506c30e0d64fff7d48ffea6c46971a5a06519ac66a848540f503865e1a2a069503e07219ca11d243c8c624353ef23b81c69a753d7296a4754eecc3aaf34b770188aea23f896a2348f1e2dd539b0dda71d33dc9de3ce8e1a9098cf65f4532b33587194bfd03e4ee840a509a44a4fb92ca50a882a31b8ca68c293d634fa41e210939a50681e64ca81ce7e2503f91293ee40f882a50a92cb1028d96509503f912a6be4fb4ff7335881e0a8871a27f97ce9288b0e9ad440b91293ee4bf940e0dd932a0de92ca40f93ba8c7942a1f58ff620688164e6840a4f5540f91293ee4bf940e40f93ba1f5a31e50a8d32afb87e6938937540fe44a4fba31e50a8d321f892fe9a4939aafb83760de932a4b282fe206a372394903e228881e4f58cc23608c065066bf31f6aa35afbe44a22b93edafac7daaf9cbe679e66e323ba6e1938c1aa2f9818e77a93764bf940e0638be62998c3e5068d1a2448c62500c92e4d3e4e2359440b4bfa44a4fb93ba4b2827608c840a4d3940204b875e73a440b3358b9a1026bdf09f82ed3fdd2fe2998f7531fcff631f6bdb3908e4a3e38e3e2688945912e44aaf6652f0eea52e126644b9128d3eaf7932a333a88a8c2939a4f58292503941a073abe3244a589ac7ca763d88f6e36b8e52ac76bdfaf7a44b36894258b3c5621b0855d057c37227e815e0d9589b0dc89fa0ac8ce6219989a0d9a2ce28fa44a2736363335a361af7eb92af6cd9a50a6bd70378425ae4ccce96762fb1fe88968beab91af4c9f69396bcf38a8d36978415f057835daf2cdba3a36bc71ca8e4e9416bc327189b20bb6bbf29aabbb897a971aedcb0a3466bb31828ea236c85a9879c822137459787985958a9ca8a2a6a2a60ed6ad716d8b4e88e687b255895a28d8a3aa1e5eff) (ReplayFast.packedGroup 6 0x46ac83e43888420deab82a388a2e90781e646a98d25bd81c67a751ab46a96fe5c096fa564818292d483f2108d6a06b97064de91be0dea8e263f98ea46e98da20f88c665581e67a951bf35a81ae4de88425c190e253698da0a297d2384a1de911a1b263d51bbb0d82b60b850e3438a925044ca5e04451b70a4a69d466c18275e50e3438837ab1750e330888420798d6a06b90e251a94da4aaa8863418c3a06a943a765818253350e32108d6a06b90e24de970663698f603eac1e58250e32108d6a06b8d06342874e8c290e262798a64d8828a46651b331aa9c146ac1e6a219e9d468e74a9aa519f278919b03e9afd438d7069b39469437c3960e484993deca5a8fe4e2b29881820bf96ee85d41af06b8e2a27d90e243791b138ac1ae5834cb30d581e506bc1ae9ea8bc627d98ee46a91ae939a4b2af38b9a1fc988630880ce1f291b506be7aa29881ae63e8cb23188e2a640a6fe6374e2b9ea81ae27d8e2a3498cd662c8a6263e8cb22f187ca32587f262581aa4df872a0609e6538aca629ea81ae63e8cb23188bc61f28b662e698de04499023de970a988937d32cc9123468b6694398de64088ee27488c60448d528cd41af27d8cce349a18e46881ae8b68c8646f91ba38a41af27d8cce3498b9a033a18e2c38bc61fc919e46c804600a8ad646681ae32c93b9467cad222d919e9df93bb2fd87ca1d4a8d146cccce4ee8d25469e23e99151a346ca18e27d8cce3498b663188a6204489f63338d262f191a646887ca92cabce2e68c221fc988203391b73c58752902411327488c623b811146cc9f63338d2646c91b64ee68cb1cfa4859eaec2a318a7aaa38a8ca58398ee64098de63ea6ff4df88c6274a6fda32e8caae08a2eb20cc3a97867ab27dac822a08a2e9eaac8f333a5e230e8d259eac9f6b208a8229397b6b0a8c6258394de63b99022768236aa18f7e3e08f5238e937e9ea81822878326b22cd5a24b6c870bf9031b20ec2a21c83760d18c968c7960e4df970a62598ee29987d698898f9b0ae3aa86389f63468b66583a416033a50e640ac2a0dea7b60bc822a03898ee8cf98ddb0ad90253798eeb0a98dd943e3b6a3380a69436c7f0a69709b1eccd627342f70bd87b5b1dc82222a4977295897585bcc5685b6c7320b88a9b1bccd22e08d2594fe5f68ea8b9a334a6baacc517f0388102033a3aa2e6a53e22b4ec745f82cd1a8cec61a8500b0a39009b1add4a74d84367496c6720e88a98d6e35a1786c6313687b5965c08a9656c5f20a88a9b16c182a764d0f2d98c623436c57325826db14c03e01482ba18e6c4f27b8d25b12e0b2119a095b11c756adf6c4310b84a125dc9d225d63833268c8a8e0a925b0fc80eb0c6c3b231a4d1a0dc5cea0d6c3702988dd73fc23e95d4f7b58398ee03397b60dc81aa4df812e63e81823deaa1273f9cc5ac0c2fe276ab01aaec28eaae4edf0a3900a3b7a659b0cca661f58f75b0bc2fe9326c2b04082368cf6c2703f890db08c7ca06096edb07d8b663a490f294890db06c0f6930588f08c988d987e61e2256c1736598f9b04cd964df63570dda355abfcda263d6717366a715a19ca5aabf671736899058fdcda25c1627b0bf93ed7f9ca62988588f08d988d7f2c28e03ea2157f1c0fa62d5fc30bf828a8fd5fbb0df97b57edc5f6af15faf0729fab23ba395370cdc22255ef30bfa6e17a6c5f6779cc0624f53774d8937693f935d2dec0b223f810a9c58b79776cb12973407f01fa279376c2163765dd7085a865773c96a01d8daa3fb5cff32587f13c7cace32b4b772dd8186063929d2ddd2c205f94512cbc91e25a956912fe95e2fd424f3c7817e06196a102ac4e2281ac0a12f9dd67738b22093a24601680aa0238b2e13b9ef27ed9cfe07f8b767f1896a4bf898e27b8bf62af8f1e77683c62e79fae3409fb9776cfa60638c6e4ec4fa731b92e53c7d41206393012ddcb221b183d62fd84322b3a95e32b8cf22e689623c79fb92cbec0a12f9dce775824e02380aa0168a062c884e27789cb22cb9df21b183d62fd84322b3a95e32b8cf22e689623c79de52cbec0a12f9dce775824e0239cb202a9de21388a062c8a2467688c622cb8fa610c8c3630f9dee7798b3633e8b75773ddda77384e67715ddb14484ee7e05dd731f851a3c9c4ee7ec4c7f77784ea773424f1388a06a50ac0aaca824e8828b2f77c86aa7758c4a0e38b22138a2467768bf677c9de22bf9da225a88b22ec9dee2e8864e30f9de633f8b3631f424f28184e2a508b22891ab2a12f84ee7f19ef22a98bb27f0824e258896a2cb4aa7138859f2c88bf5093c4be13b9fae1aa9faa2818b22138a2467bc9fc61938216312838e01b8b221388bf62e8a20a7ed88b22bf8daa892818e0938e0630f8aa62cd9fb912fec0a2819fa677484fa7e1a20a13885027f484fa7e18b228919ef601b8bf6b049fea2ec9fe62e88abe7f6896a12f92fe05f81868928f26383859e66a868e7f3459f19386aa09382167f244bf7fa9fda2bf84fa7e18502)))) (q (q (q (ReplayFast.packedGroup 6 0x23b815e277883e40f81ae28980fa2418f323cda1de9118f4a9688d7a2f18d9e470ac663c581ca250893a301891263b51c3564a8f25be4d9f057883e0dd8d965c24cfb2fea92906bca2606b903e05789de20f8cfa08a8d9e27e91ca5838a62060a8f29348f46038a4460bba642b1f4d9f057883e6244cfb057883e4708cfa5ed92ca537946a36783762f152cb5ed815e20fa8e20dc8bc6367970933ec1ae40f88ee05789de20f91ca5838cfa64051cb365815d33ee3e60608cfa98e51c340f91c206ba6423d78f4a2dfa8f29049605470c83e470960e0bf91ba06b51c329a903e0578d9e06b8bc6990ab823d7a57e50e503f0578d9606b903e5ed8a6a20f960e4df8d7a2f18376ae0970a7f194dd40fc15e20f81ae231a3d106bc15e20f81ad35ec15e33c883e9c54a27057883eb0441af36598ed057c83e28981ae05783769c58bc5057ca2606b91ca470883e6418d7a0a6815e5b0a71628c8d322f1883263a883a62b8f1640f98d935eca2606b94da636937a28981ae63a97b663f89da03e8d7940fe1be63d4d7b28981ae5ed98fe2318a52582818293498f506bc9f606b8d7a40f8a8228c8d9a34c8bc6b1988323c592ca53394ca534a1be53052cb20cac660a6835a8df82f202fa53ea09503f5bd81ad35ed6fe0af89f606b8d9a2f192ca0d1ac6628c8f1620c970235e95fe57e960245f95f135ec9f635e98e2633936e6399fca6284d7b0af81ae366834606a903e63498d64da8c0608d818277b8c3635e517f34ca1bd40fc2be06b89f636683462f1903e03e917e4dd503f06a9cb291781820a393764dca21640f570304ba7a62e6a5e60d656ff06b97b65bdc376ac156eb0ac8cd688b4d7b06081aa7689dea09d8d523569df21b29ddd289ca2635e81ae5be96f63668a5e2f195925c0a8e251a930e06a96fe278818203ea4d2230a896a33a6ba32596ea9659cc21d7aaca033570335e81ae3668bc656496f65be970223189d261d837a4c3818284796fe318a63961dcd7a5bd970227496fa2319592297946a25c8f7e4c38f52a3c96fd4b2cbc62a0ab820d14d7b06b8d7aac198ce06b95fe0bf92ca0dea8e24db8a2a63998e26289363274935f07198754b2d8ce53389e257f828a0bf89f64db98e203ea0654aac0fa0719afe9578b663498cb6417e74236b8a165bc4d7b35e81ae36681ae29c8bc6417935e4aa837aae092ca4b7936a28a8a4e25382fe274936234c93723308292a63535f2f1905e06b8a7227d82be0d18a824b292de4da8a4e4dc8d3225382360bf89123e4ab89417c1aea3892de4aa9372417ac324d7988b32590e39438d19417cd3229882fe29c881a35f8f16a6fa69238990024d74d7b06b8a72417828a438960207195fa27888eea7ca8fa9578d7a2858dad5f0c75673f50e306b905e0a289a206082fe5f08e42385815a0d0a64a06b880a2f1828a438822a34b98d1438c1aa0af89f66229da229e90e2a25a3b62c9a96e72b81fa76b588b27d8232623a3b63259889623c2360af90e262398aa86b8a815f0c1828bf8f4a92497c20ca822a356892a230a89663c49a329882fe29c8912a3e96f2a9289a23908d6e3e358830bf91bb9c097c1438c37e21c8345417d05e57e91be634505f41781aa5808182438ab0606b50e3534837aa3891ba77888c663c505f9908f6e3948e024178bc63d7a2fe3d881c623b90e20bfa4920d287ba99e50e306b8a7250ea8e23fd960657c894e2748cc20a48dad417c1c606b89f6202aa7299d834a03382fe57c905b335a5f1289ca265c14d2f278a3c9289d60a4de98ea46f98f520fca2620f8bc63688d6a06b960a34b8bfa35a81ae20f8bc6abf98da23b8c223c581ca2508f6e38085f690b98e934bc83e2f18d2e289905a4178a7e36890e14eec866a5250e335a81ae20f8bc6abf90e2536837258291be8fd50e335a81ae20f8bc663680fa43888c223198fe261822a58287ca46ac1820c98e2e38c8e1a37e82ca224a765438c0fa2788d6a06b883e2f1aafe297a4d20609609417cd2e2a089b6ac54d2f28b8d8e289883e2f18d6a06b8d2e216a3f5416c83e2f18d6a06b8da263a4d2f35a81ae20f8bc6abf8da263a91be5824a2720f8bc635a81ae368937920fc83e46a936920fd1aa210930e46a90e2210883e0deab82a388a2e4bf936e46ea41e23181e6a219ed520fd3ba23b883e27791aa4388872b1783464b792aa0bf8a667f0828a4d7936e2448d2e2898cb67bb4d2f46a936e4b78a6627a8a6a20f89de4388d2e2609c5e2308d5233ea33534bd1aa416905e8e04a2729d8dae9578a26a218d2e90753bb4dc91ab20f90e221091aa4ee89dea498c223c581e6627a88662094d203ea1920bf9601620d1aaa498c2221090e24ee883e2778f160799882627cbfa5bf946a23b81ca03e89427378f6230da55a3ce96fa7b69d8a247aa59625cf863dca9fd620d1aa4ee90e25bb94ce46f94395bbc1c623b828a97097d14eec8425bd98d257e98ce46fca5e244aa96060a6223d1ac89) (ReplayFast.packedGroup 6 0x9b050d32768a5a3908b7e459aa85240cd9a420890204aa8b68c290d2472926246387665bb9091240d08204a89024828d9a4868cce618ab168f3863a2fe91d20a19ef243e50570bf8349240c902420917204a925629987ca366927e9889091082c7c60824903240812a43a8a661f2906298891d9240c12a1ff8292240904a445a9fa443490304a81ce01288ba00f81ee1ff829221c88b60bfa17e390a1de8bf8f0629987ca366832e908822aa25890221ba89e7b8490342089f604a8cceac5907e2fea5f641593ee46147a72058cc21e9815922edcce420802e01489f673792320dc911a09c925e3669efa27d9cde04a802e01281a2240ab9222d927ea2788ba76e5efbae490d1497d11a419a44a410904a41e873e0a3a38a41d5233733908227d8d9a2a09cde04a925eae4923229a89024265ccf42088b600b804a00f81a27be906e48a922244281827c2837242a911a04880faa289ccd7c2d06e48a818222d97b6a289de17bec376012803e7f1ac760785d0f11e846e7485cb317d893d497c29a012803e497529b1f988a149cc1c67be525f22781e294c52431fda64947ec1ce9d15173333a88944ac2360b448bb08c88ba47e50cf0a282fe9a050837c291724909082433912a00b804a00f9272068925e048818203e9cb229e837e0a08d3e4a651737c290ce00b804a00f9172077837649c81a2743517304a90827f29f0a433912a7f191720a282fe0d08e4a38f908249ca6424975fcb06d81c645c9fc70c493994a6cd9a4a65f0b04a9fc645c803e01281de7f2912a420802e0129f0a49c5fcb4209fc645c812a0de924244a927229887ca9885fc7012803e0dca40622781e17c6e3ce0785f0b0689199768ec660785d0f00b803e04888b6014804a5ed8272768910e447904a23180fa7435da376892fe8d39259768c8b608d9f0a76888c606090757c1d1224bf9fc64965efb07291457b6c73e5f45ed72448a62a8d818e96b5ea736592497a7e8969aea8cd083c1ca08351df17481e122ec8b608a823622e929119cd1de9d7865e19c9f1963ed8fa814a03613b9e051a5e1227a786965035e9f8488682503519b071919973fc28aa75528f3d18f72248928b354896d4a1c73a1808895495cd9a44c523322d802e01297b6424927e068a89e0609de1240c02e014804a00f8902447904a445910e0a3873e27697d203e88c6387920f3cfaa5947dc0fa5365167318a18d446c8b600b8052a25ac56a33498f335863922ec9ee325898d04ac12a48c88ba3668da24a3928a33389f641fe30a967ac5122ec8ba4a3812a366923122ec12a48c88ba0a6a8d6368928922ec12a48c88ba25589faa2c920e45987fe446928a41fa8d5446c12a3689231430cc9640f48bf27c89850a0c31222f412b446812a4a2802e01492564309cfe4a191f6a6b826e31b82814a1c7e204a928a365a9124a3525704a928a4a1a6d6495528704a9d1a2b68ab6327883e483928a4a18c6a00b805247d827e09087367d6483f0de802e014a8e620f827d746ca6aa31503f27c903d495cd964a351df9d7a796196866e81f463b27d8639229c492ada412b229920e04a8ab62b69d9632ba6ad229c12a765802e2b680522ad827e22990c29ed8cae90548a7765928604aa4fe47d412b1f8812a0db91660de88a62089d19462c37a22b412b8c7928e1f8911a765928600b8052430827208da69a483812a31889daac98f7287787e29a6920e08da69205691de45988120dd9f0504ad0c200b803e3468b9a462812a49587460409ce9765c8b67659e2b325a8cd737ccd67375d9722d802e014a896a38826d737c2b218e52672748c7a860507f4999cde41f5d1b012833e00f81ee47788b68d29266495928641f88c6a8c5cff22d822a08da8964a15cdf0a1911a9928e428bf82fe22d802e0129c5e06081a208aa89673792860ca90c1737c286717822a060a64a390a2fe22da8964a19cde77888c64955cdf0bfa4920de87ca48c5c5f0bfa5de992590728e89cd63ed8fa14484fa83058fb79284e678a58f72efa7c163ccc6ab2158e369b9faa6a458db7628d0676558d75ec9a867f99a91634c1c637ba42d633c9e61d89fc162bea460c9519f0a2919d62ac18e05f9415629cbf289b58a32c68ae1627cb2a93c589322888ae623c35616fa99d61dca6e2448f9228957e707d9cb15f0c14e9c99ef95c0d61e58888c658a56ff313a97a32756f709f801e99a560f02fa06e07855f37909dfe1399e21536c8ee2318912a96a49624e54d33d48925532c8ee9baaa59525d4fe36594f951ac6c6a4f537f4df949603e97e54dfc0f603f94ed4dedd163549d193eec3862cf8fb92f3cbce1378ace1925377125a68e129537338fa5f94dbc73e1d094d94dac0fa5f052cb10ea0fd472ccd63c551c3230a8f140fc2662634f1727da5f1367cc968ed4d7b06d97d9289cf4624b489f0a6a17920fc7e2227415f057883e47298dd06bc1aa778415f057883e06bac15250c0fa277828a6bf8d065bb41af)) (q (ReplayFast.packedGroup 6 0xfb925f15f9be9496c95202e80b66c89abe9eb924e6ff9af6247a249495ca3e28e87ba1eb524f0218956257814ea8e524b254895e48ec2de09c5233254895ea93522b6d882c66b652236d782c66b4521b6ae82c66d2520b6d482c66b0520716f8cb110fc43e01986860b1a85aae651f713a9e79142d1f61429e1e1419e45142c532142a0bd47dde56833850284351ef47b851214884ee81051ef47b9e0e1399e3547bc4f21459df547ac5121489bb1477e20a937898146ed1ba68c51db2c6ab21012e9023419c6100fc03e01281d919cc6821e08671474c9d25ef51bb3689a8546ccda236699c546bda42466cd966914fff366942d1a0cffe1a0a76e7c7868a7d9466b19a940e84846973669a8519ac66a1a54ab72c38ca91a0cffe9db867a1a09f211e7c91e2ad44b72eb859aa03a21a12d479b1e78799465de5e793518757c918681284ee80b518714484fa82e517b236a616940516731aa9fd458c14e03491dd456c2dea61a56d233ca5a50a406b01a88cd2adc0822ad5153017a815452ca5ea455147058988d44ec9e2971512302095f525cc9da25c511f27aabbd19dc676775510f276ab2501fcafe01f4917153a77505bc16e2454bd305b8bd143cc5b688e8abe9f050eb00ba40d432d19699950bb00794c542cca5eaaa50ab294a539428c826866509b33aa351424ca6a61e507b3d9abf941be2e292450673348b4e9f350632aa8ac23348b8ab138cad410c2fe94a441b106872140fd51e08d96513c7de0236bc5660574adb021a2b12b4c8828954ab72c1a7220e04aaf174a7d5249ec022ab89267df4aaf1128446b1a498f144815d249c45e7e7445b1168926865847a11d9d3d249c45a74da09611fa0b1116c926116844a1139d61116c926752845a83f492711184561149d5522dc92622dab3611184568164927249ac4a117846e8274927808a01e11ea02522dc43611092c920fcbbe06c463b2ab8f1d0abc39a008804a05882ad0a0cc6e61a412b07388020d2402f04a863a0a0883e00b8da222d48bb17dac5922dd06e46f9229014c3ba874402f2b68ab618e8cf200b8ca232787e2746828220f812a22da89608aa67201489e62498912620907641888ee0738a1a43340530bf904246e90b900bc8b6a33828220f863a04a802e01488ba0de898e36592929b59eee09fa601263c63a0a0883e04a88ba22d898e275837a0bf8c6a932a01623191ee0de883e1f8a00a1f6ab6e46b498f27582fe93291ea9b58d9649848bb22da8ce22e90b2263925a8da907522ec8b6a3388ba2b48dae42ea36a41e4daf22da8ce49b48bb22da8ce9758dae22e802e22da8ce0148272231a63a7dd818208d904136bcc6a22edf06432483f22e812a44388ee0a0863a20f909a0a289e60cf8a6e00b804a00f81de412812207180fa9578cf66a98dad20fd11633c802e014804a00f9d1a40f911e20f90fa32e829244389d62538a6e23b989540fc8b63188c6e31a90f240f9121249d07a42ea5c649348bb24991090a0c8ba0a0a356419907f34fa499419c63a3689ea50a0c63a22e90660c4907e0a08926012803e4249da24e6509300b803e048804a06890aa48a910a41ba34e4885083272a59d0a0c286368837642a9206442874e8f5923a29a828234f9ea541fc8ba012803e41f885a7c697d541fc8ba419863a33ca9aa27a892641fa3be7a9507f0dd906e42a920648e922244280fa0a3a4f5419c8ba18e8cf20a6906627ea4baa6a506722e9053216a2dd3e4ccba0a38f8535cc9821b389852b4cc6a49b4ac7a86aa0285b8985263cc6a49648bb22e9152249cda218e48bb22e916e22da8ce436863a33c812a00b8ada0128ab600f9d1a32890a29a49162456905207781a204880fa060927272a48bb436863a04a916222e91b2456490331a9e8d22ecbfaa49917a45688ee2fe89122968c0645188ba090a69245248bb94ea92a8f9463b04a88b600b8ada0148ab642088ba18e89028c7917a43691624568d32765916e231831e3019146208a6be452827e32b8c7a0909f750c7e5fa3d78f4a298891229b88c6afba33a0c78925240c8ba18e908204a890245e8d9a4544903458915a23b89f6333a88a41f914697d90da414913a49c85f28e5463b420812a2408ac6263924a333a58eac5863a1fd8bfa0a1910a488a27a41b498f2b1908204aa31e44c82fe263927e49888eea3e9091263c2860a4898e4864ac735c8a7a35c802e01281a200f88ba0778f9228c8a2e35a812a2b1ac7630191da418919a43a4ac704a8ad22ad8ac64199eaa2fd81c6073a2ee4184ac72b48ac6b1d8c2d419c8b67aaa01a8049dee071891e41e4d7335c8f9304a890241b922a46f910935cd08204aab824468d7210290ca0a29122268926d35ceb8204a8d72426904a27681c644591f64434d73420812a459907aae09042276828a29682fe2538a6e2449186390815a99290669ab8c62aa18f7235c8f91461cd328ce5167ae0812a46f8a5a0bf90ba0a282368da96f2390a2fe) (ReplayFast.packedGroup 6 0x6d386ca70380a63549c05024dabe0009bbe2d3839627189b208a82c60bb9dda6ff809207e9b2245880a6701a87a2c38d5270340a715481a9024c9524bf88c64b040136fa845e02281920009bbe2549af601c85120e98e563998e5a3888dd63a780920299abe07f810e004a28e6ff401301c81920e98e663758f2a37a8e623838e56388808a00482c6041800a00381962318249004c7ba6a6894a6d381461b286ae7039bee0048fee30f9c05004c8f623e89662318196002801204f8106aea832e0b086fa3e2410f07fab5e043810a6c882c60039b4e1b286ae7039beeaea86ea1cfa29e15a8605029cb4e6fa9af614483960e8895a255848e03398a615740936bd80720649bea11785120e98e623bb9c021e79c026fa845e02283a2254895e27089b20af80926af84a60b19b4e1b282727038d220298d026ff88fe60c40930af9af60009bbe0e58a3e28d895625780c6174861e6ff8092015a5a605c461f2bc9af601c819211785120e98e663ca808a25488d64bf81821fa9605174c43e6d382be2bc8072064845e14483a639a8f023998dea3958e2202280026ef823608ba2726c886260249bfe25a9c0e1ac9bee1749c0a2cd8b6e1d3861d174c9c2271833a174871a0d5a8fd189c072064845e14483a63998dea89ca5a66c8408b06480026ef895227089b20229b4e1899abe1de9bea117897e700868a7038d2234099be08d964d1a2c08a6d3877a6fa845e06483a20009bbe1899abe25f868a0af91da70185162a18a9702194c52a1d1da175497f254848e5fd8236571477b1899abe0229b4e01e81920009bbe25689526fa845e25f848e9eba8425fd9bfe1ba8b0625a83b27038e622c38eee1de8ca925fc08a6fa845e6d3807a0649c02ae78e623bb9bea222dc021e7cd06224877d1a2dbea11781920009bbe1899abe03183a21a291da7018516033855e1afc086049468b70089c226c9c0e3488d025fe46270229b4e064895227189b2038846a0b182ee52695161899c0e25aa9966ff462706489b202289c603882ee6d382c611a949a01e80026ef83a24769c06a9f8e66375868a6bd86be6c880b218981051afc0e20e58a3a28d91622f5895a2558952129aabe2ad468b4769c060e8817614b85d7157815d022c95225785d609f80a61a291da0229c0d1a2dbfe0649af60e89c0614b891e1579885022c19225482760af895e09f808a6af846a0299bfe2c185d66bd80720ec8e623bb86be3998dd637a868a1fc46bf21c8cfe1df468b25484e26fa81fe041810e0028196169c8c64bf419319386861a286566d39c0e6fb8192700846e1759af6257897e1af9bfe1699abd175c096ad845a74769c060649c0223f852e1e741932c3ab21000c002064867a1959bf61e09bed064c43a25485a63998dd60648b062be8b022bc9bfe7019c0e700a8829eb9af66af807202d8a8604182c634a9b4d064c43a0649af617586f26fb839e222924e6af814e00087826fd83e60e889c626c9bea12588866df83560688096a3f9b4e0bb88220b194a1222c43a1699b2200085d61bc9bee1e09bf63968e9e6fa88861438582182462707e9be9175c1926bd85a63958e2239b800210e85d61899abe02d83ee2a5888a6c84a9748e81e5189c5d66fa924a0fc83ee2a5800e02e86266c89bee0e7924d492c5826c8a9a648ec3566df45d715a83f20fb8b3e02e9c0a1759b21222c5826fa41931698e623bb8e56388800210e8192492925a703923a1ba888a33f877548edb7e06480021698e56388924a1ee83a2496895e25692566fb864a1b9808a2549239496c0021698e563888192398924a14992566fb8efa1af9b4e0c8888a1f746bf254895e02286be09f52571ee8a3e28e861a1ec524b6fd924a6df477b33c8779492c43e6d387826fb86f23f648eb25a92fd10fc952257808a48e419316988ea6ff80823998dd63958e2210e83e62549abe02d8a8610f81066d382be06482761b286ae703a7a26fb419305d83a26fd8526155a869051c952064819a051891e42a92fd23ace6637588ea6bd924a39a8f0210e89524959abe9eb9c0297f8b3a8af9c0d495c07210e895225780b62a1843e0419b4e0af8271492c0920299abe6d380b610f8a8707f9be923ace6a3c0843a254809e2a188ea7004c3348c9b4d2a1c9520278b3a2db8d0297f9c0d169c5a610e8952492400310e83e625489c2271872230c800239c8e5a2a1924b2c18afa6ff9c06a209af69f485126fa4a870008e7239689c227183e61c88c32169eb9a016806601e9abe6d3924a6df400327089c60f9872230c9bfa1bf843a25485a63888e56000a50a0fe9c022a1ab9a02080666ffa7ae6af400310e895200080b6ae6ab9e6af8b06700a7ae6ff45a302e85a20fb4c331938656ab19bed169dbfa1bf843a169925e0fc45a74959bf66fe86fe10e8a961699bee189800e49845a72ce9c026fe85a670286fe27089c60f9872210e895a257839e19286ae1ac9b4e7038c32ae99c063998f2a4969263))) (q (q (ReplayFast.packedGroup 6 0x208afe22c81422c5838a256895603a81466d69c5a02886b62eb83aa0f6827a7094147020800213b839202280ea10f8142151857207f81461ad9b5e6dc888617441470208392022800203a84ee10f8145174c57a4d9457328f8a3a9f69aad151c3922c5895a25584761119aae6ae80a22d398a60f6443f1b0854a6d69aae11d80cd03ac4ee318807622c814225489c626c822a25a82ee10f86aa15294d603380ea11d87660d19ab103ac38a6b39c2671680ea085abca0ea443f26c89c608a82ee13b814219389521b6843e0c88572577945a1519ace71681fe0ea8ddeacf4547254847648a84461d19aba1c3966110fc9b227182ee2549c466b4922211d94b1094c96a01d800205089520c8843eacf8de638282520af812d10fd5de17c8126a1296290f7c2bea56408330f80810eac57a9fe42c307d812602f9b1509ecc4a042ce863ec8b326294083020a86205d8561020c492a1889521b086aa15287ee04280827099c3a6d59bc6704891e25a844660e408327089c6042871e124808225a9b5a6d49b6e2479b4a11186f2601410b1248b160e489c22718b4ea08a842a1e85ce1c64083a1884e212480760008142254808260e9a2a0189b526db85ee3f94083124895227089c62479c1e71580821c79bde11186f260240831248b160e4895a2558b4ea088ae2305a879018cafe254983a8929a2a3c68daa39f9c1671585eea0f400325480026e5810a0188082a1888a69eb854615286c61b086aa6ff9af67019c0e6fc9b4e6fb8afe77340830009b96042843e70383aa0209bfe0f7827a0b043df0009b96042843e7039c026fc8d026fa847a26c89c234885d26bd80826ff8b227018522247983e0f098e90b0c0026e5810a018843e7039c026fc8d0226c89c234885d26bd80826ff808e0f883de152848670182c22479bee19799ad10fc95a25489c226c8b2a1b1843d0eac0026e5895a25489c226c86060ea9c0e2ca843f3498ca90eac0826ff80626df843e6d3896a3188606700895227089b26fc8d220ea4607018810a6fa85d26bd9b7e10f9b4e0209bfe01d9c022bb80026e5895227089b21b186aa7039bf23489bee25a847a3408daa613a24a0ee818663f45d30009b96042854606a43ab1a38d0266f427b25486c223a9b4d020c0026e5806b25488e5018dbf26af810a0009b9627189b20ea9b4e0bb82c60189c0209e806a6bd809a1518082aca950a1a39c0d01ac0026e589522399bea6af81fe09e806270080026e5810a0ea9b4e0b189b227182ee11d9bfe01a88fe247950a701868e4769c0d09ec0627009abe0009b9604283aa6d382c626c89c60bb895227086c67038d22340860656040636af80026e5810a0ea9b4e0b189b227182ee6fa847625480626bd827a12294b217486c6703860725a88e66ff45d36bd810a0009b968d78e761529bfe701891e52a43ab254895e02886c209f427b6ef80b60179bea07f847604282c60418dca09e82c26fb865a37642c3256895e27089c6ab3864909edbea11d810a0009b9619386aa3769bed018c0026e58b166af9bea11d810a27089c626c809a151ab7a0f8a246122864e1aa9b4e0bb9bbe1c79bee01882c637680b61bc8dca3b894c204185fe1dc410b0009b9604281461ae9c0e3559bf5064c6ee3fe8fd9051ca3a28f87b104fc3ba057410b0009b96254895ea9e9bf6257895a28e8a3e1ec864a1ba87ae207870e6ef810a6bd9bea6fc88866d3867e0c89639042dbea6fc888611180026e583927fb9c06147810a229924e7009b222ce85829fb410b0009b960269bea6fc8886254895e6af810a09e9b4e0b1867e541410b254895e27189b2af740a72ceab39024c586a9a408b2d08145020c952029401325a891e63940036fc83a20009bbe0e581920049bf66fa8886143845e0228b4e0208e623968eee3a7810a181856a04f9b221649c0a024814725689562c298c104fcb4e6fd9bea22189528a7a23a1ba848e1dc9abe0af82c66d39b7e48c85560d1410b6fa813e6c880d26fd8886042856a182413f07d81fa6bd9abe043c0869ff410b2d3842610b848e1ba9abe1dc81fe0af82c630c9af5020dbea11780126fd850e06483a60ea80822be9c05022dbea0049bf614383a20228093156815d020c95202080726ffa8826bd408b0229abe6fa80126fd850e70083a20248097155815d024c0026ef80c66fa845e06480126fd850e2bc83aa3988eee02181220af879d022dc026fa845e0049bf614383a225480e212980ce024855623fa8826ff40136df9bea004808ab02843e6d3807a064845e0e98e623bb80026ef80c60218126048848e0af8889022c0126fa83a22549abe025808a70084a602480a723fa60a6ff4093019819211783a63998dd60009bbe2dc80927028aae6c8409714580a6701408b6af806611781920009bbe0e98e663ca8dd602280926c889562578396034814e01580966d38b4e0299c062bea75a4589bfea1e88d22c3896a703409302c81fa042408b0228092) (ReplayFast.packedGroup 6 0x12ec01619d807e12a895212e86b61aa9c6e01888e671a46b731886e613b868f1fa815d12ec06e01f84ee050864e15286aa1a39c5a6ed847a0428e5639a8e7e3c0a2be2a484b91a3caea0ea8e863978fc60ed868a6e7454b2ba9c7671183aa7ef868901fc4ee05084aa1939c3e70a83aa3a18e5e3f19c260429b9a1b19c421529c362cd8aea01f454b1b19c420e58b4e1228b16018a87a70c854a87e468b2cd807d19dc01619d88866d69c262219c5a0c8806e21d88861ee84ee05084aa05d864e254857a0ea8e863a38e5e37aab3e89c81fe180a7d21a286ba2399ace7189c4e121808e094468b6e985566c685ca57a467713b814219d8b4e1a29b726da857a0ea8e7e3a680826d6468b0c8806e1ee84ee05084aa1938a3e28e87de4068ef63bc8efe1ec862e15a857a15d8e5e39f8dea6ce84baacfa8322a281fe0ed9aea1219bb519dca3e1ee84aa1938a3a19d87b218b901a15a857a15d842e0349b3919dc7ba13b81426dc857a0ea8e7e3a680166d584ee12a8a3e28e87ae18b8676208842e10880d210ca25a6c546770059b5618b84aa28f8a3a1eb84ee05d8bc68d983ba108842a6d685ca0319b166ab8476896401712a8a3e28e861a00587ba1ec465f158815d189c4366f24623256895693546072f68bb2181461f121a821151c8e66f543f311186f22cf83f110fc44e6eb441f0f4815d005c4ee0508016107843e6e79b5a7119bca1b1856e718867689084ad10fc01613b8142193807210f82166d6441f00584ee050864e1079b5a6e7806e085843f8a9a1b612e441f0059b5a0e8801618684ee050806e085841e3ae8e8a0ea861e716441f085806e18684ee05084aa0e28176193867618a8fda2a88a9a12e8e8600680ae10f841e0ee83c6711ab2a718441f12a86ea02b8a3e28e841e17287b510fc39628f8a36255895e05c80560cec3ce057401718684ee05084aa0e281761938a3e28d8956257801610f8e56042854601b8216187867618a8fda2a88a9a1ba86f21bb84ba3a1801a02b80f20e58b560ce842e10a817217380560f19ba5187c38a3af8eba3a2a13212e84ae2e88a9e15a856e36e80ae1819bce6e49bde152815d181c95a25583962d584262b883ca1b78b1a6ec454719384ee050801610f8e56042895a2559b5e6d183921b185463ae8e8a84c84ba12b9b6e2e8856e2c89b4a174cb562b845476dd8c4a19384ee050843e395810a6d18e9a27089b29e88622a029b4a1ba9b620cea8361739b1610c848a0ee85768968d221d0987110fce7e38884ba12ba3da2a6856e188862a1ba82166c5833a6d2401700584ee050864e6dc9c76085843e6ed810a3958e7e38884ba2a6862910fc4ee050895a25583921b19ca619d8ec23ae8f023a2a13212e84ae7278ba22a28a9215b8b222b89be22d39c9601fc47a3408b6d005c4ee05084aa193895215e83aa3a18e7e3978e9a224801601f9b5e0429b461b19b7601888e66d9410b01c845e0e9407f3ad8e5e13b81420e2864e01b821619d8fda18a86ea1bc86ee2a38aa20ed801a02b807e10ca84e03cdbce6f986c66e4407f896807e6c69b926e985ca8a7401713b857a05083aa39f8e9a22480823a18eb63978bae0e2864e0059b6a71b9c9a01b82161b1862a6eb8a8e117a169020c47a1824017312867618a9b6a005847a2cd8aea3408f9501fc07e12283ba0f19bceaca9be501fc0cea1383ce6f3946a6f940772c58a3e28e8082018807612283ba01fa2469f6407f705895227089c626c82ee1519b5248286aa25a9bc21c7953101dc06202080020508b160e2810a13883da02889b227182ee2bf807622c864e2549ac270585466d482c61aa896a52c9c120858daaaeb807e38180f2369410b01880820008b1610f810a0f680a226c89c60bb89527059b52482a1f5042c3920228afe22c81420e2895a255854a7088bae15186b67048c4a04284b9151dc16706895227189b20bb9b52482896a0c8945910fc082018895227189b210f82ee6d49c16707920a2cb443f020806210f81768b3443f2c589c626c83da02882ee03a9b5209ec95225a94d663982c62479c5503ac9526b980126ab40630208b16000895213b80ea09e843e6b9891e01883da63980a225a9aad018dae6247817601d800205085628b386aa1fb9aae0189ac510fc17600084ee2bf895227189b207f843e158a2ce1aa87ee0bb854611d85d26db896a0b194b1174c4ee01d81422478baa87f454701d81427159b5a709891e018c96a018443f25483da03380a211d9b5a0049c5509ec0020ee814713b815d03ac00213b80822bf88b2050839225489c626c808a03a843212283ba051827a08a896a0bb94d60b1921a6ba9ab215b8b3e0ea83463a1873e36c83f109ec48a10c800213b814209e86c26dc9aae12d9b4909ec48a10c800213b814210f8bae0ea8e9209e9aae6ae86b63ee8c4a6b1427b13b814207f827910fca3e28ea7da6dc427b12d85d22219bcd051dace71684b66f240eb0e4808a00084ee)) (q (ReplayFast.packedGroup 6 0x37a8196092807f2efa46d005c07e0059b5901fc016003800201fa7ba1fa9c4601f832222380ba00380020e6a7ba05d87ea159808a00580721388136042825219387de0508ef5094c43610f410b193810a6e483a63988efa22387dd04dcb5618886e5042c4322ab83f901fc10a1ee832204d825202e800e000817612a856601f44ab0e6808a1b986222d583fb6e484666f6425314680ba01c80161939b2a89c8de6050ce5e9f49b9d04dc01602e8072146800e000839a050843619383a63968e9e04d9b29051c51a057414314681766c6a2723798db20509bae029c44e02941431ee808a36b413707d8582183410b04280161fa9c45042c0ba005898e6e740bb00380020e68bca09480161939b5a71480ba712810a71185361e286c69ee81427099c626ca9bca085870211380a63acaba9042c01602e9c4a6d6800e000851a0c8810a9ee9b2a07d92dd042c39a2f28252714895a25583ba0f48ae22d59bca113857ea1f95c102ec00e000839a2f282520059c526d6895a255895e1708786711851a0c880ba0ee83d20f38ae22d59bca11395c21609b2a058805602f9ace07f92d902ec7861708bca0e6895a255a7ba57a9b2a1e585821b69bca2ca85d1005c00e0008bca0e689c227180160e8810a138851a148a7ba094814617084de1e1879600c81366d79c726cb9c6e70a860601b847a0e382166f3871e16080ba02986f2473a9c5051c01628f8a3a05186c61ae87a9094c95a2558b422c58ae1051c9c2271800e000801604284e2146852205183e61c8844626c8892347825271e9c662288cfe1bf99d9094e7ba1e28c360944387341a901094c9c226c8d1e27183e61c8838671f9b366db9ca270e86fe168813a02e806e33f8216485a9c5051e7ba0e8839a256895627089c626c81461e281421c680f26f19bd26f78d1e33f86ee2c89b1e162a87e64941471b69bce18b8fe9042c01600380020428536057414327089c6051410b005800e0008bca0e6895a255810a2d58ae20f28b2a8c1a769042c01600380022f2839a25689560428ae20f283d22c58142033410b005800e000839a19389562578b42050810a6f39b4a15188860c8806e3bf8efa37a8ea689c9b1e058a7ba0f3805602f861607f9ab9042cb422cc8016057814200380020e6864e255895e14f83ba0f384ce130805602b810a02f825212a9b5e6da9b6e6ab88862b981fe01786163a88fc636c8dd22db83fa1d3810512ac9b227182ee0c89ad248881fe4a9425326c89c60bb89c2570943615f922a1e5871e57286f26d582c66b1410b15c825212e83223bd8efe5708db237a857e0fe810a1ba879612a42536cb825271b45736c582526da44ab57295c21bc85826c94143111847a6f6410b7199b6289d9b31005c00e0008bca0e6817605084e212a86e615980161888b322d5849a22d86d20038002193862e1e585720429ba26d19b926e983221bf95c915cce563988e6e3be85461529c6612e9b61152c57ea0145476f39b4a12ec88612dc3221f744ab1fa8141094c1f688c424b6db891e6d9414300380022f2839a27089c69ee807e1e286de05081473fa87861c64143005814212688b614491ea0519b1a1609b91051db92256895627089c61ac8b1a6e6871ea1f86f25f7407f00380022f2839a1b486e618b8fea005814201dc5121469ba1005c95a255a661003c176005800e12a807e05140170058076003414312688b603340771aa8075025c7ea2f1407713b84aa01d404b26c89c2348847a5788d02012407f30d856101cc07201b9b45018c47a6e740170059b56003806213b84aa05d8c36197406312a84ee018807705d8c36175406325489c226c86c67099c4201a9c3201d896a3489c3611e8d0261383ba63f400f00584ee050864e254807e02580621aa86c670f9b566f19c26710857a2eb83aa01b8b3e1118e861658db23829b26a01a7e270b800e6e1889a0d5837e0af824a25a88e670c406301f801613b81420189c3e70a9bc615e83aa39f8e9a70988861118609018c09601f84ee05084aa19389521ae81460ee83ce12d80626d69c5a6f29c620ea8e8636c80926b382522399c4d018c07e02584b619388860189b726f8856e406406301f809612d88861ae84ee05084aa254857a0ea8e7e3a6808212e9be66f6806215144bb13b807e02584b6221857a05083aa3a18db205183ce0ee84aa1938446024a7e202b901a049857112dc6ba13b814212a89526f39c7671e9c46111854a12d9c6e6b480629eb9c6912bdc6225a9c4d025c07e00584ee12a817619384ba12b809512ec4ee0509c3e6f19b9a0ea8436a1b44af13b814219384ae6ed9b9e6e4857a0ea8b3e3a18db2a0187826e944af13b807212b8e5604286260e944af13b814239f83aa6f8856e12b407f00584ee050864e19d807e6d79b566dc9b5a1aa83aa1be9b4501fc01619d807e13b814219384ba1ad87721ac9ca671887426ee477313b814271d9c466e887430ea86fb8a281091adc6ba1aa9c79) (ReplayFast.packedGroup 6 0x6b49b2e07f8b79012c05e0028012005800e0008a3e28e895226f89c201a804a138851a042a1fa6d79c6e2c8813671a83da2d8808e3f49ad216c88fe1ea982e25a86b5012c01201a80ce0f4800e000853e33c805e002895a2548c9e0129b6a6dd8d026d6404b33c89522568c9e01883225778c6a094804a718406b01783ba01a810a057413b164a272378860d042c51a03cc52271c408b6d69c5a7119b2a0c8851a16495e901ac3ba017800a005800e00089be27089c626c81362d8a5b612182ee01a8146711406b254806a1468d0671b406b33c806a2f1834622b406371b9c463409c79017c00a00380021b1805e02280f20189c9103cc5362ef859d022c05e26c800a1b189c2348800e0008536004801625489be022a1fa61380f22c881360f68b623f4aade1f89856366982503cdb6e728896a721408b01786c600380021e285360028012005864e0229c926db9c9e70e9ca271582163128aea1a28fbe3f38e6e3888dd6aeaa1ba1ba9bde3fc84866cd9ae60b19151022c3ca003800214d8db501ac76a4db94c1018dca23409c55017c95223985222f689b200286c62708d2200380021e285361ee8012005805e018891e7229c8270c9c8e7138ba62cd8ae60e38c4a34091c63e5406303389b22708d220e8895263998ea12b80627299c9a7239c422e98b362b98faa2fa88fe3f59aee39b848606680f1018cd02042405f26c89c23489b6a0929b766d68d0263a400b0048016003800219389c626c8c3e01a800a14d878a1b1a8620bb806214880ce122808a6dc9aae6d9824a2e9805e09e408b27089c61c7813a6b79c32713808a6f5413b254891e63994ce25a84ae0b19aed018c9b227182ee01a89526db9ae67219c3a7289c5601b896a0b1abae52c8e061228dda6f7400b30f806a0048016254800a124a862138813a71c9b5e71d9c6a2bd80622478fde050983a3ba82360659c45066c5860fc41971938a3a2708d86aab8892365877d04ec00a1248c3e01a801204e824a0c8819a25495de23195d104ee8621388492023801205083220b09345002cc3e01a8012005800a146813a6ab9ade6b98322247814104ec51a30f806a00481fe04e824a0c88195066cd5a721419705783ba4b6413b1468c3e01a801200581420c89b726db805e6d98af6018405f01781fe3f58fe236f8e6e37a8eaa02481961839b4a04e856a1228b4e88e9b15050d5d60ee95fd002dc726b49b5e71d9c6a14881fe0178af624780623f78fe23c88dd237a8fee065819a0028236041408b0b186f253040130038002022814203a8011091c542057401300484361119b9d050c01210d84466e7808a004844e1128446005800e000839a255895e0509b5a7169c566b39c5201b8322161808ea18806a7138af624780625888fe21318dea015a27202f9b29050c012113844a111800e0009ace7118536a189c51022c012111852271584e2004844a10d844610c9b9e9de9acd004c012003800202281421489bde064cbbe2a94143022895223980120509bde02283a26d2806e0059be210c864e6f58af624780623f78fe23c88e0a37aa24a03c9be60c886ba89c819a57f9bc66c781fe0f382460f79ab9050c08a003800203ac53e057408b0049b921179bc9018cba68a6401310c801600380021938952022806e0048062ab58b4e01f91ea03a845e1189ace9eb9c563ed81423999b3a7228dea04e81f62478195050c9529eb864e2be8fb62e98e6a36f8bea2479c4d03acb4e01f91ea10caad62549bb66c681423f89bb22e981926eaa7ae03a4193064827b2bd8be901fc39a256895601f414307d813a01b839a256895637a8f2a0509baa064a24a0659bba47a8b1a2ef8ae1064c91e30f9bb1050c9528a3406300481420189bad050c45e1199c5103adab611d9b9d02ec58e5864013022843200380020e6895202e813605080ea18780c60ed85b210a84c6ae8a1fa2ca819271c9c7a71a8522004419327089c61e2871903ac142003800202e813610c819209e9ad26b99aee14d852287e80ea6b7427b0508192003800202e8136022843227189b211d9c4614da1fa71882ee7159c4e1488279064c6c66b484767114143003800202e81360228432005839a193851a0c881420fe86ba2caaba20ed9aea6b99ac66b3847a2219ae2064aad601a9ada6aa9ade16c859224796210fec51a04d839a107aba20ed9ae63589aed0edc956257808e9fc42537248d62726414304d843211d847e0508322146806e1ae9c26714838e085aad601a9b2a0949c4d050c142718425304e80b289c88b288341433589c5504dc39a25689562ef8b222b840bb2d380ba11d847e714410b25a9c8102ecb4e02e9ae211e9acd02ec43200380022aa808e0f68956257839a03184ce015408b0228b4e6da847a6d6408b193800e000808a02e9aae11d9b5902ec39a255895e023861e03184d6015408b10c839a256895625480726d1851211984626da9aaeab58b4e9eb9b166d9813a07d8b060ed8e66))))) (q (q (ReplayFast.packedGroup 4 0x1a9b722b48616a069b6207f9b166ab91466d0406b19380120028072012805e0e98e5a3a78e623be80160038002a0684b671d9b2e2b4861671981fe6b491466e34063012868d017c04a005800e000805e05780621508c41018c04a002815e0059bb60179b4601c801200380026e8832201a9b1a018807e0589892a2a406322380625739b929b2a1d901fdba21b4849a6e7879616d888602e9ba501dc1f601bc592183406b07d8139017c00a012805e1a3817636b405f00280166d1804a004800e000807e2d39b920919ba20c8805e018dbb616195c228e89c236195e62238d7eaec9ba616f9b19017cb8601f404b00291ea30f800e000800a47a85126d184e2004804a0179baa6eb895227089b220f9bba345a78d017cbbe2c78bf5012c512002800e00091ea01d84e2005878a2ef839a256895601298a21b7404b6ed849a63d9b1a1649b9e26f840696d87e21e1878a6e99b9a21e86ee648400b005800e00089be27089b2002805e01280620ee806a146810a71d81362d8840663d84860229b2eaf09222164ac6e53e406b04f80630058012002805e012800e0008062033853e310406326f89c2138851a042a1fa6d79c6e2c8813671a806e0f68b6202390f2) (ReplayFast.packedGroup 2 0x17c556012e6d2057401727f97cd004c8468d8400f214a5ed002c0620058a3a2708d8619380120028072012805e0e98e5a3a78e56388800e000806a21c888e2209b5e71d9c666e3807e01d9b2d01fc5be0d5879621baa2670a406b19380120028072012805e0e98e5a3a780160038002)) (ReplayFast.packedGroup 0 0x7f27ca29501dc29a0dc835d01cce7601acb2aad04063028ab65)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14524141822477),(3,1792492405704369972356),(4,17135759089302),(5,33484271257),(6,7154040715702963204),(11,195),(15,26218151055),(18,12942391724172),(20,2291601092023177007764),(23,25277581452),(24,16035841395349),(26,4422057397507410580),(27,5480285985354817551),(28,4422057395356781204),(29,25543128217),(31,4476100595317551764),(32,5480075911661640748),(36,20218437193225),(37,13219554164780),(41,20217631886863),(42,44646445),(58,31854512684),(60,4258834878076049933),(67,31316581001),(68,4088545417140809),(70,7611458537465989),(74,10068167992557082),(75,44118153),(76,2995145783654937),(79,24337795628),(84,17209452206731),(86,19670830431773),(87,88108),(89,27291885190),(91,104107),(100,31854512685),(106,88205),(107,13492144867340),(108,32945591468),(121,45694095),(122,49901219),(130,2784038208944657),(131,9575584365814280),(135,12390349482628),(136,4403268670215775896),(137,47526547),(147,33317476877),(152,7755220623109253),(157,28501422229),(160,17070915098677),(165,7612284111496840),(169,25543392915),(170,6838365632402564),(171,13079693835915),(173,55675529),(178,19248976242696),(180,9857680237408788),(182,16309915047562),(184,21515020424),(189,4511883101331874970),(194,6626916073285685),(197,10492584982748682),(199,2201632750865519133),(201,19524392069132),(202,9998206727893516),(206,24336730668),(208,19657937923086),(209,7470928281763884),(210,19662099985422),(211,19662099983374),(212,10066995192540174),(216,1173570162493812407343),(217,25543127694),(219,50675353),(224,20075359784997),(225,16798746210873),(234,10492577332614666),(235,45656336921),(236,10280715587439108),(245,16860476166309),(246,15691170269828),(248,15692245060228),(251,10347922430381574),(253,5378642594998538279),(256,12048634286215),(258,33475831824),(262,8671255282409110),(263,30783392300),(264,15829952975015),(265,15828877659782),(267,15829952974470),(278,31182098473),(300,20492643227691),(303,8742592419293356),(311,16103756617354),(322,8316453928329261),(338,10351223251427879),(361,14578883004944),(362,20218434833935),(363,2787442124183145030158),(373,16240656586796),(377,8389780305698446),(394,21043474359826),(398,32945055924),(402,16654588274322),(409,8597929985124405),(410,16792832002101),(412,16793230977077),(416,16792828323893),(419,49637932),(421,17488064583745),(424,7516089696315008020),(431,22585610886),(452,66945719),(453,4263158245243418),(466,10915477798539807),(486,15146523655851),(488,25550742698),(489,4476813809827357),(524,13287462878874),(525,34291155639),(528,66945695),(536,66940591),(551,23530127001),(553,31320001161),(557,31182112809),(558,364222856911865520857614),(559,15146924716692),(563,2994939356789273),(566,59877573),(567,55675524),(568,59869828),(569,55675557),(572,60395142),(576,4403826385122011660),(579,4088545416614408),(581,31853726349),(582,3848347209169083053069),(585,11429486858281),(586,22829382010892),(588,25278367372),(589,15147331820165),(590,22962927864846),(591,1984368699292531217),(592,4262747667444241),(593,11759150042745870),(603,11970670340647492),(604,11969020128410137),(605,23380213666324),(606,11970670339852308),(608,16797136956100),(609,15147331848340),(610,16797136956052),(612,16797136145044),(614,10913279717174822),(616,2290613471667301393),(619,7642263195390348310),(640,558107829684531526646297),(641,31720030253),(642,22831403407884),(643,5118802502559740948),(644,1356409523169436475604502),(646,19733112458254),(649,14503395372340236),(650,33468268697),(677,8174409967803017),(689,1158975880639124333747885),(694,23130348169),(722,16042699105430),(724,62754447),(733,20412903437),(735,213845),(750,16318114931866),(752,2310300989856985726618),(753,25814925356),(755,460281298254774942449607818),(756,27291900075),(777,4602483407068946082),(778,4602202692570930850),(788,17281938999476),(790,17273063564946),(791,17212950832818),(799,3392699276957342220),(809,33350330548),(812,25681281679),(829,1989234463802587969233416),(830,29153897),(835,13246191481679385),(838,65399016),(843,9856644067895313),(860,7755433906367141),(862,48053775),(864,13449173917031486),(871,33476143764),(877,31869458603),(878,7298155903778819076),(880,11791239753003056),(881,221977),(885,207625),(894,217873),(895,164625),(896,221969),(902,215833),(904,199475),(906,1389399799974607377),(909,219933),(910,221981),(911,217935),(915,10102389892739120),(916,221983),(918,201509),(919,203557),(923,199463),(925,26488164517),(927,199467),(928,201515),(933,2649091543630323393038),(939,31871060013),(940,157479),(945,10033596720490504),(946,215861),(947,548644145078153740825620),(948,159513),(950,215863),(951,2289766986495570449),(953,9857678894709273),(955,204601),(960,208745),(964,10067203499766801),(965,65399977),(967,31724750988),(969,3392699266219923981),(971,1839195711235432463),(974,215881),(975,217929),(978,213837),(980,217933),(981,219981),(982,23380884732441),(985,196431),(986,11687544348772364),(989,1659510224232135193),(990,9998210889430041),(993,7444104811786046486),(995,7516303143849202714),(996,3811435706829984263705),(997,567737355584182770225186),(998,7281940867342173218),(999,199535),(1000,215929),(1001,12385776842768),(1003,11084387859484),(1009,203625),(1018,16448427742887),(1021,17139654553241),(1023,17488064578064),(1024,19523452548121),(1025,2092665373828857369),(1026,10915890115400217),(1027,813190677333598021649),(1029,213885),(1035,211839),(1036,4087236378506265),(1038,5639276526051854),(1039,4582000870678620181),(1040,9998689913027089),(1044,66928281),(1045,19662099986958),(1046,33476931241),(1047,1018473647945519507741355025),(1048,17144093698217),(1049,33480855193),(1051,10103214249882641),(1054,26334344286734),(1055,66940575),(1056,66928279),(1060,55912589),(1062,15898807721622),(1064,6731161883663384),(1066,3805763695317524),(1068,22825220463116),(1070,15965644468359),(1072,17139789556377),(1074,1125715986284631447641220),(1075,10068165572442649),(1076,10115471698573849),(1079,60904099),(1080,65398997),(1082,4494257380993346694),(1091,23380213643801),(1094,33476150936),(1095,55912585),(1096,2960444330364965),(1098,5047133657292880409),(1102,2784586084132881),(1103,435270455049298007042056),(1104,61984879),(1105,13148413566601),(1106,22825489685009),(1110,11083871228548),(1113,23380884757065),(1116,66974383),(1118,17144224000197),(1119,4473854447873583),(1120,9857472864203286),(1121,11704359481389),(1122,50690201),(1124,14868008937993),(1125,4402419562538360844),(1126,8951424841197632),(1127,3664613341934097),(1128,4421283068725254309),(1129,16934037442198),(1130,711372695799484916232),(1131,8953901445326912),(1132,17488080306740),(1133,1015996528710318306318),(1134,17488083483724),(1135,5439181568529),(1136,11694759893809681),(1138,65367721),(1140,11970670339856969),(1143,7755433899018901),(1147,8315216172442157),(1149,2180107440857894114828),(1150,10071468406488602),(1151,8774124707282998),(1153,25680495247),(1154,7434091261878297),(1155,14959416074078216),(1160,3807662936205324825),(1168,19679414073878),(1177,2995696216324634),(1185,5766898775895069201),(1186,11970189304310340),(1187,7425175206881432644),(1190,50691245),(1194,308769770451665047999167605777),(1215,55617552),(1226,17136699139222),(1229,4602061611485199522),(1235,11724795279358012),(1238,8740318624148032),(1239,1172956300338697876497),(1240,1172902257143169430545),(1242,1533938095216669201),(1244,29220562311753),(1245,6415535634976902),(1246,16799269720072),(1247,6133646028710409),(1262,34288004767),(1269,9998210895723034),(1280,1127344864968114206732),(1286,11016496290955),(1289,10103764011989530),(1316,3811381663634458186262),(1317,8953896334547992),(1327,17070931634704),(1330,558107830107708484234248),(1332,14959690683811852),(1334,1588263179654536200),(1336,3284965693323506222),(1344,8738255421866553),(1391,3500503231391665284),(1403,4473986771303296052),(1411,23397998217),(1456,57753753),(1465,3068225480511735821),(1466,17135757513375),(1467,2784589441151505),(1468,10068163423644689),(1469,7471479781663887),(1471,8953906156906678),(1472,14591901064220),(1517,109216),(1518,9893138809500692),(1520,45686413),(1521,34273585814),(1522,1293724757577654612497),(1523,33484288183),(1524,9856648229432337),(1525,25543126158),(1526,48053902),(1529,2887238926039522824),(1558,4475042307978357278),(1559,5639138527158799),(1560,66972735),(1561,4475042307978095134),(1563,33468279455),(1565,1127200186143159366668),(1567,28395928567313),(1568,2784860963088401),(1570,65383093),(1574,17548074106521),(1575,32939009701),(1577,8530935482505890),(1578,17471670336013),(1579,812739575612828821516),(1581,2784860963086856),(1582,8812267649982106),(1583,16866929109171),(1585,6026877271363302417),(1586,5848275627016),(1587,8322178365977),(1588,7424717049151896081),(1589,2347209635997030562321),(1590,8172551312514060),(1592,1201770756955664563839502),(1596,4263158239476249),(1597,16309646347919),(1598,6696735056362541),(1601,17281662946454),(1602,14592727389828),(1621,8737697581244943),(1629,4473986771714353718),(1727,960818743487814443528),(1815,1389292250501490705),(1836,1984368701574232593),(1846,8809175001684634),(1847,17140191948447),(1855,1126911498020117295633),(1859,5779596979229192),(1863,15965241806889),(1910,61180557),(1913,2290613473953724945),(1922,8175715634696237),(1930,33476151477),(1958,2290613476235426321),(1959,28639844517),(1973,1948339903883655706),(1974,5046604515971968017),(1979,66972865),(1983,16792827275317),(2001,6626916070092853),(2003,16317833628297),(2004,8316453934626861),(2010,4402208448917826077),(2018,33604322970),(2021,31181586473),(2026,1425851701871780366),(2027,1425851701876505105),(2029,307526753255511417435153),(2030,28638788760),(2032,3100080156195353),(2033,50675342),(2041,2784864855931409),(2060,1533938095213525529),(2075,44111497),(2082,4439649310553493671),(2101,4402139599398264877),(2119,4494181231324600905),(2137,39131786),(2138,10280714513697284),(2140,4474338760936452153),(2143,19662508932637),(2144,2092772301066222106),(2145,25543124622),(2146,17132664728712),(2147,66974452),(2148,1587239527471389704),(2151,66968766),(2152,16380782795406),(2153,8989152118129817),(2154,174877),(2159,2292126543291641391),(2160,17279518606498),(2161,2125489690048142591130),(2162,65386656),(2163,33073499286),(2165,17553049614495),(2167,211743),(2168,147217),(2169,8246431608559242),(2170,12674635214932008),(2171,156453),(2172,171853),(2176,1985390081043893316),(2177,12674634408284199),(2178,101029),(2180,8670227165942407),(2183,5478597685923043368),(2184,10700247591835688),(2185,17075373435059),(2186,16860746438821),(2189,10383794401466408),(2190,15828877659791),(2195,10383794401464336),(2196,10774259543598631),(2199,15147331818117),(2200,9855271826630664),(2201,13353362459780),(2202,185137),(2207,12389946041485),(2208,12393570708109),(2209,151333),(2211,61188293),(2212,2162420405463482451098),(2213,4476100595728869524),(2216,17131724417160),(2218,13219553959595),(2219,10700385030789160),(2220,23130348164),(2221,2236207379967984883362),(2222,23124581002),(2224,8951419473791512),(2225,4403020863482958982),(2226,15903245291158),(2228,33484826837),(2229,33484810933),(2231,49888921),(2232,147229),(2233,10104245042033684),(2234,1659615777616837140),(2235,17205819169434),(2236,8989158572917922),(2237,34273585817),(2238,729819441732654226975),(2239,213789),(2240,8812202962793610),(2242,130743),(2243,12004201134830612),(2244,2092772301059929108),(2245,33476144821),(2246,9575444504648712),(2247,66974401),(2248,174873),(2249,2092664754139312662),(2250,45172365),(2251,34267545238),(2252,215893),(2255,3665026206672904),(2256,62509165),(2257,14864923570824),(2258,65383072),(2261,50687647),(2262,1145012002746276721280142),(2263,16035842445477),(2264,17136699140758),(2266,4087232486191633),(2267,12528158519831),(2268,19662099985433),(2269,8775501788309145),(2270,17553176739999),(2273,13081981577898),(2274,1533938094002418198),(2275,4602449325162325154),(2276,4494221511301360290),(2277,1425851495713350158),(2278,8989158971638946),(2279,33484812393),(2280,8989225404431522),(2281,17475179919384),(2282,65398953),(2283,8777913827689634),(2284,3100011436192793),(2285,64072340),(2286,13080233319535),(2287,25946046102),(2288,59869845),(2289,22586135172),(2291,130735),(2293,4263157702078998),(2295,8326479624729),(2296,4257460769869019665),(2297,3665026206698516),(2298,45665790484),(2299,29712021682),(2300,14661857919129),(2303,217903),(2304,196399),(2305,41759374),(2308,23376050819604),(2309,65398935),(2310,9997661133613073),(2311,34291155631),(2312,11263473901919785),(2313,11547632702624264),(2314,171793),(2315,9575447057932814),(2316,23380884744733),(2317,164633),(2318,14679869131602452),(2319,57753241),(2320,24609382054),(2321,211791),(2323,144145),(2324,168729),(2325,146193),(2326,19661164658202),(2327,12530044393485),(2328,9859944751049745),(2329,11002643238437),(2330,9857679023157780),(2332,2127673134846066202),(2333,34274890911),(2334,34290919640),(2335,22967089928774),(2336,28389473532438),(2337,4087235848452633),(2338,4087235841634838),(2339,15147326323864),(2340,9997661133616145),(2342,34291150495),(2343,5912387944550011400),(2344,33481125529),(2345,1082836231631411208),(2346,26488166565),(2347,34291146399),(2348,8989155074337442),(2349,4263160801694220),(2350,48053913),(2351,14864787778708),(2352,849633063622406318088),(2353,34267545241),(2354,6058736368154),(2355,14868009003144),(2356,850138279326084241416),(2358,14782736811439116),(2359,32927468181),(2360,13357122403993),(2361,34290913496),(2362,2092913037880341012),(2363,33065624735),(2365,4263154077150216),(2366,5911824787363367944),(2367,11422951961),(2369,19662106279450),(2372,276136600307031751799606276),(2373,23932512403),(2374,10281058111080964),(2375,28391763361297),(2376,22962928651278),(2377,923491852253352173572),(2379,1178105532474941407317154),(2381,174925),(2384,19589218446350),(2385,8738252460667415),(2386,19657938711054),(2387,22962927866382),(2388,9859949053882897),(2389,9857678894707208),(2391,14782874519350286),(2392,558107830107708071881742),(2393,17075374246100),(2394,12389946037892),(2395,20440224390),(2396,14679866991487556),(2397,1533938094001367048),(2398,11687544077956620),(2400,171807),(2401,19737274520590),(2402,2356472129819651091470),(2403,66974398),(2404,12389946035844),(2405,24199113353),(2406,577200282387005836646937),(2407,66972831),(2410,170781),(2412,26480808582),(2414,9857681042977288),(2415,15147331783189),(2418,4187095888099100805),(2419,59869837),(2420,11694761639189004),(2422,9859950664497689),(2424,34291184366),(2426,3500961729889246852),(2427,917894696594268122326148),(2429,33484788377),(2430,22967089928777),(2433,17133874524820),(2435,3811453721503374023194),(2436,17133872687239),(2437,64334021),(2438,33350340276),(2439,600638190020214928398),(2441,8597925937834525),(2442,2291221944675339627037),(2443,2356472129819114222606),(2444,3536461239548154380),(2445,11794198721500172),(2446,2092772303622670348),(2447,4088820294521356),(2448,11757019470249489),(2450,19662099986966),(2451,1533938093599765516),(2452,62229124),(2453,15692245060237),(2454,10071464107322385),(2455,19661164658193),(2459,33484294825),(2460,50690223),(2461,9575174464872974),(2463,66945711),(2465,8596000726852111),(2466,25953398447),(2468,50686639),(2469,5766898775895075376),(2470,50690231),(2472,3898511326529268870),(2473,1587452352362197524),(2474,16860476164740),(2475,65398967),(2476,20437602950),(2477,16866929110707),(2479,50691253),(2481,50690207),(2484,12942121703469),(2485,34276207257),(2486,8316453904472613),(2487,5848685621782),(2488,1015996634262360830998),(2489,19662099986969),(2491,7444104398663094806),(2492,66633232),(2493,13288402138265),(2494,1984368425354149402),(2497,2887520679655385105),(2498,13081980264109),(2499,22967089928718),(2500,37033097),(2502,25946046099),(2503,10002611217642513),(2506,4601179248298640532),(2507,29712021674),(2508,16796187963538),(2509,8740386001479320),(2510,17075375794355),(2511,22963466046478),(2512,2649236575264828042257),(2513,10071464107324430),(2514,15147331832453),(2515,16797136145029),(2516,44898948),(2517,37558921),(2518,51715725),(2520,12514204334605),(2521,9575447057932808),(2524,6624298947344396),(2528,28494080647),(2529,28494080651),(2530,10281059185872421),(2532,38607498),(2534,61180553),(2535,17139786148505),(2540,16860746704530),(2541,25944206484),(2542,32123213455),(2543,31198382761),(2545,18281157157),(2546,4402422312391178288),(2547,33484820633),(2551,4494256693794400930),(2552,10351839440555526),(2553,16036916450468),(2554,16242135882409),(2557,20493314316331),(2560,34270697119),(2564,17477312729116),(2567,16035036089990),(2568,15828877659785),(2569,22587708038),(2570,8953898756243502),(2571,6767365232016911),(2574,10280715588487693),(2576,31320526473),(2577,3825818751481446430),(2578,16378768200327),(2579,16036109831814),(2580,1533409089457764889),(2581,4150115183787855494),(2583,15691170269833),(2584,31317904009),(2585,2994940296313369),(2588,16034767653517),(2589,11567326368388),(2590,4295746193206367394),(2591,8531072653024930),(2594,66972847),(2595,15761099545228),(2596,6062573710746125),(2597,55937172),(2598,61922921),(2599,17483252431941),(2601,2995145789423133),(2603,17132666303124),(2606,10071464107324433),(2607,8315212929194508),(2608,6146150981033273356),(2610,4087237056412185),(2611,64072388),(2614,22962928652814),(2615,4475607460997318804),(2616,55935641),(2618,16937125227663),(2619,33065617046),(2620,11686650724760081),(2621,4258024414541537325),(2622,1425851493430864913),(2623,23395376773),(2625,6885977045511994415),(2626,25280464532),(2627,22592426628),(2628,66945724),(2630,55935647),(2631,4475042306634838036),(2632,22185844361),(2633,66968769),(2635,16380782795430),(2636,1425851699589295121),(2637,17075377134292),(2638,28388538203665),(2639,16860475116164),(2640,16310720350852),(2641,11760318274625041),(2643,32939018893),(2644,8668436842228871),(2645,33350342356),(2647,33350342324),(2648,16310719302276),(2649,4582073167068590649),(2650,6627123442307724),(2652,55912580),(2653,7614279934628007),(2655,8597930390147732),(2656,16310720350869),(2657,37031556),(2658,295536007888346133676176406),(2660,34291182829),(2661,55675561),(2662,14591117535241),(2664,16930540702873),(2668,39918217),(2669,16860475116173),(2670,33350314147),(2672,2183831177381321289),(2674,4475924120346118292),(2675,7516303142908893722),(2676,55896645),(2678,1118583691246050316),(2679,12599196731528),(2680,55872021),(2681,24609382057),(2682,3875716219019788),(2683,3465180459479367737),(2684,1425851497592925201),(2685,62236869),(2689,171805),(2690,6133634352569372),(2691,16241330047116),(2692,4403012946757696012),(2693,15147331820170),(2695,6415521649802780),(2696,24609382061),(2698,9574622286846984),(2699,19728936737800),(2703,10066998415078414),(2704,22984404015689),(2708,16317309628629),(2709,15829951401615),(2710,11546531981461512),(2711,9997661808900634),(2712,49903779),(2713,4583128694715855381),(2715,16930540701334),(2716,19662508932622),(2717,15147331823748),(2720,8811239537973892),(2722,19661164658205),(2723,6415116852556313),(2724,9575169089870860),(2725,14536584854256145),(2726,23529860238),(2727,9575172178977294),(2728,2291221944747435305100),(2729,242182544929079690695019524),(2732,14863981154327),(2733,65399013),(2734,9857678891561489),(2736,4582002374314059807),(2740,15973968859784),(2741,16034633436815),(2742,34291184303),(2744,7444104811782878742),(2745,17144231348952),(2746,12385231608848),(2747,66974446),(2748,4473986359383850527),(2749,33468270233),(2750,19679414072334),(2752,2994939759442457),(2754,34290881177),(2755,1082837881437034504),(2756,20484589639183),(2758,5156593958729039374),(2759,3091958432413905595406),(2760,32943220404),(2763,4367803924678794914),(2764,8178604277584548),(2766,10351221367918095),(2768,4422057950488651924),(2769,5849893581334),(2770,2995146723179033),(2771,8985233631560350),(2772,28395928590921),(2773,29763594102796),(2774,4263158245243404),(2776,28367202948),(2777,16035841395332),(2779,50682528),(2780,45688463),(2781,64326285),(2783,5848685621768),(2784,57770649),(2785,23391443593),(2787,19662106279438),(2788,66974367),(2789,17274131786894),(2796,1024948944796731330063),(2797,33484298981),(2798,15147331823753),(2801,600638189952170999322),(2804,66974440),(2805,15832234676391),(2806,1356446416869584292819982),(2807,1996073756165868687492),(2808,2356472129820053744654),(2809,4258022341267708428),(2810,4258022341263768076),(2811,3876132708717076),(2812,19526677969434),(2813,45956761),(2814,22967089926670),(2815,22825218890257),(2817,50691225),(2818,72237),(2819,32677152940),(2822,435012128997090793891857),(2824,5173374634584978449),(2825,2093335253306593809),(2827,6058736369181),(2828,4267729238553),(2829,55675541),(2830,850138490570293909512),(2831,1938788913527321),(2832,4187445390123274374),(2833,5849893581320),(2839,66945696),(2840,8812267647360666),(2841,25949978783),(2842,5851894029242888),(2843,65392344),(2844,25952083616),(2845,50683552),(2846,8775780294815382),(2848,34291184361),(2849,4087236379032089),(2851,34291184344)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31792,get4 s31792 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31792 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c8d3226e955e2a08a2e4bf9576244a54e86f8f5e53d8f4a8bb914a535477b01a9486102806a0bf955e2c0957501ac06a1bac8260dd88a901ad2fe01a877a102ac5e22a881e1ba89f62c2858a21e82fe2b499fa22b87ba16346eb4bf840a2ab80fa2a78b09162d7ae5e0979e5c7917e5d5438f2c3937501ac77a01a889a102882a4bf8b0a1ba881e20c887a03e8a9e27dac6e1628f162e6a3aa332ab320e383ba32b458b5b682fe1624a9f2c498b62a7487b2989a5e5e08d320bf9cfd1bad2fe102887206a83461ba818217a87da791406b4a6806920cc0f62c2883217c9de65e78ede67e48335c798b665446eb5c791be654406b1de883222881aa1f8827629e89f6b1b88720d1806a04b86ea2e691caacc483322888720d181aa10292fe06087e221e8a7a20c487b4bf8aa210248331de8d3e1c49eeea4988322708c121358c36a2f876221e477bb1d8a7a1de8b331f9a6712cbcc36735477b208887206a834622887e22cb827601a812e0ad86ea3c58b9a8ea91ca332ab422c6877a13e406b10292fe060887617e806aa6697f608c9cad01acf162e6a3aaa658cca01a84a52cbc40a8f392fe2a8cb0a1ee8aa27f98b133659a892c3c01ea614b0b29897ae6a382fe73f9fe63538a270608a62244aa962894b034bf81c67f9a6421ee8f6e2288e52abe4aff23b81ce46d4afb1f69e792bdd7ae682aa8a6574aebaae8ed24024ae73468cca32b4ad30a289e229d88ee4aa4ab707188ee98b4aaf69a8d966994aa70c9a4560844aa35eb8a9f36597a92a1ca8600d84252a6cbda9fa4a8727fac6e97d8a85292c8460a88a492a3e3761c64a8b2c58b2a3484a87109a822007abdd292d32a8d8a375271c28a200a649264d7563b9973920cd9be68196b65eaac3e656482f420a32d12dcd3e12d440b102979220b9a2a21083766a08d323659a5269fa1ca4bf8a3269c883267b8cc2b1999460728c06204907a360482f3669a821029792368ab9269f475320bac05102c9c669f840a264956a5a7875268a89c669f82fe0de96c22938a2a67b9a720a496f2390a2fe410ab6e63949c7264956a1d49a2a0de96c228b8d966a0883690792fe6949a7267b994626fc9de0a4a65e32ea741264d2fe69c9a52071828a29d89e203e88ee957899269f8cf641749930a289e203e9afe2d981c627d8d265a78cb69d0a54912dc312216a59e12da19d1d4d26e3689a7e49a8d9a6a08cce1d4956a27d969e1f28a666188f7692c99a91d4c9923689a7e5a782fe4bf926e49aab0a8699a7260e99aa96381c61f286021d487f698749b327da4b1264cd9a6a0498f0dca37a90f497f1cf8756682986e67045a316894a5256c5ca88e48fb25688f9259c16e1e6495b8828d71255e74a972494b05b8a4923ee74a477a93e26448f72aea9ba12b48eb27e83720a682e5059c0d626f816629248d7026ab6515dc7567d1424b1f29441065c24a065944915bc56e15d9eb9234ca321ec488b2548936aa048873138ced21ed9721d3951521dddae72f82c6790483f8329e52140a1091f7e1067938502831452b13b851a83744f71d085d9139c4e614a84f61439fa514adf8613a9f81139df927ec84e67f445070579f5214a850613a851e8104507817850680a452b7d4a6da14aa8f513cc4f2057479f1e787de790851e79a47df14c851a840479f83d9e66148a1491decc423fa84991dcc28a4438f72228a1de490476b29491d11d0c02ea1f470300a804e09ca9091bfca6ea73450b835850a7a084ee839450b14684ea78f44f314284f21bf84ee47d46ff13ca0e21469e3513cc51e14884f278946fb00d801e09f46ef0908a5aa30a43113ed1ee13e46eb023a8629aa8d191b7c24208c958514bd1a226044ff061964113ec4fa13f852e5b944ff77e84fe78746db31897cd1adc6b677f846273046b7117847672d46ab0108026067465f1979e491a2c02264246771d8823227998ad197de861459e05189caaa959421f091821e8c046231f9815d187c4c2057461703e96d1183c0429e446075ed827d174c7a231687ad168d4aa23194b1167c63e3174597165846a11da059165e0fe118a079163d06e056458b5b6980a4bf982e60e98460a4a93115fcd3e8e84573adc96f5151c8269bd454308aaab113ed1ee817a0ce13e9e5514fc18238d8f5614de57a92444d71378bd20c68a4912ec2fe1c544b72708bc112be8ce8f0a3b512ac372a2b44671ef82424f5843f86aa41110ac9e23ce8e1a96e89050fec5c602f83dd0fcc6baa4f43df05881e10f2caf211ca1690edcc9a26243a734d8d3a30a93350e8dd723549d6d0e3e3aa2caab310d5ce26267a4810c8c1762f6855d0bbc46694942c3007a59109ec2321d7ac19094c9feb1b40739378071092c24208c9549091c02295a42178b28725066c23203ea4a5050c9ee0508c8e345419708f9679051c76208f8c727d6413b04e97cd050cb122c3898104ecb0e34941377ee8275042c3725ea40cf27aa29502ecc8e8ed408b36895b5) (ReplayFast.packedGroup 6 0x31895724b4818225895628b089d298e957d363e3aa52e95724b481822968962558a2c227480fe934957d2a3c24a2a38d9a472986e9ab8c624438f8238e82363638d9236987be9064da7502a0324d54d8f61087663634d93668a0325ff4d8f6109a5a50599b203fab7d2a3c2360928a8e318a8ca4438f8238e8d9a67d93de1f2a4192a3c24a3668a8d2e9c18e9174a8f1f28a8e2e999f64f799ea4da99792e9c28e1cfa4fe2fa8ba623199a12a3e3aa04b823634887ea36388ba060832638b8e1a8cc8a8e90499e922ed3de22e9409363d842696941604086027534d2308d8a5a36398aa0c98e2e386a3322a38d2225c4d8f62c98de22e98ed34ec73e1ce94b9059d7da05989cd34dc3ea705a9768254d2b338871d348d9f623199e9343ce2a66c401b0068e86ac44d0333d8132a29951d33dd48e5e688ba5e24cef4f093dea299331004c2a20044ce3273a2caaf54cab0c4885273644cf090903d089e2660a8862e089871e015a8221338b5e64187b1316e30e904440f10384992e9d572ad199b12a3c9da44a48bb0a3873e8e2485b33582a22a3424b22e87be2169052092a3ce8c28c5aa298ba5316c7be4cb975a5e897225e5872a1fe85f6072889637fa42d22ec85a4148c5a092973e4ef82fe8f3a30a655991aabc88ba66b4c9f23ba4469484c5b216a2f61f2885a414824a3168ba65d64c5b2169052092a3ce316824a2169052296a3ce25882fe85fa2ea390a1de08aa2fe3c1833205d824e05787ea31781824e7a4224d483baaa84c5f504994a17d81c20799ec9316d7224cb85f65e89796313c1ca8e58c4b23b978530cc9d24034ba767f93da7f999f12e4caaa2e4ab312c2c8ee8f9411b0978119216e30a09289622c28276540885a54682422588c7aa47485b0928b0a5408ba62588b0a09d824a540823634fa4ae09289623299f5a31e95ee216991a1fe9f552e9e546922a54608d8a5a25887caad198668ba95ed2c2c24a2c28ba61f2948a55e92ce7f9956d2e9c24a8f394fa55e8b7a2fe92ce17d893e55b4b0b0928b0a8f38c322e9975930ce3ce08d89da09281321cf82d25c88e1a1fe8f0e1f2889617d932d2e9eaf2ad24b0b092a3ce2de8bfa2c2992667f93da72c99f12c2c24a8f3885a00b8d3e0c49f8a96787ca3388cda2d8823627689621cfa4860b48c62385a2fe0c9824e0578ba61fa98a60f7a7822c24c17305888130ac2b25f14c17224887e7f548837f388827fd4beb29691828c889712f0c4de00883d92eae1861924ba71faa4752dec85a8674b733648d8e272ab952d8e59e21689ca5f54b5721683121ed4b435b1933e5fb8a265fc4b3b0218ad381b81a1092cad20924b1307285ad2c0c55a23585612b4cd3e9788cce30ea7cd269cad27fc45d7156a9b6158450715685050d5c4fa175424b2698b022c4824a96387f627da18e9398c622d983565429512044950d269cb022c48d3e9788bfaae4947251e9482269947d2c4e58e1fd8b3a08d89da3338f168638c624438f8237182d2333a59e8c296ca5d2a0325d34b0327d8cce21c8b020cfa48e28b8d8a1fd8b122ced0d29b94b032c08b1300b89f6863a4e692c8c622d990be42d811242b4b0b7d98d527d84b03333a59e00b89f63338f1692c915644da0324574ad32249fd126bc2d290da421269c242afb43570bf93d60d5a18120cc0e24dd47c73c1a4211c2c2fe0a2a2e65bc470724481ce98b89a6962424b1ef82491b8c86a8b743e71b8870656083e620c995a5ea88021c2a30a681873e0bf9a8a07387ca98785f64bf470b1b88a9e0f947070f988321b8995a3669a96216a19e6a28bfa4bf9cb210246e336883e720c806a69099361f1976e26b806a552828a0bf89e68c29a3667590ce073880e32e874e3908e4691ca6a6864a2fe3e88eda608822a06580e21c2870666283e6186840a1b8abf22f146e31fa83ba1278d0e1b847c71f18aaf20b8a7a12d4aa30728a6e279a55223b8e12911a73e3e449af01a919920ce3ce20c89ae2a7cd9a6a549af36888338f387c701a91ad162c1caafe436f1f1815d01ac58a01a88320db95b120cc58a01a840a20ca31e3fd96ba5988d320deac765a396aa86f962920cd2fe1628a760cf806a5ad8d965aea6d61c4a67e7bb88325a3964a32996aa079966232d8e3e2778c6e07188ee6cf829226b48334bf8832162c06a0db840a0de8a9eb17ac7616288ae4bf806a0db81e610281821ee87e60d781aa0709d792a7c81eb0149bb2e683baacc42f39d485590a7c29e0bc487b870ac622b8477b9d588e90d7d71e7f9995101ac40a01a835e21083765ae968e0c49fc68d5a3be06d966226e8d322a08a2e4bf96aa244a1be953962a3d7a2ee3d2914a581435f01a945a56c828a4bf835e58a877a5aea65a3928e3e4bf806a20cc40a5a3a6425aa477b070806a1028712a4996622fe96aa9978912961435f01aa3ce5ae835e36596b50d7d2fe516968e27d8ad25aa406b102806a1de88420c488260dd9fc68d595860d781b6)) (q (ReplayFast.packedGroup 6 0x7ee8cbe1028bde00ba5e22fe8c1230681ee0bf8cc654c955e53d8afe55d41ef8e4803a0e580460e69212431928247881ee1cf81ce8be856e7af47c727d87ca5f3861a21c89f67eea3aa91e87b72bd995e682985287787c51b7c61a21c89f69238a2e7ee840a45b916a52197ae5c787ca333a5e2362979e2fe8c1230687f6244a47a8e4973a1d582321ed8f0a1b7889641685ee5b647b7102a2fe0c981824bf46df5d5973a1d58f0a3858f5e3b58896264899a2658582251461b36689f6343905a21ca48e28baada28c9fba32f97ae56198520bf87ca1d997ce318887a670ac321b787f63b3861a8fba2aa1ed487b27d92923248c86b1b8879343cd9a21c89f69238a2eab69fba10297ae68287ca33bce2a4bf4ce342682f787082f62b84a031f28a01331c2fe8dc8f76392999a4dc99b532fca621024bdf1fda58d21ec62e91088460e588792a6cd9a4cc4a03299a2e926bc9ee323aae525fc7428d6443f325843d1a8c7f63dd443f905843d0b4e3928ea40ef01d80ed050cd122e088f287340ef366ab9203b8372afda40606d97b6050418b0dc97b5050d2fe65785f61029a8e7ea9a6903beb9225f80ee05087ca2999572558957e060aa1231882d20c9a49208a8a22a2588c214fa8f24098f46359a4462f9818a53742d33898e329118f52062914a537414325f80eeae48a66622814205eca661f2817a69699a269881821d5aa120c98c6238b8e323b28e1a3d486a60b2a8f245280f6448417b03e91aa27880fa66c927a49d9a7a1d588ee0b2a4c23848e163878a1e0c18302911a2fe3cfa54e0c9890624281be05e8aeeaa9418b244a5fa9538bfa06d81ca53f8852868414308a8232a2599a266c99ba230818203e89e293440ef29a8952ae489f642390864b487ca26b93c208c87565029416508a6f223b891203b93de33582b221297da05091a606d84ae1c9a54e318861a1a88f5d03bc9e208c87ca29aa3b20b48a020c183023858e1e32d8cc632fa2fe3cf81420c984ae0628c6290e8be22f7891e94480ee24149afae487ca4b4908a446831261b8c964f7a3b608a826a096a3aa8b5940a4d589ca27889ae00393a125feb924bf95861f2897e2a699c21b7840a060832638b8e1a0b280fa69a4a9bae4958625f8a661f292fe61b9a0a0a3840a69a818203e97d23858e1e8bf8f4a37ea4929d98a1e18085fe17d892e61499022a6995d059c3120594b133018b1110fcc9610f4167335816510fc266430a2a29e68d19092d7225e59e9a5e84077366824a01d843e3388a5a21c97b250b996246e82feb088f11316ca5a316443f3668ce201d824a21c942e65891ba17d843e562a40606d98e110fc23601d824a50b887246e81821f2843d338cd9a01d824a338942e21c91baafd97b246f9a91338c0760928872562823646e87ca50b818210fc43e69b4ba727494d92a1c9d292748db29ba60d100c806202972104cd1ca8dd89feb1b82a2335871a1c788462a14077366813201d824a100473b5059286610453765e97feab08da6647440327f89621008cd60a88536472a4a2005885a8dd8b8e211871eac88ce114dc4020a88cd627f801218b871e472a4a2005ac6e109a82200780328a881a21b286ce119cc3e3c7440314d82fe10087ca33b873a67d99ea11999791cee8a6343440314d8a5a21c87ca1008d021ff8ba621b88da1faa13e1ce984238a9355340c2fe60499f64f799ea36aa4912e9c9feb1b82fe296896285fa2ea390822a8bf833205d98aa05787ea130a90a1558562a2388e62fb8ba61ce918e33de3ae9f74ba708aa90a258a14225aa89e8e4a14d100c7ca27fac6e296a3aa318840226e88da67d99ea62c8ba6269cbe698f48db0bfa17e390815e8bf98aa0cc440327f8f16272811a8ea8c9233289c22e6ac6e437874200b8c428e48bee2ef815e02a8a7a2eea26698481161b3840122ec7fe67d93de220dfe668045371f28a5a5e693325e2818223188825b886023638df28bf8f4a14d48835e6978a23189d28ea8c6298e97a521fccd233298a5136e616aad88d904cc24a01d84da366813233589f63498d1e1f28b66318887eb219572558811255f487f52396e25e6a0325e2413321f8d02296896222082fe21f8d3a04ca17e1f294ba55ca2c2390a1de8bf8f060ccaa5e908817605794fea2387ea236a141220ccf65d7487f54e981267da03267a44db092807622e8d9a13691ca34099f668091be5d744db47288720df8b9a258a3aa21f89f6b1ba616437802e1f2a392136886e26ea00e348a2c1136c4da26980aa1a3487f21c837e1fd887e22048bb0928d9a47292d222e94152a3c18210f489f18085f65fa40772a389620dc8076227829a0dca43e28c835a36cc57223aa60658340770a6837290f8a320d6807628a89fe12aac6e8d180be9d5a8268ea86ca269836e26e85bea5a4daf1808d8d36ac6029158d8d369c73a0faa0ad0c8c4c20c84d934f787fa4e84d8f03fa7652a3cd9a2a3443f10f83252a3ca8e0928d8e) (ReplayFast.packedGroup 6 0x71e9c6a25a9b5d0fdce7e0fd4de73669305378d1468014ddf161a7e1182e26a182406f87b81fa01b4ddb2c7a5cd374d6225a681ce56a4dcb4bd85a716992f136fd2da50d80fa5744daf2df8769069c4e20694dab0729675369d2ba54f80fe5284617185947a03f9465364d38e0409339185c0f61854d8b362a82e07081ce4fa4d8b4c6976a0729711361e3a65174d3b34892fa07392e1348c1c20719625343d5aa56988c656c4d03231931d33bd6a6231969533ad30606196a5338d2ee0719675336d67e31a8559331d47e52188c651e4cbf28492b9316c9123164c5fa119765313c9fa3134c5b29d8f8e3908f5e6314c4f0a6a4bd312c0764c681825d94c271449f91306c18e79e4bdf365932d2dcc9f60ac96ea0594b572acac0d2bfe4560804af77f99a352b1d982231997d2a7c07605f818e4f94a9b8b9a549054c9520544a476069fe66074a1b7f99a39284ca024d081024f84a0303e80f660549c708d8a8d265c7e69a6417b0a38cc24fa89e223b8ee605ea3b1264c1caa3649730609819106ccea10643c30f08b91255c3c205749472778a1123ddd4e07c9ec9003c31200348bb9dc9e75227cc3a361489754988c654a48832968cbd21adfe610241eb21781ea21a42b70adac3623a487b08d8c5921ac02e938486710184f51f2c276a4747bf974a8951ede596447479727a8a6a24d81a209190911d9c086456473b02781a11a5c2fea3e42f70bd986504eccd604e461b34f8b550f2c0660f2459f350859d179ca5a25c455b01a967912fea222b14403160abb10dbc7d6499435f2c684bd0bdccf261642632999041092d03a61781fa5f9421729a89ea159855a055aa15054c152a85420b1d085e625f417bab88e11042c2f633a821503bce3ea36407f92a9e9d01dcda21f2810a01f807603b817a1029a060f992fe38a8d9a5eaa4c66a5410b01f807603b817a1029a060f98cee04241ef21a81ed04ac86a308a72a0d78b7101fc12a01f97b605e80ee1a5820a098837209287ca38a42631f28d9a03b817a01f820a04a86960608a6229a89ea5629a9269b873e0a397d227880fa385a4d28bf8401082cd9a683412b186807f1f2a3ce04a8d3e29a817a03b836e414873a09882fe38a9a766958a020828ab608a815e3368c5e1fa807d1ced9f267f91be5d6412b03ba3ce0db90524e780ee04a94110dbca6a21c836b12d9fb90a9c6ae1aca3b5084c0fa084426303b97965c885f631397a1092c0ee0da417b01d80ee05e824a2188a9d05ec24a0db80ee098802e2188ffe1ce82a605e473b366929505ed1b203b8076366958a08c81790d9ea060c942a75f681d6074831221782b229a895218ba2c63228c9a3384263217802e0ac8a6a0dc83660a9a3f209888f697a46df90aaa910dbc24a03b88621b7873a1ef836ea8891b11cec0ee36698d51b7c24a218861b03b8ffd100e5be0c9436b36697b1092c0ee01d824a69f836a03b824a01d83e65ea989a2a7436b01d80ee09287ca65682fe4bf906e3c4424b03b8d9a092a30a658424b1f2824a36680ee0da84026a1436b0ac8369100c2b203b84020da85f603b9a927eb9a6d100c2b250b836b339886692693ba291a8ea0da424b36680ee092a30a6a1424b04aa30a092412b03b932e501941e0bf88ee073812a2448a19092c0ee635840209282fe65590563908e4a8bf8e3e924994a695858a69d424b03b8249162cc06162453717da6950e9cc4a5e8435f09a825a97a41ef0e98c2503bc07603b89f607b835e2548a6a4388536335905a0a8a4a2469871e23e81421c8801e00c81a21e58782017453736687ca1b789f61d98952186873aa5d843e0bf88721ed889e21b8d0214d87c71ffabc51b7c61a1d9873a10f89f607988721ed886e36486dd1ceca6a27d88fa0bf91721f28d021ffa17e390a1de8bf8f4a3c1873a2988e2aa97a2ea0cc9422057822a05d8912a2588c2a838bda248476718682fe10f8872ac287ca22e856e079886e1b7876638a88811d9d9f66539fb666c46df4f793c24e894221ca81ce7b4456f97d8b9a4388c8e320802e29a843e5ed89f69ef90de15ba895186c02e10f89f61f2861a1b790e23208c8e1d987b65e6978a5e9889e7eb97251edcd3eb2347672a6904e8bc46df0798872ac2975e4cc97425e9886e5c987fa1ca81ca7b4461b18691725e693325e297a65b8818203f86023638aa637c822a3d291c2a25461b00b8a6a10f97b627dab0a2e6a5f68ea91762558cca323a97215be87e0b78c42129887e468435f366856e27d905a4bf840a1f2861a0bfa4923898e328778dfa3c486de218835d1b7d85236b9a69186e30a5eb456f36692fe10287ca15b97ae1868d3e978971e5e78bfa72c461b45c97ad15bce2a7f999f907bcd9a186887227d9fba1b787ca07b905a15b9586657985220089c617b8766393456f1f2a30a07bc6de0bf861a21c9fba10289f607b95862bd995e68287b6b0f8e42670a2fea97ac6e26e990107bc7c61b7861a21c89f69238a2e))) (q (q (ReplayFast.packedGroup 6 0x2f99ed5295c4ce0a08d96299941631a940a45988c63df8f525088912044a9c233e8921282cbfa8d0483b0a08e91051c2763298145133c28213393011d8d4124b393be52f92fe2948d32966467723ba201133cece0a0c7ba2958282a3897b60dd889a133867645187e629a89ea06a807e057824e1978a662828be620e973e52282320c9a5aa1d84a0b2999a8655b979666b881620682fe09e99f2652983e1eda9dd1d8d70645297a119dc4ce29582825ed8376a3887ba4518d9628281821d89fe666e867655f476352397421d88f92ac34a0b66c9572633979920ec26238c8e3a3d4902a282abfea748d65197d8fa197aa5236d44cf29582825ed8376a3884ce56d91461f9964e51781aa582807e09396921ed96ae03e913a5bb868672d44cf29582825ed8376a388d9651895ba5ac89425a5428329587e620e914644d818229582820de806a1338ef544dca560a0ab8228c883a01a84ce1f899ae69589d2b0b85465e54283295883a133914644d87e60a0455308d9f129c18d521549f0d0a0c282060806a3bdc1aa0578be63bd513720e8a5613391460a0818201a87ba0dd9152329827644d951a31e8242770513732982360c99dc276b8e260bda1de40681fa9524283329827601a956e66b828208d89dab0b9f120dd979520ec4ce295883a0de806a5a887e25938ca631e91365a488c6274a63a5ab51375a881765ab96927faa68607f8ba53bdcca677c9dea31ea9f698c999d20ec0ca1338a561ee806a5af96a25178d32451964e31e83ae8cc901e3598be61f99609133ca561ee84ce01a89d63bd9146365915620e8182275913692d99bab0b97a5455c06a66cac2e20e979944dd78a44adfe66984ef729584ce01a8c6a0de91463298ef636596965ac916692d8f7205da4469a1a8d920ee2de901829a20e85729ed44cf44a8a5644d83e60608d9631a914632982761339dc2454c7e606a51471f88a5544dca5601a8a5636587e23298fed44acef61028a561ee8d9655c904262a8621295c7ba295912a3bc967e68b91365ed8372451513759f9a2e6909136451ca1a5dc513759fa40606d9a1e68e88c6a36a1f2a3c512b2958ef2365968268c87ba44a9a465ed8372447977544ad68268c8182688a4b668f511f7f99a3d43cda329018f9a06d80e26888ba668f50d30b7abb9431c1823898f460c9a9e2a3c5023102998212e97653f7c2fe16341b3a5581b1066c7620664fcf27880fa93e4e07a33a3b6230822a3f3aa59295cef2381954e68b87ba59f8a561fa8fde6874a576928d3268b967e0608a622f18be64308fa268e8a56a848f52318902235950c368b967e55382362a39a1d3f7c18266382320c98e3237e8e2e38689e203e8d2e8c68ee6ac3828a06d99da5f68fdd381cef24268ef21ee89e63658e062999a3206090423e89a3e688aa1203ea4d2230a8961b299921d8ab0d42fc2a2469871d42dccd60a8871d42bc58a96091f9417c8ee2778a760a48cba417a55d426cd96554508f0f996b5422cda23659775421ccd6420e39e467507b071906e37baa9d41bd87e35fa51d413d9ca65f9a1a0a387328c94fcf91482c90e9e5465e197a23f383a65d689e234b8a6e1cc8e126b28f85406c2fe0a29019410c2360c98e2e8cc8f5940fcd9648f4fb30a38ec53bcc0763bc4a5768b914a68e40cb2958fb1030c9ea897812203080ca8734ec727682363b1832540ed9ce1d19819406c9da3de82363b1500f48980764444fff5db807656c4ffb4c680764b54ff75d880765694ff34f880764bc4fef594946209d81453fad9861cc99d13f9c1c65d14fe3a7ba1713f7d7721d897293f6d59a1cd959d3f5d35a1f24fd30a282fe29682365ee91813f3d78603e932d3eec15a6744fb791382d53eac6361c6494b4c0960a5a8914a5ab47931e489493e6c3723ea4dbb294ac39300cdba3008f993ecca5e1024fab27ea345202c80a5654fa30f985593e4c0fa5e24abf2aa8abd3e3cbf206a4abf2af8bf53e2e90a8e44f77060ab0d3d5c9ee3208d153cac0329ac4f2376d9e7225a9e81176c8221764e0b2c6abb523dce0a23d4f1b161a24e0244f134e280764b84583030a211029c58288d80a53c3cb2a3464f0b7869e661149cc53bfc1965414c1b2f98c193bed22271143df03483dd364d37e36492ad196c65681a865a7c7465719586867d2446f11ba08274a848281c446f3be846a11b9d693bee14611c9d5d30bc9ea23e4627a55862630b4ef75a88d965a94ef33688eeb36696bd3a4ce923688ffd23dc8f67914ee351880fa5a54ed7320a2d13afe81257345ef3afaa0a17d85ee4b64de737992ed3b3cd964c14ec34c18d964c04ebf58695ce17c92ed3aecda24bb4eb74188d193a9d3aa4f1a4fe4ae4e934fd8d964fc4e8f7ac9ece19b9e912a5ca961294e8b023a875399d59634892e1398cda259c4e4f0718ba538ac8924d04e0f4d292c604093fd382cdfe73181f67384e0759f8d965a044f315884f137fc1fa07f9d8d37cc9f63494deb) (ReplayFast.packedGroup 6 0x4c00a00480161ee80d604280d60c487f21388a7229980761ee827a2548a6a1e587b61e484ce00692ba4f1817a4ea401b138807600695225518d3243188ee86fa446948a47e53a90a206da3b9006c18229c807627880fa6a79cba34c801a330828e0c08feaac399850c0d492431401b0e280fa278818201d920265999d208c90c623ba4d22368aa6911a52291f88ca0c0830615e81be00644cf09e80763fc953e65f99ca685818208c87320c9aa12ac38e2e38c8c6203d8eca3d486a6448a8f109ec076675998a55292fe686873203e8f75042cef625880763a98a8e54f997e31e904d035ca7201d9a12660954267389e2330a3b23b9828e2858e123e188ee68940130a080161fc89f61ee8cd621297da92e875273782b2a9b81b600480d609e8a6a042427b01d998a55292fea669822060875eac340d721282b233589f692e97da01d89623bd827645e80d604b9aae6d98a12231953d004ca6601d93e66849982550981a03e823209e875e0b28a1e384a4469539a25002c0160a0800a00484ce10f87ba18a86c21b186cb34c82fe01d86ca163815a39086fe4fa46cb0bf80764f199ca060a4922318e2e38ca3323d4876a35489291b1c7ba10f862a1b08a6601d8ff62748c4a10f8c5e1b18c621da8f7e8cc8f5295ea4d91b1d31a3fd843e8ea96ce03f878d1b0c0764f99a1267397662748cc205682929d09a25133c4ce0a046af205a86518ac0763ff92fe1028fde6754013002801629980760a0988a004953e55292ba55088c62748182123a3aa318a63a551448f54f95424ae954a27488c652880fe9349545004d88a29980761ee801210292fe48d99d66868d32060848e6088b9a8ea8c623248c8668d891286f99361d08c422f69401123c9e20a38cc229c8076aae8e12385a2fe9249a362859491004c012318910e3e08e3a08d80761ee83262a78095004c236622864e01d87ba8ea812e2848d1a8a3848e1ab86c201d8a1208d801218a8a8e95d93421d193c518ac0763fc99ca0608fb1004c2362998076673903a9219d5a7498c6631d8011123dcea73c903a23199ca1d19815004e4c20b28302385862a8bf8e220c98e562a7a839002c28227d8cd63498d1e1ac86ca00282a2933871e12380c64198012109400b0a0801600289f63358d1e1b186ca1c64723443ac8608d8f82312ab551c6ccd627d8d1e3188d262d9a31601d91ca1c68722552471b04b837e01d8a1201d9d067399cf674082361179821002c28233589f634786ca1ac801601d8cd60ac871a217871e27d8d1e3188d262d9a316472812e34aa81e2c3800a284a99a1c8d53e5508112551400b6a8800a6b042d71d181024028ed20b5434f24488ee3e18f46248431f2748db9059cf721da401737981660c780165a094620a0834e56e96b207189390d3ca5e5ac891223c401737981660c78282366944a3668d3226989f659d8ce226b966e9908f6e394885a59d834eac682860a48c06595961a928801633588462e38722ac891a5216c7f6205881a595961a928801633582a2216a95205049af1fa815e59b914a87ca641269d5a23eb8a2a59b9676595a1beafd961924ed6969908f6e3948e02a9ca67659a91ca57948f30a0a40690f81b629a9696133a54e5ae96523d78cee2748c7a95c48e7297934e248483b41b8f46452478f317a4d25da41670598de512bcb66318890d059c2be0c782820599682297878e58e84ae7ee95a2065966e44e967512bca5e1e3963a1fc8d32440910a0af883a1568a6a59b87b659d80fa2399656335810b26b84ae3208109239c8ee2788a72330828e955a1be384961a9118f86214a47e35f9ad520ed63a93f96561d495ce03d875eadf478f1fa815e061966e27880fa59d876336ea4d215688c278a41670af831e0a08d9a1d8883a1fc96520598a6a5aea4feb11966a03d875257941671d5831244b91320af82825a58ee25ac936a278891223b96ba2548e063208c8e1e4810a59aa556384a44691f893a2fe81b6072963221485e1042c84a25489f60c48cd60ac97da04291a6873878e2d4a92e059483b0c782be1d887ea057818617f82be0a0986e59a96963b8828e1cf89e23ed82111d8c37e56e97b65ae8ee25a58e4e5ac475333589f693b8d26347878e2e5a6b6ac88a6a2dc47270af80f636f40d733589ce46980d61c990ea23c8aaa9ad45474ec99965cc99a64219969133e4063138f9a02f86ca8eaa8250c7d67236696a50bbc18e269428320e8a5613382821ee94120bb92fe5ed83764cb82fe1f9815e33e941d0bbca560a0942e34c894e29c84ce5048a6220e940627482ee4b3ab8228c941e24488ee0c78d76301939e151932e1d482fe4f68292a6242ef50494062318d322588a6201d87ba0af8236179a33240787e232994be1d882763599f762f888e68a388de7d09f227de805a0bb4ef7258807608d8efd3b3c8da36dcf463da4a5720e84ce0a087ba365941629592fe5eda8e20dd92d250893320bf98ce4f087ee0578cfb)) (q (ReplayFast.packedGroup 6 0x226837a059811204c8182042828227d87ba03e89c601a988a1ed87967329cc235f9cd630e8d2633583465cd87325d44347ad490c5059c132044810a00282821ee83465ed816613382fe7f9858e5568a2a67944cf002810a04c83465df87e6b1d815e5c581ca130cc06050416701a818227d89da08d832638b8e1a8cc910e31897ce8ea81667f986ae679434704c8112042800a1ee837a0d1947a7f995590d1c28227d800ab1b889a0de813204487ba0d182fe7f9858e9248e2638ba1de8cca54aa2e81b6130806a44699e649499425f3813a320897d130d10e4068c6203d97ce8ea98010d1c1121ee801a0028132060810a5cb82320c98e323d4977e4528621059d74aaae96d104cc112042828200281320d197b601a89d2059801a13082fe932950e6698a2a4d79969130d7325e38c7a09089763dca446162ac765c6448f8b882610d1c112042800a0de834651f956641b8e2609887e65334347002828204c834601a988a044810a27d87ba03e89e2299848e0bf828a44f8232669935e151448f044810a04c8282002834601a988a03e837a1e587b622689f61f98a6a5be807ea249cb61979cbe14584cd0d1c00a0de811204289d2059947eb0b87e25434167042800a1ee80fa08d901a1f987e2a2497320c9a1aa0eb4133044810a00287ba5de82fe04c9556a38806a693906e38982624f5815e1fb999504cc112299810a5de828200289f61ee813201a988a6659a4e08c870904cc6ae8da86da67841130448a72042828200292f24bd92d604c929ea38837a28a806a4ba894e27492fa330829284788ee3e18c6205941330a0800a044810a4b589f60a283465ed806a1f881324b943470a0800a044810a4b5828a4bc82be27d889a00692e604c806a1ed87961f98a6a4b992f627d92de01f8be60d192ea2058732197a076144a0f90d1ccd64168d264b68c3e040875e75941339b7a4fe1d792ea41692d9044c13200282820d197b601a810a1ee853e04484c2231848e8478c621da8f723dfa4463d4a642aff86c1130c7ba0a0800a042834604c97b601a853e044968a07184c2b1d8142301961d044cd325ed806a50c95a656b8d0e244a11e318876a04488e63dc8b662f6a446a908c4114fd4525a195aa5a68a2a27481c623b965a3308292205935eac78a1e953413300282820d197b601a89da2538a7204289f614f81320a285525a280fa23198ca59187ee13681aa580818677841330a089f6002810a29c83465ed806a25389da14fa1ca29395a656b8d0e03eaa5a9348ba63cd81860728e662df9592b1c83ae1fb813114fd68656a969a0a281c614f434700283460de944e0429432514848f515a6423d78f4a45287e650e4347002889a0de828227d848e0d1828a006855218a87b61e5968a03e86a61b0c7e658046a72f981860258d7e732462b01a968a03e98ca59145530a28a5e34c8a720719cfe20e8a1613089e214fd08223b8cb695844c31f995f90d1c10a56b8282002810a1238a5e56980fa2788346226837a27d8a7a13087b61e587e6564807e2f9818619784cf35f8095130d59a56989e203e806a34384da09d823e2e98dba07d9f350d1c282002810a569837a21c87ee6228346061876256b448f042828227d968656a801a590969a42096ee33587325964323359891e25e43070bf8a9905ecf7e28794d1050d14a87ca70d04cc9da29c894e58f963659188c60a380fa33094c9042c6ea00240d71c98dbe03f944d025cb2e734401b1f88009005c0766619fe65ca40135f68ba9002c01601d87ba0029a32004801a5dd93f601d911d006c076664801a901a43e06d8a6a6918242688a4123dca446a369a3d006c07655482324fd801a38b8e323868dfa68889e203e8ee68c68d7a677401b01da41a4fd401300580760029a320a0988a691801268893f623180765dd82fe1eea49238c8f52aff8095004c01601d800a68c82821ee988a4fd9a4643c955208d8a8e688400b004801600282821fc8a6601d87ba05e810a0c1813229a90e2318814234c801a3fe93c63fc93ea0bf815a86f8e424e2a2fe40580d5006cd324388c6201d818200683220c98e2638ea1de911902a3598bda1239fe63ee448f00b90e23238c8225489f645397465da8ff623ba1be948a5fa5c481b62fe84c215bab2e1778d122e0a0890c8c182318807608aa896a5c9092230a20a0078022009853e077a7b24098d662f6aa0e3629d8619b9d7d050d0e229a895227d8cd6472a4a20a88c2e0508c3e42f8b0e1e2855d04cc13218a430725881320c186ca3fe430701d86ca0c182425ca430701d8a8e1b29761042c7ba1fc817a01d9fba0428ffe09ecaf64bf410b1ee87f205e807604291ca09e8ffa4ae8cbe406427b7ee82760df87f229980761ee81821238722318855105eca6601d93e668499825d98d320bf836e1028a6a7ee90e23189a2642b906e64b8e2640480d715b83323598c2e0c8401b01d998646f9729004c00a0a08012901a43e0dcabf629a8db1) (ReplayFast.packedGroup 6 0xbbc1425daa4b63fd41434148b622de95464ae81b62fe81410a0c2be33c8132006807600287ba0828fa204ec18e41041331f8801a01d800a40381128c29a2e673813a5508132102820b29a836904ec0768f3992e41493e65d9848e997413301da30a8f799cd044c00a00b89b102ed9ae66597324ec950e25099a5006c00a02e811200687e68c79609006c112006800a1eea30a04c813a4c092e696391721e08f124b592ea4bb87fe1ca8cce27d9046412a38e4be8c628e692fe401929e97d85ee8be413b044813a002801a04c8d3e1eea3ce08282820bb8d3a0a48322203a65e8778f0614d967e0c196750c8d62e5898307333abe10bbc00a006a3ce04e813234f87ba56895b656b95961caa5e217d87fa0728bfa370a70d0a0cd3e593959a5918cce0a48d3aaf8420b590967256a969a588872a17da2f904ec00a00681328c28d3e1ee9656596959e599a58e45c878258585f6070a5e22fe8cce27d8a5e43d90fa8e3965e318a39a244987e962a9ea1c196623dc90122678a220c1896d04ce30a414ab9212da172517964e5998a6a0a3a6de423411304480ba18841133ae800a8c2a3ce398811204c8d22368965659d961a32e8292203966e27788eeac7a64104ccda256841132ab800902ec13200280ba8f381128c7a9264c096ae58b8bfa072814104cccf200280ba138801a8c2a3ce044884220a81e604c92d64ba92e23e98d3a2f9880e7b9835e7ba413300281128f3882a8c288aa02e8186002884207984e206a801a0de813234e9d8276285ea538413356b95963f681ca7624113138801a1fc410b203ab1d02ec4e2006800a02e96a2963882a1fc40bb002801a5908d3e02e9672210883690795aa596962237481e61cd880e20a9ed102ec01a13888721fc408b2318a5219d401b0028d3e006ac82af4401b00687e2002a3ce34e87ea8c2808a59f92ee595966e4179675022ea1e368894a4c096ae9478f45006c08a002801a333a1caaf48a2e227401b02297b600680ba56c95b656b95a634389d6459a4b63dc8f7e9118f3ea36aa5a07c92d502ec82e002408b002808a27dab9243690d692c408b1fa81aa002a30a1f8801a0228fae4bb944a2f195a259f9656061a80212d874e1868a6a1ac8cda79b408b02287ea06a800a8c2801a0dc8da24c0960a517966606185fe1cf9e41006c00a444911626c96a236887e259c400b1ee8112002810a02e813a04c801a08297b601a82820c893c231e82ee18843232749fe6b0b99b90a0c00a04280ba044813a04c801a08297b601a974231e82ee1f99709082d7b601a89d25e6ac2e66c413b04480ba042828200289f61ee837a04c801a04e93324b493c20bf89e27f0a3b21d793de416935504ec37a04e820a7f9957e0608a620bf833238b8e1a7f9828a34b823266e420b060837a27d948e5d080faac387321d7975e41696e104ed79a55c941666c82fe299828a03e89e208c913d04cc11202e810a1ee81325e2912a502413302e9a59044c0ba4c1800a04497b601a80ba006965231e96a65a5876a3dca44604295ba99096b1044c0ba0a0800a04295ba27d837a518930600696525a596b242096ee335873259a40bb044801a04c800a04e97b601a820a0c880ba34c82fe18888c62538a6206382ee3b3aae90c8c11208282fe002813a5ed806a1ee801a04c80ba2538a624eb824231e8d324ff88da3898f7240483220cd43072478d65082c10a02e8112006813a4c7800a5ed806a04c931231e82ee082413b04487ba006813202e828200289f60de889a04e83060bf83ae4ac836e0d143af04487ba006830604e800a226837a04c80ba0a089f6059834701a87b61e587e629a82fe057807e0638be633e865e205881a35f93d24e58096a778e0d0c1c00a0de81121ee801a04c80ba04293124a882324c9891206b820b1f9930d06bc18e0c9a5aa42c413b002889a0de801a044813229880ba042828227d87ba4c792be4eb907641c82feb0c82324008816206ac6e0c18e2e4f2938e06da3325f3813a25f83ae3208069059c2fe21e413302e8112042828200293fa4c882fe00693b204c97b60db806904cc2fe27d837a4b089e27f0a3b21d793ce416934502ec1120a0800a1ee8132060816602e97b601a88c6271820a0bf9fe6163a64e06b996e28a95110b8cc9e3d1420b1ee811204c816600280ba5ed806a27188c627481820428a8e08a824206b94725cd82e20388db906bd7b60a0800a1fb84da06b40bb059811204c81820a0800a27d87ba0de83460bf9fe6163a49238c8dfa02e820a01a8a6a62287b61e5952e4168c2e52b86b6363420b9248e2e8cc89f61da8c625f3952d02ec1120d182fe04c87ba9248e26877a8ba38b8e1a1639fe6002889a0de81660a089c60a2a54a01a8d2e06d911a622822a08ca3b602e91f265b991632082090d1c00a226837a059811204c818204282821ee84ce144806a62287b61e5948243183469118d7ea369e4a07e9cc9144c7ba2a382421f89471133c00a)))) (q (q (q (ReplayFast.packedGroup 6 0x365983118acbde4cc46234b492ae4b192c24ad917e4af461b3569d1517bd4b636594b916dd48e3659489164d3523659355163c1c6417455f17c932d154d386206931513dd2d236592cd105ea8e60f43d315985620f4a2b50f3c5f234d42ef629800a0f483ce1d08ae20bb84ca13d856210595bd151d3de91693a114fcd561dc4537b1b89b9083c0fe0834517afba89a2c2427b09ea40214442f30bc8565144ccc2204a90513ecbce17444d701d99ce9769a2d133c592080432705f87da0c944bb95b9375123c9f243440a711380a50f7cb8a3ad43af29a8c2d0e9c67a195436f002a97d0dac00a1c0435f00288ad0d4c06a3ff434b16d83dd0d1ccca3d543371218e890ccccca3b54323002a3850c1c00a1b9430300286d50bdc00a1b44227a888225087eb62087405300280510bbc02e432412b00b81290a9c00aa724283002a8dd09ec8122c440cf29a80cd082d06298641b300ba5e906acd4662e41470a8a8ed050d5ba01d977504eccde3ea4133324a66d044df3e845896a846410b25a9fd9006c47a1119fa1005ca2e2ad400b0028112188400b006800a04c8d3e04480761ee8bc604e89fa050810a051801606c895229a815208282a6333a58eac2a99230b89661574017005807606a82a696391721fd8d8a0bf93d68b8905506ac0765dc976a3feaaee45cab0a2fe97125b385f224f4147042813a050800a006807668993e65d99a2e07182fe963aaee45cab0a1fd8bfa64b981a8c2834a3a599cd042c13a050800a00687ba05181aa06c820a01da30a8f38d8a09e93ea4f893c64e289de23ba8da0a48cba042427b0bf80767f9a4926749932a4e8e25082c0765da8ffa3fd90c6911a8da8f38d8906acd3e01d9a264f9976607182fe6848ab64178ce6673414704c813a050801a1ee89620518016090a4323e08e3a12e8c4a0c9414701d9021050d052002413b04c801a01d800a1ee8142298813a0519fba06a908e5528ffe66286a296341ab00681467ee813a050813200280761ee81aa27da58e45c87f68c2a47a318820a51d8016551952253a82fe0a481ce5098351082c076b21972a93f974506ac0765dc954e4d6ac85051c13a050801a01d800a04c8d3e92681aa55381463f8908e27a8a6a0549a1e4fc87b65f241abae4800904ec01a01d800a33c813a0828fa104eccf2050801a04c800a1ee814604e82fe1c5801504ec00a006813201d8cf2051972a04e9475051c9623bd8d3e01da49a3f88fd5050c132002801a01d9982550814268b8cce96387f6b0ca59e5d941430068076550800a6898d3e050840a7ee9a12926a4ae4f999ce2a8992d050c1320068076660813b33c814104cc68e044c00a04ca31e04c8112138800a00687ba051818ea49813a0a0827aa38837a32981aa30d8be67a3a3e252f427b20a8d3e907883609e806a32982760bb94fa54695362039f690bbcfd2b21a86665d880e1cc99190a0e92606384e20a0a8e201a8ca606a8c362f989010a0c2fe063827a01a86ee63c951292d950909ee9263049eee2708d3e90784e20a0413b04c800a044801a051a9262fe884204e973e5e8827aa38806a090abee5e1427b0028132210801a04e811234f88365d6973e7bb8cb652282321cc827a01a932e1ed83a509ec96231e87c904ec01a051818e0028132210811213887ba7bb882aa4989b6270813a09ea8e232982f606a8c362f99e8d09ecc120638d3e9078842138802e427947215fab5a01a8a6a01f8796a94827904ecc1234fa41e13882be04e82ed051c00a0068d3e04ca41e20d81460c099f2652880e69d81ce0bf82920d48e428bf82625044303002801a0448d3e04ca41e20d87ba7bba9262708cb62fe83020c1a8e201a89d60c8ac2e66943230bf83221bb991265a93b226f99950c8c2fe05fa7624e4a6fa4fe43070bf8d3e907883655994f254a81ce20382920d4894655543033048d3e90784e20af98f20bbc06a0a0ca6a01f879630d827b13584f9051c00a04c884204497325e5801a34f88365d38736907971a5e384e231b814651fa8e232981aa4c881e6a2481ca7674147002813204484e2a498c127bb89c234fa41e0af814201a8a6a01f87961359185050c2be258814504cc11213887f1005c07600593a9044c7e2050801a04c818e138800a01d87ba8f3827a044905206a81e636282822f99d9a0a98c3eaf442a701d8a1a4fc411300680764298112553427b050801a01d800a0af820a09e908e48d811109ec2be002a3ce050813200680761ee823609e82820bfac862838c62389a18e8779a3a43399390a0c01a01d914e044977109eeb9243093f106cc1b23ff4143006813206384e200280768f381420cf8be606a81e63629d9a30f98d906cc07609e414304c828206c800a8f38d3e8c2801a06384e201d87ba05097465da94763ff8cba29b89fa29a82a62228ffa0798d8a7619d8a3fd9af21bd8d0a0c041b3002a3ce33c801a06384e201d89620bb833e2f98c6a06a81e63629d9a06c9d9d) (ReplayFast.packedGroup 6 0x858402f00b83d10bbc02e0bb457f00b8f8915dc02e33d42d300b82d107bc02e07b422700b8225159c02e21f456300ba7dd157c02e8eb455700ba5ed003c02e003455300b857d151c02e629453f00ba52d14dc02eacb452f00ba2910aac02e0aa44f700ba26512ec02e8e443eb00ba1c10f7c02e871432f00b8ae1015c02e015430b16c842509fc78622a426f2b38ab200f8bf5076d76601d95a9070cb1a62f419f3828165051c02eb1b98a5013e51606c403b00a804e051826e00283920e7819e0f7803a01d8576425414700e807612e819e0f7904634f800a09f8372435814643d81c20fa87c233387c6a2285f643941c30e6839e0be87b100ec4ba06783920e791e6002830a14b866a067910245382fe41a91e62b783920118aba0e7803a32887d6299a58e47f87f69418e428bf88560cb91d6076822a0708e8d0c2c19e00291e60e4804e00a839e09b830a14b837d12ec19e12e84f6453852f06791e6013802a09f837209b9102002837241a90a608c839200a80460e7900e06881827699db21989db513dc19e12e850e40f819e12e84f614b91fe44091e614387d641a8fde403452f0679102479ac3242944bb366850d09fd7b60028392013802a0e7827e12e8665143c19e491807644b44f70e6839e00287f61e8421b0868659012c39a0e4893201244bb2b78aba32b419f002803e057839a0e4802a011819e9b44423584807664344173248a8a0c1414733981450fac07636891250f7d1e601d90ed0f0d6ce01d958d0efd7e201d95c10eed61a5a0881a56843a713a9daa25a9e2d0e3c51a1409f2625aa0c50d8ddd2777850e77143337f3847e741432b92a852d0b5c36230189aa9b842c32dfa2fe0ca891a179429f0bfaa3d0a0c0fe542421f2e2aad1086df460e9867e1949f15082d30a4b687724a940bb9d28936159403f265803e02e89f62cc853602e8b3200f835e0de89f60f78b9a0f0a7be059a8961ed82c2b1041672b98d2502ec00a00f815a02e83ba228a6920f081662548a6a0cc896615541670a0a78212e40bb056803e2cc83c20fa80ba0ef816627a8a6a086a95e314821ea9d4167002a9122cc88a21fd835e0dd815a05940bb00f800aa448b320fa88a20d78376056849aacc84a642e8a960b58b5a2d7820a95ba5b20a78a7a19c806a25980ba37a838e35585520609b110fac00a22887f62cc835e0dd815aa4481662548a6a30f87962598561059c06a32981660e383ea365951a0f3973d0fac06a671867a5d0a96619d4167329806a15181663618d9693f96650e3c166365964d0cce9b20e342d72a58555086c9ea254a7328ed8036086a5969a884a10a7e7328ed821a87341673fb96bd045c1160a7415b002918900fc99600fab6e002837a0dd88a21fd815a1b58166604949e5b28d960f3980e0cc8069059eb6e00f837a0dd815a1b5800a22887f605982d60a3833201a82360f3930a5b596d2904a32234b433300286b20cc86c10b5d46652e92a652a94a60a481823f79c5e35687d6355822a98f949a3678069059c65e17b8592195874e10591be612415b00f86d65798d3257595d22cc95ca570a1be576403f265ab6e0dd837a00282d62cc88a21b587f616b806a05689f6b1b812e108845a2d9803e08d8a5a05980f60f383ea5d3a33e5d243eb1d1a4ea3559d5d0f3c772355a865059c6d24f393ca4c5853e059403f05689f6136812e00286b218883ce00f946e331861617c9d5100fc2fe00f43cf539952622585f203f9d5100fec6e108812e1168b669418e463ce803e53b94f23648a8500fec6e108812e17c83ea0f3a09a74c872e3568d5603f803e542415b00284f605685b615786c65d6455f08d8a660a3874693aa3d6355855e83d45b703d82360a2a85293d9c5e67c415b1b2815a18a45af00288a22cc895227a8a6aa5d88fa259a7e622d44f71ad84f616d82fe94194963918e4a0708eda8ff874a16b958a301957900fc5f207083ea8289eb68298bee00fa3910b5c2d6002a6990b5eb6e0dd837a1b986da00288a20b589f6b1b88221a3433327dac6e4468332629468f04b84221a986ee567868e58594460a281c299680f6a8b46ef1168b6600286ee03d874674d9d5eb1a83ea35583ae587962224380691bbd43e51385f20fa80fe74c42d74a793064ba92f28db89e20b588224b846e78c786dbadb86d6002837a0dd88a2361800a99c881e3b086a6365966658b8ede56d46a71a996691b5c7e6a4446d30a38746a148bea34093211b2c76e1d193d9157c55e5c846a7518963256e86a61d1880e9978e463868eda266aab91b1cd965d744571159f991b0c3ae085455313d8552365939e4ef932e206ac31154c5524cc46b754e8d9654d46b3011802a06889311a9d6320fa96691a8cd5a75d468f4ba85f2585467b547854651846770a2ab028f599622039a0d154d3c2633942d151c06a09da629056c236276ab020bfa46a384a1de151815a1544657195865f5b78d965b846570a2a6e63918e1a5f49836)) (q (ReplayFast.packedGroup 6 0x21c803eb02816a29e8c3e05b805e88286763e88cb229f837600c808e04885829e096fe0e3403713a9e5100cc03eb02800a0178b22228881e00ca91221ca20a19d8fa200d801e00980a20ae838e9a88c62128845a0824037002805e2c883da128804200d86ca10b4043002805e19d804a015827203780da104838e22189cd00cc03200880420c68f2a0ae83da05c84a228da6a105bec0a002816e0b68f2a1e689529e181b20739b023419b09073c51a2dd920a70541b3b029b063be8b7505ac00a228803eb02837a21c84f23c7816a3108bca17086528828022010a91219d827218981123e8416b002a6720de887200fac0a0028f1e88286763e884f205b88a20128a7a05aa956044a7829e180a2015895e1e6416b2c5803e194868e05a8b8614b411f01a998903dc0960d7847206c809600f81ce002837a0ddac0a0f48f1e0178bda481811e23d846612981f203d95c5047c4fa00880322ef803e04782822e48ead0f4c09600f84720dd800a12586160f48822a3f43d3025847200281ce125803e185802213e808e2f6837a01f8276b02837623d83d254494725438a2651044fb2ef8651125c37a00f807e09d806a196ac0a13c81122ca862a008865229e8acead040f7025803e073817e03d8b4107cc1f278244731d880950a0c5b21948f2a12541f317e81f277e847272f41f31499eae07c9d2103dc09600f81ce17e9cbe03d82810eeccd600f91ca27da6aeb028d260f5846506cc00a9a680970ee998602581b207381ca0ee998258e818265fa8da3d78f6e3d28e02a3c88c22b1998a5eda89608aaa9262095060dc9729110ca620bf8a267f98d4e31640970ee9986660963a65f809627e8442afd9729110c8ee07398b662086960388541025c3ba65f998658e81ce660818254180fa62d831e5ca998a1e587b60029cc60eea3ce21499927328d7e3568095073c3ba00293aa00f81ce4c4a91a4ec92e6b0292fe06393ae2318be61f69e7aa7d9e71073c3ba4ea800a07384429a293a5110c3ba4ea81ce99f93c24b993b20bf803e205815a4aca6e68b8abf1073d3b20ee93aa00f92e6b0287da06381b20cf800a4ed81e60739d8d108c7260fa42af110a20506cd38206c803e10841b30ab970e584991206c99150abc00a0c48422209a3560dda71a13e82ae17443bb01d92e601d9646590891201d83ba56681c61db8d3e368964e333a30a962829258d476f01d8d9a59443bb01d8d9a5948da2ae4964d030ca6a03043630d883b91c4c712ad347272b28725103cb8a103476300288a10dac36a00e4653194803d06ac846a9883ea1ea81aa191832d0e7c39e315832d0d3ca6e0d3421700282151d3c7da33e41af1f681ad15fc00a15f42e3231874e07f81fa0b88f691d4cf7e4838f7e3d48f7291188c62948f6a07ca8d91d3cba607d831d051cb9a04ca3aa32190de05185351d2ca2e23447473659a1d1cfda1603e95451cbda1601d96891cacdaa58640d71a8807603547272b08aaa219472368780765a445ef13c85ee9b4471f31a83251c6c00a1a0a89632946a32848da50e8c3a235586a11c5c7d659c470b1f5966d1c1c4ba346436301d836220296310d8c872200880605043170c583621468c250c5c3627f485267e1414b2eb814a0c5470313d87b11bfc62e0bd46f74bf93e223193e51bbc45e755447f165847e11ca0491b9c25600e98be315a22627b814511fc47e16546db29babd91b5c076518408b97e808a3d78d5236b432708d910e86a8325145c91242a8bda14543ef3ac83ed177dc4613a9c15138e08a177411b13881190cac4e20ca415f1388b55051c14605740bb02e815d1b4e70a05746b31ac815d0bcc2f205742ef0bb815d00fc03e05746cb1388abd13ec4e213e46c7138a3291b0c4e2a1746b7138a2b901fc4e201f436f0db815d085c21605746ab26e815d089c2260574567159815d1a9ccaa05742db13882d91a3c4e22f0467b2c0815d175c5d605746771389e9d19cc4e21aa44bf12f815d014c052057466b1388ad9151c5460574667138a35d197c4e263d465b138a4a90f5c4e20f54657138a65514fc53e0574653138a1e5192c4e22f4462b138a6a9188ea220574617138a94117bc4e2a6045b7138a2b116bc4e2a1845a3138a871164c4e29ee454f138a22914ec54e05743e313883e1142c53a05744cb132815d134c4d205744c7131815d0f6c4e20f644df2fb815d0bac4e213742572fc815d00bc02e05741b3aa58a267f981c637b851e90b411b0f8864a023a4cd045c29a04682ea045825606c941a015432b35c83290f4c3d20e9c3a614684ea72e43d3142851a14083d1142c87613a9e220b19da90f4e0ba0b19f250e9dcbe1409d41082c06a00f815e08288f60e9851a140824e2dd8186aa3a0b90e9c3a617a84ea3649cb90e9c8761689e4d044c3d2044851a1479e8a7a3896a76f438f142838e9f28f2213b9f2a25aa0d9044c11214c91950e3c38e0e991950fdce6e0fd43d39f28f221489f62855896a) (ReplayFast.packedGroup 6 0x7382da00f83e20088656196806a00281120b6803e0f88022002863a19488a1044c03e22884fa04441cf0b6803e05b8656002800213c416f0de827600281ce0de82760b6800a62f816d0b6c2da002842e2ca803e196807e03d803222b837a01aac0a09382761f48f210b6c2da10bc00200f8417b0282230028f1d033c9ea29a800a18786d29cd86461908222033a73a89f84f1104c59e0cb43db84485227a0403700d852a20f43d30f483da14685027e943db3c99fd10f4cc7e77443cf1a6869e82143bb021849d0e9dd629f19d250e3d6b601d9a410e2c07618095d657495de5768a5e0b8438725c93410ddda2e01d96a105ec1822988c3290488c605e40df94d85e5036c0de036ac7aa5d435b0e4839a141434f08f834e4bf92ee03c93f241480ca3d68f82371a30a97693c50d3c00e4fd832b29a84b50c6ca620609882aa5822a3d187bd0bdc7d203d410303586a20328ff201d810236f416f05b82f603d430f68981c65d943073358df1074c30e07483590b6cb163c342d701da81109fc7da59f426f27f857508fc00e4fd422700393f601d9305086c00aa4441733f999d105bc21a7d1415b34f815103ceaee30eabd1032c0f203292ba8c780324b340f300392d1032c0764a740b727f8cd610582a28a8aaf618b86fe42d848602386c20318225025d3f201d9301003c05a36692ee366805a4f980ca4fa891229a906a02d89f603c92ba923815a4e28096367a2d6096826a272800d025ca6a923885200280961e5823206b861e1b484f21b98221056c05a36680f24ae80ca4f893ea34c93e602da1be30193c697ea3164728f6202593422848e1a08ca26103ccd9a01680ca4f893ea5ed8a6a34c93e602d800a90f843e1238ffa02582fe1f5874e03c938a15b93420eb846e30f821503cc81a0b540cb4bf8d9a01693e602d93ea4f886f6244808a2748d76301938a03c8286032931a046a446a3681b6aa6411b297928d03cc9d22538a5e9bb834e3dc9289032c2920a293c629292b902dc05a35a8e91016c03e03280b601640cb056803e4a787da0028002b028b76af992c102dc6ea02d800a00f80f6000ac0a032988a4bf84da03c92f62f985a68559e8a146a11503cc03e1f682fe40c86ae3188d529aba76279e40b700f800202d800a9b180cbb0292d605c8c1a4c840b7002864e00f83ba000ac0a002864e00f88a23c7879e1fd807e1cc92fe23392e902acbca310405b0028002b0280320939302afa9411010c0426c19b0e1479af9010c04203c9c19010c51a14c9c1d009c06a552807651640030028042000827e09c803e01785ee00980ca01680b602a8b7608f807e01a405b1468502016867e7c940cb13f92e502ac37a02a4027010803e09c827e0178b220f8802619685ee00e800205f818e4ec87ce02d82320908b7601a88be27c826e28c811a1b283dd02ddf2a13b9f31010c00209f80aa09c803e002805e2c880423ab8bb6002805e00fa6be1fd8032093a5e20dd837a2dda20a19d806a02d817e06383ce4c840b7017a20a02d86762dd8cee34380ca5a192f605b851a0b6416f5a18b764bd80fa05b82db41e969905bc4ee07d9d46a489ec1032c18616940b71f784ee146a0d9016c51a140a0b9010c27209f800a0178b22010803d000c03e0c18002010cbb23ab400300288a202a80ca09c827e00f82da29e8a7e882832a01080021f68dc9010c7de13a9e2d000c03e0c18eae00f827209f8c3e00d8aee0b6a20a02a8a7a29f832a01a894e00c8376032805a010843221c8bda2e880b60009e3a7878bba2cd85ea87a82fa3ef8fca3e78eee3028c0e35b87d21f68d5e1df87763439876276935e5a140b700f827209f8c3e00d8aee0b6a20a02a8a7a29f832a00c837603287f6016843202d84ea2cd9afa2db8bba3ef82fa39f87da343814aa7640cb09c827e00f80aa1fd805a10c82da0c188722f69e267919b0679f838a2eb857a0dd837a00c8c3e29e8a7e00da20a0ca8b3679c806a22c8aee3e5a1ea3ef8f023e78eaa3028c0e1848d6e0328c663598eae40490262eea51e38d82fa3438f7a331403778c803679d405b09c80aa09f82da00f816e0c183da1b086ca002805a007a856176405b00f804200784260e180b60169e1613a9e19016c03e010805a3c284520e940b70c69e59016c05a00f859a57087da7919db673180920b180b639e8376375a8fe37f81050e1de3a7899e1e72e9e1211485861f695c10c6c4ea79f43172b58ead0c1cb220b6c27e09c82bb002805d0a0ce0a3ab427f00f80aa0de8bbe3ab8b1a2c7a8ce2c8800a22881ce9e184f902ac0aa09f80aa2ef803e3ab8b2209c831502ac0aa00f4273b02803d082c26622f41f31209d0d073c3061a080f506ccd6280041731f692d505bcb2202883d905ac64a1e6403300c835d057c15ea4d4033002a67200c40437889e4213a9e6500cc00a00fac0a0de88a233c816a29e8c3e05b805e207803228e8a3e00087b2177854e0e1403300288a2207a9120de8cf2))) (q (q (ReplayFast.packedGroup 6 0x88883162db8a922cd84b283443177cea28283c42d707782d6223860a0c5a0928118aee12c8a922db43179fda03e2bba1e90b5e03a9fda08d077c2ba816a02a8188bae2cd84b23a18fc62db8aee376a055059cc3603ac02201b82f618740072bca1ea3ef8fc239f8e5a0ea80069464023008805e00e80ea2e6895614d8cca3c540eb008805e03a84ea13b8d19040c0fe0e8407f00083c20b5807d03ac05e18740a38b78101008c05e09589f602880222298165028c9f6017803a1598a6a3c588f9008c0ea017853a0c5a9620078022028835e23a803207784f10d7c0ea0c5a96202880f6040c00200c81020f581060e281950c5c05e00e85663c540eb00089f601780ea095803a15983162e6a5f605a8d167eea48e62785190c5c0f639d83ae1f5800203d827203c87c23af803200080fe1c5855a29488c675482e259d427300087c21c2416b214861e1088501002c566002855d02acaba0c540433468d2633484b900fc916281400309c8002124803e0a080421d8816a29e835d002c00a02a403700280350d6c00a0d640b700280b5147c00a22e446700284650e8c00a0e841ab00281a9146c00a1d245070028701140c00a1a944ff00286b1012c00a01240bb00280b900bc00a00b44fb00286d10bcc00a0bc446f002846d13cc00a23d44ef002867913ac00a17544e7002879d136c00a98944b70029efd128c00a8754497002a72d124c00a99c43df00283dd123c00a786448b0029b05121c00a7a0447f0029e7111cc00a841445b002a12d10dc00a7c7442f0029db5100c00a7d943fb0029f5d0fdc00a7c043e3002a1290f6c00a7cc43d70029ced0f4c00a84943cf00287a90f2c00a6cb43b3002a0e90d3c00a8424337002a0990b9c00a81342c70029cc50a7c00a7774227002a0a9086c00a74e41f70029fd1053c00a742414b0029ff1044c00a79141070029d4d03bc00a76340cb00287a102fc00a7a840b30029e6502bc00a7b240430028041029c00a798852283a4097002831221487ad024c9fa0b9405b48f8076449403300c809208680960169305025c032024803e1f68002086800e00f8be60169415024c22603c809500cc0320898da200c834e4c693ea4bb93e68f3a30a3c48d8a4f1880e0a78e4a03b8ff101fd34229195cd01acda2578406768993e668b97666848942550400f002807e019a15e003806a08f8c22002807e0d381e63629edd01fc00a8438066857807e75b81fa07f9ede79e8083002814e06897c202685c6141407f002807e021a10e019a15e30ea15ab02a7562ce82f27b7848682da14a22480a501fc00a84380668579e7a13c81f60fe9edd019c00a01f9d6e843808207f9e7a07e9ede053806602681a1020c00a003a10e024a14a38a800a01f9d6e84380920198bfa01a8c421228f1a82d407f0028066843809202ca0e213c857a02f814e032a0b62cf807e124a15a852873a8558aee02b83f604f8e9a3ef80f6020875a2db407f01f80bf00280b2019808e04180be82d41070029ede843a0e20248b3eace8e723a0814902cc00a03280b282d40cb019808e02fc486a4340b3002806602b850a79ea10e0248b3e02c9ede07d8f2d02cc00a02b80b239b8e9a8438586852809202fa21e85440bf0028de102cc00a8438b3e852809215285aa8548de27b740af01985ae4504093002a14a0028066024809a843843211d844675ba90e82d4093002a10e10c80660e484f20249d6e852847a111a15a82d88a616b80c60cda8422d3830aa0882a204e802d024c00a843800a044407f01980be0238125019c00a821806601f809275b80be3c784321af40930028462843407f0028066821a10e1418f1e024a0b62cf80ae16fa15201f9d6e19aa75a85583823958e6e152a14901fc00a024a0b601f8f1d02bc00a024a0b60198f1e02b807fb02807d02bc00aae19d6d024c00a019834a141407f0028f1e843a086024a2860f2406f0028505019c00a7b7a10e02b9d6e07ea086118806602c8222141815601b82be0418dce39683ca01fa1568528b060ec86860f3406f0029ede84380ae75b81fa82182221418156032806e852800a0b183cf1ad9f6101bc00a843846201b83cb00283ca0e0a15a776a15502bc00a843822282183d202b80c682d84363778e7239683d60e0a1568019ddaadd8766856a1627d883ce9e243d7002808616d85050f4c00a088808614181567b7a10e0d68bfa0158c4200286be043843282da14a19c8892100424f1688509044c476852406b002a10e224a149003c00a00f821a01a8032b029e7a093a69262284da044a15633a970200385ea8434113002803e044800e62a43a700283da858437b00283d10c0cbbe0cb42db00284e50a0c00a13c41cf911811905bc47e0e9409f12e86360c0407f02785b5017c07e002816eb02805d05bc16e105807f01f86660f58d1901fc07e27d81cd02ac0aa13c41cf2e681662caa3a905bcbbe0a0406b0d7803e01a807e10b411305f8af901ac37a09d816e) (ReplayFast.packedGroup 6 0x42240270aa8139004c082004806601d962e024880203a807a009930223ba9f20a480cd03ac06601d8ee9033e30a5994093019807656d8aae3ba406700093f2000809259f80665dc409300080920dc954e000967e0098182004993a01e808202cc1ca1b78991025c312212862e0f340930208026000967e5ed838e296801264e807a00582e27799a49020c0025ab807668e40270008375004c002004802659f9a2e29880825dc9a3a4fc809201e82e20e389ea06088528b7954e27880fa93488c2261822a260891206b84be0334093000802659f9a2e020977268e8912214a2de5538a2e29a8502690823606b4083000802659f93f2019c00268b8a6268e807a0c6810a6904013000806601da3ce08f8002019807668b80128f39a4a060809268e80825dc8852178861eb029e5a35f9e49024c002019807668b80925dc808268e409300081b6019807668b88528b7954e68e8092244a4469538079024c18237b821201e4083aa598d1004c002004ac0a019807668b818e09f8111016c8b60174013000806601d9a2e68e8c1e1878bfa01693f2060a9ea5dc885202584fa35083ea151806e0a080821078011019c00259f802701da3ce3ba401700080ea2ab807a00589ea29a8a660099766312976a2448d3e8f381520798d8a03ba8da356a635009c002005803203a80f201e80260c68091009e30a00080ea2ab80167ee8032689818203c9a3a29a89ea674802609980f605687d61cd80b1009c00248b8a6a254a8968ed90928828b260ae8966154401700080ea03c8aae01e801600c837e01982fe009800227e803222080f204d838e102858e62d988246499d504dc00200c80f2042809368b858e024406700080f201940938c299cd005c00203a80f22ab807a00580675dc9766312976a92d976d005c00200c80ea03c807a0bf8016009da3a6899a3606088c6459a3329364017000803203a888203c807a0059a420429a2d005c07a23b80ea00c82fe2208aae163894200598b61a5988204280e20a1822a0248025005c00200c80f201e806667396c23398015042c182aa588c636d40eb2ab807a000967656880f259f92ee163a30a59540d700096721359541030c0fe017407b03080f2000807a3688721030c0c201e80765a540c3366807b0008ff2000810a6888746000966e684818204d9a1a030976203a856a01e997e09080d654fa40609c85725f0842d035c00204d9a1a59b807a65f82420af827605199ca47280d604b82720f54147000807a65f813693f9a1901ec00204d9a1a03a80c25d8810a688966e684807a54f89da27d856ab1b81466728aea605a3aa1aa8c620c9414700080c261b976101ec56a0a6837212aa18a9018a2a094825e8f181b601e84c21aa41370008a6a030976290f953e04d810a6888d3203a8d966878c968c5807a8ea99ca09e805d04dc0020429a2203a966e65f823209c9a1201e81820728c060d9a70d042c0020309762042905254f410b000966e0429a1a684818203c872203097623d690423e08272371997e30aa5da672410b00080c20ca976103ac00264a800203aa3ce68840eb00080ea5d8810a3659a1e000800627d9a1201e89124f8953e59b921e214831261b99ca04d9a1a367a2d609a825a272855504dc0020a380060608a6608d81ae051805e035a4ea3558ec5042c00203aabf65d840eb0008ff2030c00259b9a1246f807901fcb9a04f84a501ec0021cb405f000805e01d807a4d0807e299981a0e18d96609981e6058a0227880c2934831e0ef88c26089e2a00140c300080764d0858a0728f6e3808386aa440a308d817901fc00201780764d0807e5b3800201d981a46f981d01fc0020178076605981a52883725eda40660881b660789d2231a8da24481cd01ec0020178076605981a60a80f2609981e0e1934292d98222548a6a0c684a25b3406b0a39ed9017c002573a81200095ce03c806900edfea0429ef5008c68a859400700180220178c3e187806d001c05e00e80061598df1001c00600880f203d822201b8c4203a84c61708216859a71211b80a201f40070088b9a01781de008800604d807a0b9805e27d8b9a03d803a1598d1605983461518406030849d059c27607083da19b83b104dc05e27d8b9a008856e06781dd01ec002001805e27d8b9a10c802203d803a33c816604d866e01e81de15982563458226070816a7ee422715a83e22bca51a39a8e5a3c08e9e0aba1ea8ab822611685ce0f441372e68006017802200e8136077825605a41df088806e31082f216e83b904dc00204d837e0fd4167001805e008816618782b9059c00203c80f60598436077909206541df10d80763669462424aa65059c24685940070bd8b9a03a8432008856a03d803a33c856697d861e0ae816637680063a18e7e3978e9a88881de19886920e0835d001c2ba0b586621a483160d7a2223a88fc60e2a2827dc9f6e0019f2d0e2e13684e8af287a435f7cda28283b43172c1838239a8e5a3c08e9e)) (q (ReplayFast.packedGroup 6 0x6419306484621179d05006c01a09c9fde7f384820699d01006c27e0069ffa1139f9d09fdfde1159fcd069df9610c81a507dc1f63569fe109cc43209c847a7e5833211381a67e742737e59ffa11d84467449fa2069c08ea43401f032884617385ca0e58b4ea10a84e007824a06984761189f8ead98b1624583de0fa8a42058cbd60588b9d069c14e741845e73d891618640ab011802a0e4839a02a81a60d5425f3298401091cda200442372748751037ca6203740870e6808505bcad605b410b298810900fc03e0de421b3688315084c23601d9445083c27e01d9455081c27201d965d07ec31601d96a5062c6d608c40db0ca807659a40bf0d18076425402f0d6802d02cc30612ba6ad019e4468778342a3682920bc401700c80b2019856a01d83ba0e18a760bf818a0b581fa0ab80be005827e952a36a3908d4a0b08311005c0b201983ba0bf801601da2f60a5a8ba3658e42004a2fe02da71e0c440bf005862e02c806615a81e601d838602f83ca0d7871227e82963658012472825203690b507ec2feb0b87d64f5899e950418b00c806601d801625489ea07e827e0a8818a0ab87d608182aa339884e469a9a1081c0b201983ba0bf8076a2e8e428bfa4920c4418b8bda79e06241fb27a8a6a02c82be076c35e2a040b3019801602c986e30a818b0048d960a540ef28a83ad030c07609740b301980b200c80760e3807a0ab827e0c4818202882d61ed87961f582c502ce4ba00540a70db805d019c03201e80c200480a603b91be0198182365807602ca4b60e2818a09640c303b801600c81ca06091ca01785f200c80c201e820690aa8d9036c0da10940ef00c80760298316005807a1628f6e3808d9600491ca083805d029e30a005c076005821203b803201d80a60dc8a6607682f20ca8d96a5180123d7a34a0a38245076c0ee00c8076076831634c851240d8e3e07e41db08480a60dc8a6603b803201d81da5ed825a0868f5e0a3c1823d28f6a080c8c601e41db34ca9463d98511029c0ee08080a605082ea076420303b803201d82029978e4a38f821a0c58c0634c87a5086c99201e420303b80320bf81ca01d82f20ca8a622448c0634c86da9d140ef01e80ee086829503bc03201d8312060821215a80ee0dca4065f097b60b582b698c40ef01d8d6a0c4818209c881234c856a07983860ee80ee0bfaa8a1e99d92a768e4a15eac0a2c385f237e9ec601782021428831084c07608683360b682aa09c831234c828e330881201e89e20d282d600c81820e382120b38ee608a80f6367a55200442133848e1e40b8dfa36084ce084434b01d831202880310b6c21a01d834a0bc8316330881234c8c06360903638f82d90d2c33601e80b300c818202c4337086807608d82320ec827e0bacd3286f80790b6c1fa00c40371f680350b2c27a20582a9037c1820378f690a1c9ea03e89122d98d0607c8f623d3a5fa282892d086c07600541fb1628079027c3fe04f814614f840e0274147132814507cce1a10aa5be0b241937e19cf607e9e95010c00627f8d1a0108c9205bcace1378535039c41e095806d021cace2ef8535016c2ba183819201b805a03d808207c80e60218dda1c682de181408330f806d016c06e30f82ba2c3806e3e3816e05180e60168086020840604940830cb83ea02041f30aea9b2039419301b82ba3e3816e051800627d857505bc6c613f416312e855e104414701b82bab0284dd041c06e10584c9039c4a6017816e07c85961bb9d2d029d59e01d8145016c49a016409358980760a14037b02803213c80360a0859205882220038106310a20a2c586760d2807a030821a03f80e62e68b8613980a60e9a9560ba856a02440a733f8011024c04a0cb8c460e78ca6029864e1bc83ee894403700c84f200d82ba1978466024403700c81920418c3e00d807a88282da23f81fe11f410704182c617f817e06182150b6c1060ef834d086c21a0cd81fe123424b092803100fc03e0b643bf23f84710eec27a01d95ad0ecd45201d823d0a5d6b201d82a9097c3b2004405723a829609780550eccfa23658383073823202883810ebcd9600440c300c80c201e4003000a8290c3c0020c3417300081710eac0021ca438f000873d0e2c00242641db00081d90d8c0020d8414300081410e1c002362419700081950e0c00246e437f00093590ddc00247f436700091010d7c0020df434700090a50cac00267743170009a310c4c00268942f700097650bcc00267342e700092250b8c00259d42d70009a350abc00266142ab0009a3d0a1c00264c427f000954509ec0025da427300099d1096c002691424700099d508fc0025504237000952108cc00255442270009655085c00259c41df0009449073c0025a041c3000910506bc00243f419f000992d063c00264d416b0009921059c00253a415b0009619054c0025684147000974504dc0025db4113000971103bc00221b40eb000993d033c3960e48093747849e017408318f8505019c002) (ReplayFast.packedGroup 6 0x329a94e00183fa231819d006c002008400f01d835221a82d5000c01a00cac0a05f87da00a8be60038c3e1b2848a02a800201d829e0d78a7a147801200e80260be874d00ac01a00d80e200c817e00080760bd830e2bf8261006c07a00f8a6a27a8002010803e8ed8c8aa2589ea29a83b6006813e238802a02ea25e1518b86129401b00f8a6a27a8952000801601d805e006835e10f820a09980120ed88e200a833a24d82ba365861e259855203a404309981d900fc032000807600f8136274827a0bd8182231a63a0c7817a31880fe08a80a500fc03e00480420178b6a00c80fe00580760128c6ab09804e067858e18882f1012c07610298b60b5404300f801200c8076010822a012840a62082d5012c9de00c82fe000801601d8c3231aa3ea013830e067a3123dc805a019404304f80520a984a6088806e055a71100fc04a01c804200f813e020809e051821209482d1020c01601d8057472816900fc04a01c804200c801601d805e03f803e063816a02c801d010c0760dd80bd00fc056017803e00c80fe010403f00c80fe01d98b600f404300c804a01d823e10289d2010804e2d9a42641b8f31015c0f201581f901cc0f200c80720bf8076013840a4d8831501cc29200c807601589a200f405703c8032012807608c825a0428039012c03200082be0d7804a01e80fa028805601d97b60b5405700c800201d98b65ed8135012c0760c4803200082be0d780760bd828a0bf804a5bc8e4638680565ed8409015c00201d82f60a2801200ca462017801e0afa9e6035404f01d8311012c07a278803200080f201d82e60bd801e0c582fe01282f24d78061012c03203e80020af835e027805a04b814d000c00200c40470058076059818e028819d000c0020dc804600a89fa045829a074a4068b781d616f80569d5812602382b9011c0020dc97b60a6801601d819e00b818e0608046004a18a038831e01e404700b8076005819e92d8079000c04e0048046299800201f802a012812a01c404b01d8002012802a04a8d960ca404b00a8a6601d8d9604a82aa012821901fc01601d8166067816a00b804b06089e629a807a95480fa23b8e1e3cf82862424047004800200580760f98046059a3de05a40470f9801201d8c6a01187da05f871eb02823e1218be6057800d011c61e039807a00a81ee030402b011802a068804901ccd96062404f00089f601c803601f805e0218c9632480820248b823448c3e30e836a1588106132833a1ae86cea1e804e1384093324803627d80ce05b8575021c08601e80fe30f83a1021c03627d8d1603385660408079020c0760188016059819e0638202037407327dac6e01c8cca04b8b9a8ea81323188c960da832e020816e0218742b0282baa1283c60484083005807605986aa0c9818d01ccf1604b400361b8001016c7da1884003000885e00c801201c82b201d88622998d9614382320aa81fa2798182024807a0e080fa0f9a4d227a88c2a338d72106813a0208c9a0c08059024ca2e025408307e8182004807608c89e60aa850e01e838203e83e6934895227a8c9a32288c214d8d722d281060cb400300580762ab800101cc01601d837226381ea03b80e9018c02e001803200e820e27d831201e80a203e82d63678a6a325826a8ea898204b88e20e88036095403f00e820e0cf835e5ed807a0b580a20c4403b00b800601c827a0bf802e03c843e0aa82d60c4818201e8062231803a00fa4da02ca33205c876a3558fdd01cc4aa01e806309982d608a817a0c4403b00b80f212a803e00e831100fc0e203f8036017813e0db821e051857d00ec03a02d820500ec27a0b2ab8e878a31900bc01602440272ee8705007c19e0058215006c01a007802611284767e74027006801e00b9f99006c432009803e0068c3e01b84ee0a0833a2b4801e0184027007802600e80637409cfa1119d0500ec02610c801a0078926093803a7e69dca07f803100ec44a00bc4527f34027007802600b9f9e009802e9199f8d00bc01e00b9f9a1179f7d00bc44610e9f85009c01e00b80266de9b821119b8900bc43227e812d009c432006808e2c580262e78b461608125009c01a2298b1600985ae0e684d209b402710c812d007c01a020806210c801e22985ae2d3a822031808ea1083960939f4e0c284c6009802d007c432006808201880722d3a822007803901cc8a616b8b4ea08a8420e5863618c870e0bb406300e806210c801a020807209288d609389160e58b162d383ea02683de2908c3a058409b10c808201c824a245809a00e83f24de847606c9ffd01cc01a2d3839610caad6256aa5600f80ca0c8864615184ed018c14e11d814900ec08210c810e00e824a24581f500ec01a0208b162d3839610c80d2ab5895aa95a23a032849606a864618b8c1613d806239d80729d384b600e811d043c0820068b4e10ca842a0885ae18888a5020c0820069f867f3846a740810e11940830068082006846610c801aab581a60648031069c10e))))) (q (q (ReplayFast.packedGroup 4 0x1a80d9016cdf6a8a405723888de2c98a6a27a97b60e8898a0b7812d014c0123658ef2008400300083a9013c0020d8404b0008fad011c0020d9404300082e100fc002089403b00096b900dc002085402f000963100ac002156402700081dd008c002073401f00081c1006c00206b40170008159003c152000c01a299800e00080f61f58032008801200780268f3801601d802e0c68111009cd3e29a803290f907e92b807d008ca6a00c818201e800203d801601d8062001831a044a43e05980faac3875e1cc8056017401f00080f629a87d600c818201e807636582aa0c6814290f819a08c401b00a80768f3801d003c00203d87d60068022003800203d801601d802a3298062001802606380322538242060844210b81121a286fa078a405006c022003802a00684860608031006c00203d801601d837e31e801900ac00201d801e07e80060eb4023003800203d807603c80120df8ca6121802200c8182007840a1b889d6b0b82f5008c00203c8ca603d82761368021003c00203d807600382760658022009801231c825d009c03200080060118079008c00200580760f9801b001818d003c0320068022003877a901402301e801a00080f6090801601d84da) (ReplayFast.packedGroup 3 0xac6404700b804200d89120cf804a5ed807a00a805ea36403b01e800b00b804200d8912011803223ba8da03e89e23d88f6e0178f3a380802a909890627a8a6a2d988c2a33aa9207c81760618d060048c8e0028d2500bc246366803203c8296016818a00b81b6071a406050402f01e80f2366805a06281fa00c8296244a8da017803a5ed843e0dc80f600187c200b81e617d80ad017e44623189d2046405b01e803236680f20a589f603e805e00e8a6a01580f6001875600b81f20728059015cc96367a8ce8ea826a9948055017c03203e8d9a03c829623b81fa3f38f4202c8dc6)) (q (ReplayFast.packedGroup 2 0x98046003858e8c2803d005e3ce001c02e007801a00d804200c802200581b600081c606e81be003a406009807a03e89e20148006297805600a88c6145808a08d896e08e822e2ff8c01005c07a00b803a009804600380220108036244a8da3db805e394802a014843e00180160138c06) (ReplayFast.packedGroup 1 0x1e800603c801200b804200c8016000800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3854:=m.conC 2 (by decide)
  intro h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u103 := (R u120 (R u112 (R u104 (zu 39 1 [38,47,55] (by decide)) 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 (zu 39 1 [37,47,55] (by decide)) 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 (zu 39 1 [35,47,55] (by decide)) 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 (zu 39 1 [47,55,7] (by decide)) 104) 112) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31792 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 59 2 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z968,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u72 72) u100 100),Z968,Z968⟩,⟨Z1580,(R (zp true [19,26,35] [] 0 0 (by decide)) u100 100),Z1580,Z1580⟩,⟨Z2804,(zp false [20,51] [40] 1 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z161,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z161⟩,⟨Z1103,(zp true [11,25,26] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R Z1858 u40 40),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z3067,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [26,31] [32] 0 0 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1218,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u103 103),Z1218,Z1218⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [26,38,62] [] 0 0 (by decide)) u103 103),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3399,(zp false [5,17,29] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1371,(zp true [14,21,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3613,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z993,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1608,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1608,Z1608⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [24,57] [40] 1 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨Z1130,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1130,Z1130⟩,⟨(R Z2021 u40 40),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u100 100) u103 103),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z478,(zp true [31,59] [32] 0 1 (by decide)),Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk109.1.2.1.1.2,(zp true [31,41,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3462,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,19,31] [] 0 0 (by decide)) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1420,(zp true [14,25,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3660,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(zp false [17,29,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1009,(R (zp true [11,14,38] [] 0 0 (by decide)) u103 103),Z1009,Z1009⟩,⟨(R u64 Z1634 64),(R (zp true [21,25,35] [] 0 0 (by decide)) u100 100),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2975,(zp false [33,51] [40] 1 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z262,(zp true [19,21] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1154,(zp true [11,41,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2202,(R (zp true [25,31,37] [] 0 0 (by decide)) u102 102),Z2202,Z2202⟩,⟨Z3237,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [38,41] [16] 1 0 (by decide)) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1320,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨Z3519,(zp false [5,29,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,22,25] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u93 Z1493 93),(R (zp true [14,35,41] [] 0 0 (by decide)) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3715,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u103 103),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨(R u93 Z1070 93),(zp true [11,21,26] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1731,(zp true [21,31,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z308,(zp true [21,59] [16] 1 0 (by decide)),Z308,Z308⟩,⟨Z1189,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨bk107.1.2.2.1.2.2,(zp true [25,41,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3337,(zp false [5,9,57] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z573,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u102 102),Z573,Z573⟩,⟨Z1350,(zp true [14,19,21] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3561,(zp false [6,20,29] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨Z922,(R (zp true [7,25,62] [] 0 0 (by decide)) u72 72),Z922,Z922⟩,⟨(R u62 Z1532 62),(zp true [19,21,31] [] 0 0 (by decide)),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3794,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 61 0 (by decide)),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk1.1.1.2.2.2.1⟩,⟨Z972,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u72 72) u102 102),Z972,Z972⟩,⟨Z1590,(zp true [19,26,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u120 Z2815 120),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z167,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z167⟩,⟨Z1107,(R (zp true [11,25,38] [] 0 0 (by decide)) u103 103),Z1107,Z1107⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,25,37] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z3080,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zp true [26,41] [16] 1 0 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1226 u56 56),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u100 100) u102 102),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3432,(zp false [5,18,20] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,14,25] [] 0 0 (by decide)) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1407 u92 92),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3618,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨Z997,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z997,Z997⟩,⟨(R u93 Z1612 93),(zp true [19,41,62] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,31] [32] 0 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1141,(zp true [11,31,62] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,38,41] [] 0 0 (by decide)) u103 103),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z485,(R (R (zp true [35,38] [16] 1 0 (by decide)) u100 100) u103 103),Z485,Z485⟩,⟨Z1308,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u100 100) u102 102),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3467,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z750,(R (zp true [7,19,59] [] 0 0 (by decide)) u72 72),Z750,Z750⟩,⟨Z1424,(R (zp true [14,26,38] [] 0 0 (by decide)) u103 103),Z1424,Z1424⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3675,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(zp false [17,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1031,(zp true [11,19,21] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u64 Z1643 64),(zp true [21,25,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2987,(zp false [51,53] [40] 1 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z268,(zp true [21,22] [16] 1 0 (by decide)),Z268,Z268⟩,⟨Z1158,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2206,(zp true [25,31,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R (R Z3262 u111 111) u128 128),(zp false [5,6,30] [] 0 0 (by decide)),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1324,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),Z1324,Z1324⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [38,59,62] [] 0 0 (by decide)) u103 103),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3525,(zp false [6,9,29] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u93 Z1501 93),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u120 Z2667 120),(zp false [17,18] [40] 1 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3724,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.2⟩,⟨(R u93 Z1077 93),(R (zp true [11,21,38] [] 0 0 (by decide)) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R (R (zp true [21,35,38] [] 0 0 (by decide)) u100 100) u103 103),Z1755,Z1755⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z340,(zp true [22,26] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1193,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u100 100),Z1193,Z1193⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u103 103),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3353,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),(R (zp true [14,19,35] [] 0 0 (by decide)) u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3572,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z927,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u72 72) u103 103),Z927,Z927⟩,⟨(R u62 Z1537 62),(zp true [19,21,41] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,30] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3800,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 61 3 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z984,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u72 72) u103 103),Z984,Z984⟩,⟨(R u93 Z1600 93),(zp true [19,31,41] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u120 Z2822 120),(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R (R Z189 u72 72) u100 100)⟩,⟨Z1111,(zp true [11,26,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R Z1964 u40 40),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z3102 u92 92),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u100 100),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1276 u29 29),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u100 100),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3439,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z688,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u72 72) u102 102),Z688,Z688⟩,⟨(R Z1411 u92 92),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3635,(zp false [9,17,57] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.1⟩,⟨Z1001,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1616,(R (zp true [21,22,35] [] 0 0 (by decide)) u100 100),Z1616,Z1616⟩,⟨Z2946,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [29,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R Z1145 u88 88),(R (zp true [11,35,62] [] 0 0 (by decide)) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2155,(zp true [22,59,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u62 Z3176 62),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z500,(R (zp true [35,62] [32] 0 1 (by decide)) u100 100),Z500,Z500⟩,⟨Z1312,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨bk45.2.1.2.1.1,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u100 100) u103 103),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3493,(zp false [5,24,29] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨(R Z774 u111 111),(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1429,(R (zp true [14,31,35] [] 0 0 (by decide)) u100 100),Z1429,Z1429⟩,⟨Z2626,(zp false [9,30] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3683,(zp false [9,29,53] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2994 u126 126),(zp false [53,57] [40] 1 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [21,35] [16] 1 0 (by decide)) u100 100),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1165,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u100 100),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1330,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1330,Z1330⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,5] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3547,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3547,Z3547⟩⟩,⟨⟨Z883,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨(R u93 Z1513 93),(R (zp true [14,38,59] [] 0 0 (by decide)) u103 103),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2681,(zp false [17,29] [40] 1 0 (by decide)),Z2681,Z2681⟩,⟨Z3756,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [20,29,53] [] 0 0 (by decide)),Z141⟩,⟨Z1095,(zp true [11,22,25] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R (R Z1780 u100 100) u102 102),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u102 102) u103 103),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(zp true [22,41] [16] 1 0 (by decide)),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1198 u88 88),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u100 100) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3373,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1358,(zp true [14,19,62] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨(R u113 Z2521 113),(zp false [3,51] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(zp false [6,30,33] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨Z934,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u100 100),Z934,Z934⟩,⟨(R u93 Z1546 93),(zp true [19,22,31] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u62 Z2751 62),(zp false [18,54] [40] 1 0 (by decide)),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3816,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 6 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z989,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1604,(R (zp true [19,35,59] [] 0 0 (by decide)) u100 100),Z1604,Z1604⟩,⟨(R u120 Z2867 120),(zp false [24,33] [40] 1 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z193 u72 72) u100 100)⟩,⟨Z1115,(zp true [11,26,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1969 u40 40),(R (zp true [22,31,38] [] 0 0 (by decide)) u103 103),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z471,(R (zp true [31,38] [32] 0 1 (by decide)) u103 103),Z471,Z471⟩,⟨Z1283,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3455,(zp false [5,20,51] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,(R (zp true [14,25,37] [] 0 0 (by decide)) u102 102),Z1416,Z1416⟩,⟨Z2575,(zp false [6,30] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3652,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [7,35] [16] 1 0 (by decide)) u72 72) u100 100),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z1005,(zp true [11,14,25] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1625,(zp true [21,22,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2962,(zp false [29,53] [40] 1 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z244,(zp true [14,59] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1150,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1150,Z1150⟩,⟨Z2177,(zp true [25,26,41] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3215 64),(zp false [3,29,57] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1316,Z1316⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp true [37,38,41] [] 0 0 (by decide)) u102 102) u103 103),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3500,(zp false [5,29,33] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R u112 Z810 112),(R (R (zp true [7,21,38] [] 0 0 (by decide)) u72 72) u103 103),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1434,(zp true [14,31,59] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R Z2651 u56 56),(zp false [9,54] [40] 1 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3707,(zp false [9,33,54] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u100 100),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨(R Z1064 u29 29),(zp true [11,19,41] [] 0 0 (by decide)),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,26,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2998 u126 126),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (zp true [21,38] [16] 1 0 (by decide)) u103 103),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1185,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3322,(zp false [5,9,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,25] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1340,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u103 103),Z1340,Z1340⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3555,(zp false [6,17,29] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨Z907,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u102 102),Z907,Z907⟩,⟨(R u93 Z1517 93),(zp true [14,59,62] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk113.2.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3769,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z151,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z151⟩,⟨Z1099,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨(R (R Z1833 u100 100) u103 103),(R (zp true [21,38,41] [] 0 0 (by decide)) u103 103),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3052,(zp false [3,9,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z354,(R (zp true [25,38] [16] 1 0 (by decide)) u103 103),Z354,Z354⟩,⟨Z1207,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨bk107.2.1.2.1.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3393,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z3393,Z3393⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1362,(zp true [14,21,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk49.1.2.1.2.1,(zp false [5,6] [40] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3598,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3598,Z3598⟩⟩,⟨⟨Z958,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z958,Z958⟩,⟨(R (R Z1571 u78 78) u126 126),(R (zp true [19,25,38] [] 0 0 (by decide)) u103 103),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u120 Z2773 120),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3830,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 8 (by decide)),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨Z969,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u72 72) u100 100),Z969,Z969⟩,⟨Z1581,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1581,Z1581⟩,⟨Z2807,(zp false [20,53] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z162,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z162⟩,⟨Z1104,(zp true [11,25,31] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1859 u40 40),(zp true [21,59,62] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u64 Z3070 64),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z376 u40 40),(zp true [26,31] [32] 0 1 (by decide)),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1222,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨bk45.1.2.2.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3412,(zp false [5,17,30] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1383,(zp true [14,21,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3614,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [7,13] [16] 1 0 (by decide)) u72 72) u78 78),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z994,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R u93 Z1609 93),(R (zp true [19,38,41] [] 0 0 (by decide)) u103 103),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨Z2893,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.1.1⟩,⟨Z1138,(R (zp true [11,31,38] [] 0 0 (by decide)) u103 103),Z1138,Z1138⟩,⟨Z2022,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z2022,Z2022⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [3,20,29] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z480,(zp true [31,62] [16] 1 0 (by decide)),Z480,Z480⟩,⟨(R u93 Z1293 93),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk109.2.1.2.1.1,(zp true [31,41,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3463,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1421,(zp true [14,26,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk113.2.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3671,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1018,(zp true [11,14,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1636,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1636,Z1636⟩,⟨Z2976,(zp false [33,53] [40] 1 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z263,(R (zp true [19,35] [32] 0 1 (by decide)) u100 100),Z263,Z263⟩,⟨Z1155,(zp true [11,41,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2203,(R (zp true [25,31,38] [] 0 0 (by decide)) u103 103),Z2203,Z2203⟩,⟨(R (R Z3258 u111 111) u128 128),(zp false [5,6,24] [] 0 0 (by decide)),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z512,(R (zp true [38,41] [32] 0 1 (by decide)) u103 103),Z512,Z512⟩,⟨Z1321,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u100 100) u102 102),Z1321,Z1321⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3521,(zp false [5,30,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u93 Z1494 93),(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u120 Z2661 120),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3716,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨Z1071,(zp true [11,21,31] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1742,(zp true [21,31,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk43.2.2.1.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z309,(zp true [21,59] [32] 0 0 (by decide)),Z309,Z309⟩,⟨Z1190,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨bk107.1.2.2.1.1,(zp true [25,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3339,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩,⟨⟨Z579,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u72 72) u103 103),Z579,Z579⟩,⟨Z1351,(zp true [14,19,25] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3564,(zp false [6,20,30] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨Z923,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z923,Z923⟩,⟨Z1533,(R (zp true [19,21,35] [] 0 0 (by decide)) u100 100),Z1533,Z1533⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3795,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 61 1 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.1⟩,⟨Z979,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u72 72) u102 102),Z979,Z979⟩,⟨Z1591,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),Z1591,Z1591⟩,⟨(R u120 Z2817 120),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z175,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z175⟩,⟨Z1108,(zp true [11,25,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R (R Z1939 u102 102) u103 103),(R (zp true [22,25,38] [] 0 0 (by decide)) u103 103),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R Z3099 u128 128),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,59] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1227 u56 56),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u100 100) u103 103),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3433,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1408 u92 92),(R (zp true [14,22,35] [] 0 0 (by decide)) u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3620,(zp false [9,17,24] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [7,19] [32] 0 1 (by decide)) u72 72),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),(R u65 Z34 65)⟩,⟨Z998,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u78 78) u103 103),Z998,Z998⟩,⟨(R u93 Z1613 93),(zp true [19,59,62] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,35] [16] 1 0 (by decide)) u100 100),(zp false [29,33,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1142 u88 88),(R (R (zp true [11,35,37] [] 0 0 (by decide)) u100 100) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,38,59] [] 0 0 (by decide)) u103 103),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z488,(R (R (zp true [35,38] [32] 0 1 (by decide)) u100 100) u103 103),Z488,Z488⟩,⟨Z1309,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u100 100) u102 102),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3488,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z758,Z758⟩,⟨Z1425,(zp true [14,26,41] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3677,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.2.1.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,19,22] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1646 u16 16),(zp true [21,25,62] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2988,(zp false [51,54] [40] 1 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z270,(zp true [21,22] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1160,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u100 100) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 (R u62 Z3265 62) 64),(zp false [5,6,51] [] 0 0 (by decide)),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [59,62] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1325,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u100 100),Z1325,Z1325⟩,⟨bk49.1.1.2.1.2.2,(zp true [41,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3540,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u103 103),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u93 Z1503 93),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2669,(zp false [17,20] [40] 1 0 (by decide)),Z2669,Z2669⟩,⟨Z3733,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.1⟩,⟨(R u93 Z1082 93),(zp true [11,21,41] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,(R (zp true [21,35,41] [] 0 0 (by decide)) u100 100),Z1756,Z1756⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z343,(zp true [22,31] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1194,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1194,Z1194⟩,⟨bk43.2.1.2.2.1.1,(zp true [26,31,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3357,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1355 u92 92),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,30] [40] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3574,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),Z3574,Z3574⟩⟩,⟨⟨Z931,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z931,Z931⟩,⟨(R u62 Z1538 62),(zp true [19,21,59] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨Z2731,(zp false [18,33] [40] 1 0 (by decide)),Z2731,Z2731⟩,⟨Z3810,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 61 4 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z985,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z985,Z985⟩,⟨(R u93 Z1601 93),(zp true [19,31,59] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2828,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z190 u72 72) u100 100)⟩,⟨Z1112,(R (zp true [11,26,35] [] 0 0 (by decide)) u100 100),Z1112,Z1112⟩,⟨(R Z1965 u40 40),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z455,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z455,Z455⟩,⟨Z1278,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u103 103),Z1278,Z1278⟩,⟨(R u45 Z2312 45),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u102 102) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,(zp false [5,20,29] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u72 72) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,(zp true [14,22,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk113.2.1.1.1.1,(zp false [6,24] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3637,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1002,(zp true [11,14,19] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1617,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1617,Z1617⟩,⟨(R u62 Z2952 62),(zp false [29,30] [40] 1 0 (by decide)),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [14,38] [32] 0 1 (by decide)) u103 103),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1147 u88 88),(R (R (zp true [11,37,38] [] 0 0 (by decide)) u102 102) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2172,(zp true [25,26,31] [] 0 0 (by decide)),Z2172,Z2172⟩,⟨(R u62 Z3183 62),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z501,(R (R (zp true [37,38] [32] 0 1 (by decide)) u102 102) u103 103),Z501,Z501⟩,⟨Z1313,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp true [35,41,59] [] 0 0 (by decide)) u100 100),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3495,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [7,21,31] [] 0 0 (by decide)) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1430,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1430,Z1430⟩,⟨Z2628,(zp false [9,33] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3684,(zp false [9,29,57] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,19,35] [] 0 0 (by decide)) u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp true [21,26,38] [] 0 0 (by decide)) u103 103),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2995 u126 126),(zp false [54,57] [40] 1 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (zp true [21,35] [32] 0 1 (by decide)) u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1166,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u78 78) u100 100),Z1166,Z1166⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u102 102) u103 103),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3317,(zp false [5,9,17] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,19] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1333,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1333,Z1333⟩,⟨(R u49 Z2505 49),(zp false [3,6] [40] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3548,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z3548,Z3548⟩⟩,⟨⟨Z904,(R (zp true [7,25,26] [] 0 0 (by decide)) u72 72),Z904,Z904⟩,⟨(R u93 Z1514 93),(R (zp true [14,38,62] [] 0 0 (by decide)) u103 103),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3763,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z148,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(zp false [20,29,57] [] 0 0 (by decide)),Z148⟩,⟨Z1096,(zp true [11,22,26] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1781 u100 100),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(zp true [25,31] [16] 1 0 (by decide)),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [26,35,38] [] 0 0 (by decide)) u100 100) u103 103),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3375,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩,⟨⟨Z613,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u72 72) u78 78),Z613,Z613⟩,⟨(R Z1359 u92 92),(zp true [14,21,22] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3582,(zp false [6,30,53] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨Z936,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u102 102),Z936,Z936⟩,⟨(R u93 Z1547 93),(R (zp true [19,22,35] [] 0 0 (by decide)) u100 100),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u62 Z2754 62),(zp false [18,57] [40] 1 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3817,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 3 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z990,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1605,(R (zp true [19,35,62] [] 0 0 (by decide)) u100 100),Z1605,Z1605⟩,⟨(R u120 (R u104 Z2869 104) 120),(zp false [24,51] [40] 1 0 (by decide)),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z194,(zp true [14,19] [16] 1 0 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),Z194⟩,⟨Z1126,(zp true [11,26,59] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R Z2017 u40 40),(zp true [22,31,41] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z472,(zp true [31,41] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1284,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u103 103),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3456,(zp false [5,20,53] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨Z696,(R (zp true [7,19,21] [] 0 0 (by decide)) u72 72),Z696,Z696⟩,⟨Z1417,(R (zp true [14,25,38] [] 0 0 (by decide)) u103 103),Z1417,Z1417⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3653,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [7,35] [32] 0 1 (by decide)) u72 72) u100 100),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨Z1006,(zp true [11,14,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1627,(zp true [21,22,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u62 Z2963 62),(zp false [29,54] [40] 1 0 (by decide)),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z247,(zp true [14,62] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1151,(R (zp true [11,38,41] [] 0 0 (by decide)) u103 103),Z1151,Z1151⟩,⟨Z2178,(zp true [25,26,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u64 Z3216 64),(zp false [3,53,57] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [37,62] [16] 0 0 (by decide)) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u103 103),Z1317,Z1317⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp true [37,38,59] [] 0 0 (by decide)) u102 102) u103 103),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3501,(zp false [5,29,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨(R u112 Z813 112),(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1435,(zp true [14,31,62] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨Z2652,(zp false [9,57] [40] 1 0 (by decide)),Z2652,Z2652⟩,⟨Z3708,(zp false [9,33,57] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(zp false [18,29,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1065,(zp true [11,19,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,31,35] [] 0 0 (by decide)) u100 100),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2999,(zp false [3,5,17] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z300,(R (zp true [21,38] [32] 0 1 (by decide)) u103 103),Z300,Z300⟩,⟨Z1186,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,38,41] [] 0 0 (by decide)) u103 103),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3324,(zp false [5,9,29] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1341,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3557,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),Z3557,Z3557⟩⟩,⟨⟨Z908,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1518 93),(zp true [19,21,22] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3773,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z158⟩,⟨Z1100,(zp true [11,22,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1841,(R (zp true [21,38,59] [] 0 0 (by decide)) u103 103),Z1841,Z1841⟩,⟨Z3061,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z3061,Z3061⟩⟩,⟨⟨Z356,(R (zp true [25,38] [32] 0 1 (by decide)) u103 103),Z356,Z356⟩,⟨Z1209,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3394,(zp false [5,17,20] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78) u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1363,(R (zp true [14,21,35] [] 0 0 (by decide)) u100 100),Z1363,Z1363⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3601,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3601,Z3601⟩⟩,⟨⟨Z959,(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),Z959,Z959⟩,⟨Z1572,(zp true [19,25,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3842,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 0 (by decide)),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨Z970,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u72 72) u100 100),Z970,Z970⟩,⟨Z1582,(zp true [19,26,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R Z2809 u56 56),(zp false [20,54] [40] 1 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z164,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z164⟩,⟨Z1105,(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),Z1105,Z1105⟩,⟨(R Z1862 u40 40),(zp true [22,25,26] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u64 Z3071 64),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (zp true [26,35] [32] 0 1 (by decide)) u100 100),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1223 u56 56),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk45.2.1.1.1.1,(zp true [26,41,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3415,(zp false [5,17,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,14,19] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1385,(zp true [14,21,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk113.1.2.2.1.1,(zp false [5,51] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3615,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z995,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u93 Z1610 93),(R (zp true [19,38,59] [] 0 0 (by decide)) u103 103),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.2.2.2.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,25] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1139,(zp true [11,31,41] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z2102,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z2102,Z2102⟩,⟨(R u62 Z3165 62),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨Z483,(zp true [31,62] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1304,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [31,59,62] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3464,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1422,(R (zp true [14,26,35] [] 0 0 (by decide)) u100 100),Z1422,Z1422⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3672,(zp false [9,24,29] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1019,(zp true [11,14,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u64 Z1638 64),(R (zp true [21,25,38] [] 0 0 (by decide)) u103 103),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2982,(zp false [33,54] [40] 1 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z265,(R (zp true [19,38] [32] 0 1 (by decide)) u103 103),Z265,Z265⟩,⟨Z1156,(zp true [11,59,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2204,(zp true [25,31,41] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z3260 u111 111) u128 128),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [38,59] [32] 0 1 (by decide)) u103 103),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1322,(R (R (R (zp true [13,35,38] [] 0 0 (by decide)) u78 78) u100 100) u103 103),Z1322,Z1322⟩,⟨bk49.1.1.1.2.1,(R (zp true [38,41,59] [] 0 0 (by decide)) u103 103),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3522,(zp false [5,33,53] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u93 Z1497 93),(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2663,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2663,Z2663⟩,⟨Z3719,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.1⟩,⟨Z1072,(R (zp true [11,21,35] [] 0 0 (by decide)) u100 100),Z1072,Z1072⟩,⟨Z1744,(zp true [21,31,62] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z310,(zp true [21,59] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1191,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u100 100),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3351,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1352,(zp true [14,19,26] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3566,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z924,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u72 72) u100 100),Z924,Z924⟩,⟨(R u62 Z1535 62),(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3797,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 7 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨Z980,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u72 72) u103 103),Z980,Z980⟩,⟨Z1592,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1592,Z1592⟩,⟨(R u120 Z2818 120),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z181,(R (R (zp true [13,38] [32] 0 1 (by decide)) u78 78) u103 103),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z181⟩,⟨Z1109,(zp true [11,25,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1950,(zp true [22,25,59] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1254,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u100 100),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3434,(zp false [5,18,29] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1409 u92 92),(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3632,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z35⟩,⟨Z999,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u93 Z1614 93),(zp true [21,22,25] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),(zp false [29,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [11,35,38] [] 0 0 (by decide)) u100 100) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z495,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),Z495,Z495⟩,⟨Z1310,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1310,Z1310⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u100 100) u102 102),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3489,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z772 u111 111),(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1426,(zp true [14,26,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3680,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.2.2⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [11,19,25] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1654,(zp true [21,26,31] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨Z2992,(zp false [51,57] [40] 1 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z273,(zp true [21,25] [16] 1 0 (by decide)),Z273,Z273⟩,⟨Z1161,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨bk43.2.1.1.1.1,(R (zp true [25,35,41] [] 0 0 (by decide)) u100 100),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 (R u62 Z3268 62) 64),(zp false [5,6,53] [] 0 0 (by decide)),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1326,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102) u103 103),Z1326,Z1326⟩,⟨bk49.1.1.2.2.2.2,(zp false [20] [40,46] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3545,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,22,41] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u93 Z1506 93),(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u120 Z2672 120),(zp false [17,24] [40] 1 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3735,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u93 Z1083 93),(zp true [11,21,59] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1778 u100 100) u102 102),(R (zp true [21,35,59] [] 0 0 (by decide)) u100 100),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨bk107.2.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk43.2.1.2.1.1,(zp true [26,31,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3359,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1356 u92 92),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,30] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3575,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z932,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z932,Z932⟩,⟨(R u62 Z1539 62),(zp true [19,21,62] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨Z2734,(zp false [18,51] [40] 1 0 (by decide)),Z2734,Z2734⟩,⟨Z3811,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 61 5 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.1⟩,⟨Z986,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z986,Z986⟩,⟨(R u93 Z1602 93),(zp true [19,31,62] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2831,(zp false [24,29] [40] 1 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z191 u100 100),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [24,29,51] [] 0 0 (by decide)),(R Z191 u100 100)⟩,⟨Z1113,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨(R Z1966 u40 40),(R (zp true [22,31,35] [] 0 0 (by decide)) u100 100),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z459,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z459,Z459⟩,⟨(R Z1279 u29 29),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3452,(zp false [5,20,30] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,(zp true [14,25,31] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3639,(zp false [9,20,29] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1003,(zp true [11,14,21] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1618,(R (zp true [21,22,38] [] 0 0 (by decide)) u103 103),Z1618,Z1618⟩,⟨(R u62 Z2958 62),(zp false [29,33] [40] 1 0 (by decide)),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1148,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1148,Z1148⟩,⟨Z2175,(R (zp true [25,26,37] [] 0 0 (by decide)) u102 102),Z2175,Z2175⟩,⟨Z3211,(zp false [3,29,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z505,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z505,Z505⟩,⟨Z1314,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp true [35,41,62] [] 0 0 (by decide)) u100 100),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨Z3496,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u72 72) u100 100),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1432,(R (zp true [14,31,38] [] 0 0 (by decide)) u103 103),Z1432,Z1432⟩,⟨Z2648,(zp false [9,51] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3686,(zp false [9,30,57] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1042,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1042,Z1042⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [21,26,41] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2996,(zp false [3,5,6] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1167,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1167,Z1167⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3318,(zp false [5,9,20] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1338,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u78 78) u103 103),Z1338,Z1338⟩,⟨bk113.1.1.1.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3551,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3551,Z3551⟩⟩,⟨⟨Z905,(R (zp true [7,25,31] [] 0 0 (by decide)) u72 72),Z905,Z905⟩,⟨(R u93 Z1515 93),(zp true [14,41,59] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,33] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3765,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z149,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z149⟩,⟨Z1097,(zp true [11,22,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R Z1782 u102 102),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (zp true [25,35] [32] 0 1 (by decide)) u100 100),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1204,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp true [26,35,62] [] 0 0 (by decide)) u100 100),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3378,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1360,(zp true [14,21,25] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk49.1.2.2.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3583,(zp false [6,30,57] [] 0 0 (by decide)),Z3583,Z3583⟩⟩,⟨⟨Z941,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u103 103),Z941,Z941⟩,⟨(R u93 Z1550 93),(zp true [19,22,62] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2757 u56 56),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3818,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 62 4 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z991,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1606,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1606,Z1606⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [24,53] [40] 1 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,19] [32] 0 1 (by decide)),(zp false [24,33,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1127,(zp true [11,26,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R Z2018 u40 40),(zp true [22,31,59] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z474,(zp true [31,41] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u93 Z1286 93),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u103 103),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3458,(zp false [5,20,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1418,(zp true [14,25,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3654,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,37] [32] 0 1 (by decide)) u72 72) u102 102),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨Z1007,(R (zp true [11,14,35] [] 0 0 (by decide)) u100 100),Z1007,Z1007⟩,⟨Z1630,(zp true [21,25,26] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u62 Z2965 62),(zp false [29,57] [40] 1 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z258,(zp true [14,62] [32] 0 1 (by decide)),Z258,Z258⟩,⟨Z1152,(R (zp true [11,38,59] [] 0 0 (by decide)) u103 103),Z1152,Z1152⟩,⟨Z2180,(zp true [25,26,62] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨(R u64 Z3218 64),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z509,(R (zp true [37,62] [32] 0 0 (by decide)) u102 102),Z509,Z509⟩,⟨Z1318,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u103 103),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3505,(zp false [5,29,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R u112 Z822 112),(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1437,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z1437,Z1437⟩,⟨(R Z2653 u56 56),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3710,(zp false [9,51,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.1.1.2.1.2⟩,⟨(R Z1067 u29 29),(zp true [11,19,62] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z304,(zp true [21,41] [16] 1 0 (by decide)),Z304,Z304⟩,⟨Z1187,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [25,38,62] [] 0 0 (by decide)) u103 103),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3325,(zp false [5,9,33] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z559,(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),Z559,Z559⟩,⟨Z1342,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3559,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),Z3559,Z3559⟩⟩,⟨⟨Z920,(R (zp true [7,25,41] [] 0 0 (by decide)) u72 72),Z920,Z920⟩,⟨Z1519,(zp true [19,21,25] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3774,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z159⟩,⟨Z1101,(zp true [11,22,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1852,(R (zp true [21,38,62] [] 0 0 (by decide)) u103 103),Z1852,Z1852⟩,⟨(R u64 Z3063 64),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z359,(zp true [25,62] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1213,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),Z1213,Z1213⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp true [26,38,41] [] 0 0 (by decide)) u103 103),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3395,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78) u103 103),Z618,Z618⟩,⟨Z1364,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1364,Z1364⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3602,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3602,Z3602⟩⟩,⟨⟨Z960,(R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u100 100) u102 102),Z960,Z960⟩,⟨Z1577,(zp true [19,25,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨Z2787,(zp false [20,30] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3847,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 1 (by decide)),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨Z971,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u72 72) u102 102),Z971,Z971⟩,⟨Z1589,(zp true [19,26,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2810 u56 56),(zp false [20,57] [40] 1 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z166,(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z166⟩,⟨Z1106,(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨(R Z1863 u40 40),(zp true [22,25,31] [] 0 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z3076,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (zp true [26,38] [32] 0 1 (by decide)) u103 103),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1224 u56 56),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk45.1.2.2.1.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3417,(zp false [5,17,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1397,(zp true [14,22,25] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3616,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.2⟩,⟨Z996,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u78 78) u100 100),Z996,Z996⟩,⟨(R u93 Z1611 93),(zp true [19,41,59] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,31] [16] 1 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1140,(zp true [11,31,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u62 Z3167 62),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z484,(R (R (zp true [35,37] [32] 0 1 (by decide)) u100 100) u102 102),Z484,Z484⟩,⟨Z1307,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2329,(R (R (R (zp true [35,37,38] [] 0 0 (by decide)) u100 100) u102 102) u103 103),Z2329,Z2329⟩,⟨Z3465,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1423,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1423,Z1423⟩,⟨bk113.2.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3674,(zp false [9,24,57] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),(zp false [17,33,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1025,(zp true [11,14,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u64 Z1640 64),(zp true [21,25,41] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2986,(zp false [33,57] [40] 1 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z267,(zp true [19,62] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1157,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2205,(zp true [25,31,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z3261 u111 111) u128 128),(zp false [5,6,29] [] 0 0 (by decide)),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [38,62] [32] 0 1 (by decide)) u103 103),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1323,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u78 78) u100 100),Z1323,Z1323⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [38,41,62] [] 0 0 (by decide)) u103 103),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3524,(zp false [5,53,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u100 100),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1499 93),(R (R (zp true [14,37,38] [] 0 0 (by decide)) u102 102) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u120 Z2665 120),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3721,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1076 93),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z1754,Z1754⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,5,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z320,(zp true [22,26] [32] 0 0 (by decide)),Z320,Z320⟩,⟨Z1192,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3352,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1353,(zp true [14,19,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3569,(zp false [6,24,29] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z926,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u72 72) u102 102),Z926,Z926⟩,⟨Z1536,(R (zp true [19,21,38] [] 0 0 (by decide)) u103 103),Z1536,Z1536⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3799,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 61 2 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z983,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u72 72) u103 103),Z983,Z983⟩,⟨(R u93 Z1599 93),(R (zp true [19,31,38] [] 0 0 (by decide)) u103 103),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u120 Z2820 120),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z188 u72 72),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R Z188 u72 72)⟩,⟨Z1110,(zp true [11,25,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1962,(zp true [22,25,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [31,35] [16] 1 0 (by decide)) u100 100),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1275 u29 29),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u100 100),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk45.1.2.1.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u100 100),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3436,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z676,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u72 72) u100 100),Z676,Z676⟩,⟨(R Z1410 u92 92),(zp true [14,22,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.2.2.2.1,(zp false [6,18] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3633,(zp false [9,17,29] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.2⟩,⟨Z1000,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1615,(zp true [21,22,26] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2942,(R (zp false [27,57] [40] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(zp false [29,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R Z1144 u88 88),(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 (R u62 Z3174 62) 64),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨Z499,(R (zp true [35,59] [32] 0 1 (by decide)) u100 100),Z499,Z499⟩,⟨Z1311,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u103 103),Z1311,Z1311⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (R (zp true [35,38,41] [] 0 0 (by decide)) u100 100) u103 103),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3491,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [7,21,25] [] 0 0 (by decide)) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1427,(zp true [14,26,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3682,(zp false [9,29,33] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (zp true [21,26,35] [] 0 0 (by decide)) u100 100),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2993 u126 126),(zp false [53,54] [40] 1 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [21,25] [32] 0 1 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1164,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u100 100),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3271 64),(zp false [5,6,57] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1327,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1327,Z1327⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,5] [40] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3546,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u93 Z1507 93),(R (zp true [14,38,41] [] 0 0 (by decide)) u103 103),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2678 u100 100),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3737,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1091,(zp true [11,21,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R (R Z1779 u100 100) u102 102),(R (zp true [21,35,62] [] 0 0 (by decide)) u100 100),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (zp true [22,38] [32] 0 1 (by decide)) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1197 u88 88),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3372,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩,⟨⟨Z602,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u72 72) u78 78),Z602,Z602⟩,⟨(R Z1357 u92 92),(zp true [14,19,59] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3578,(zp false [6,29,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z933,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z933,Z933⟩,⟨(R Z1540 u29 29),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u62 Z2742 62),(zp false [18,53] [40] 1 0 (by decide)),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3813,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 62 0 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z988,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z988,Z988⟩,⟨Z1603,(R (zp true [19,35,41] [] 0 0 (by decide)) u100 100),Z1603,Z1603⟩,⟨(R Z2839 u103 103),(zp false [24,30] [40] 1 0 (by decide)),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(zp false [24,29,54] [] 0 0 (by decide)),(R (R Z192 u72 72) u100 100)⟩,⟨Z1114,(R (zp true [11,26,38] [] 0 0 (by decide)) u103 103),Z1114,Z1114⟩,⟨(R Z1967 u40 40),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z3105,(zp false [3,17,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z463,(R (zp true [31,38] [16] 1 0 (by decide)) u103 103),Z463,Z463⟩,⟨(R u93 Z1281 93),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk109.2.1.1.1.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3454,(zp false [5,20,33] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R (zp true [14,25,35] [] 0 0 (by decide)) u100 100),Z1415,Z1415⟩,⟨bk113.1.2.1.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3641,(zp false [9,20,33] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1004,(zp true [11,14,22] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1623,(zp true [21,22,41] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R u62 Z2959 62),(zp false [29,51] [40] 1 0 (by decide)),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1149,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1149,Z1149⟩,⟨Z2176,(R (zp true [25,26,38] [] 0 0 (by decide)) u103 103),Z2176,Z2176⟩,⟨(R u64 Z3213 64),(zp false [3,29,53] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u100 100),Z1315,Z1315⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3498,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z809,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),Z809,Z809⟩,⟨Z1433,(zp true [14,31,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R Z2650 u56 56),(zp false [9,53] [40] 1 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3688,(zp false [9,33,51] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [11,35] [16] 1 0 (by decide)) u100 100),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z88⟩,⟨(R Z1063 u29 29),(R (zp true [11,19,38] [] 0 0 (by decide)) u103 103),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp true [21,26,59] [] 0 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2997 u126 126),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1173,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u78 78) u103 103),Z1173,Z1173⟩,⟨(R u43 Z2225 43),(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3321,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,22] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1339,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u103 103),Z1339,Z1339⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3553,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z3553,Z3553⟩⟩,⟨⟨Z906,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u100 100),Z906,Z906⟩,⟨(R u93 Z1516 93),(zp true [14,41,62] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk49.2.2.1.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3767,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z150,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),Z150⟩,⟨Z1098,(R (zp true [11,22,35] [] 0 0 (by decide)) u100 100),Z1098,Z1098⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z3047,(zp false [3,9,29] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z352 u103 103),(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1206,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3392,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1361,(zp true [14,21,26] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3585,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩,⟨⟨Z957,(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),Z957,Z957⟩,⟨Z1556,(R (zp true [19,25,37] [] 0 0 (by decide)) u102 102),Z1556,Z1556⟩,⟨(R u120 Z2764 120),(zp false [20,24] [40] 1 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3823,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 5 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z992,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1607,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1607,Z1607⟩,⟨(R u120 (R u104 Z2878 104) 120),(zp false [24,54] [40] 1 0 (by decide)),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.1⟩,⟨Z1128,(R (zp true [11,31,35] [] 0 0 (by decide)) u100 100),Z1128,Z1128⟩,⟨(R Z2020 u40 40),(zp true [22,31,62] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z475,(zp true [31,59] [16] 1 0 (by decide)),Z475,Z475⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u103 103),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3460,(zp false [5,20,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z724,(R (zp true [7,19,25] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨Z1419,(zp true [14,25,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,57] [40] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3656,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u72 72) u103 103),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1008,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1008,Z1008⟩,⟨(R u64 Z1632 64),(zp true [21,25,31] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2970,(zp false [30,53] [40] 1 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z261,(zp true [19,21] [16] 1 0 (by decide)),Z261,Z261⟩,⟨Z1153,(R (zp true [11,38,62] [] 0 0 (by decide)) u103 103),Z1153,Z1153⟩,⟨Z2201,(R (zp true [25,31,35] [] 0 0 (by decide)) u100 100),Z2201,Z2201⟩,⟨(R u64 Z3220 64),(zp false [5,6,17] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1319,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨(R u112 (R u104 Z2479 104) 112),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3517,(zp false [5,29,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1439,(R (R (zp true [14,35,38] [] 0 0 (by decide)) u100 100) u103 103),Z1439,Z1439⟩,⟨(R Z2654 u56 56),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3712,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,38] [16] 1 0 (by decide)) u103 103),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨(R Z1068 u29 29),(zp true [11,21,22] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,31,38] [] 0 0 (by decide)) u103 103),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z307,(zp true [21,41] [32] 0 1 (by decide)),Z307,Z307⟩,⟨Z1188,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨bk107.1.2.2.1.2.1,(zp true [25,41,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3328,(zp false [5,9,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z565,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u72 72) u100 100),Z565,Z565⟩,⟨Z1343,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3560,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z3560,Z3560⟩⟩,⟨⟨Z921,(R (zp true [7,25,59] [] 0 0 (by decide)) u72 72),Z921,Z921⟩,⟨Z1531,(zp true [19,21,26] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk113.2.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3793,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z160⟩,⟨Z1102,(zp true [11,22,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1853,(zp true [21,41,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u64 Z3065 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z365,(zp true [26,31] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1215,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1215,Z1215⟩,⟨bk107.2.2.1.1.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u103 103),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3397,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3397,Z3397⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u72 72) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1365,(R (zp true [14,21,38] [] 0 0 (by decide)) u103 103),Z1365,Z1365⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3603,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3603,Z3603⟩⟩,⟨⟨Z967,(R (R (R (zp true [7,35,38] [] 0 0 (by decide)) u72 72) u100 100) u103 103),Z967,Z967⟩,⟨Z1578,(zp true [19,25,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2801,(zp false [20,33] [40] 1 0 (by decide)),Z2801,Z2801⟩,⟨Z3854,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
