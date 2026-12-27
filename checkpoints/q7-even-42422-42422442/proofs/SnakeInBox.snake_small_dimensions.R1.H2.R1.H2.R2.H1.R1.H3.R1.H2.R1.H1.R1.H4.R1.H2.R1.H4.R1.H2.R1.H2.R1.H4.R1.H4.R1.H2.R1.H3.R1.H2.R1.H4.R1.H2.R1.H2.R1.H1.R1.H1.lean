import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s38498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1121531563521802424) (lf 87970862825492) (lf 57349)) (node (lf 10773096719422698307588) (lf 927848736896958504) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 33539064487963) (lf 7600833269868454576168) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564270233) (lf 950367284923760682) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261111943) (lf 3260685) (lf 8707610890496253411364) (lf 110512261111943)) (node (lf 101716168319113) (lf 1135043458626453624) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115624272048) (lf 7527136367765052981292) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 936836692550746120) (lf 1876163) (lf 1876163))) (node (node (lf 3422740499) (lf 3326269) (lf 6789194546121779052586) (lf 3422740499)) (node (lf 26941189316623) (lf 1116992772810670134) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214667) (lf 8265042165009354391606) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 1062927584632881164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 1044949469739221052) (lf 7969822190145161576584)) (node (lf 134152768077988) (lf 9297978751853001097240) (lf 134152768077988) (lf 134152768077988)) (node (lf 14027432081) (lf 8265096221399022469198) (lf 14027432081) (lf 14027432081)) (node (lf 15638077617) (lf 1098979471933243404) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1597579) (lf 8389615677) (lf 828752502127525924) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 109964249595950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126002723126591642) (lf 7084387486198430908456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1071972721737187378) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3408159) (lf 8707655926492527198244) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 774706006990356510) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125907840344261) (lf 9298077842039919706156) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 7010510420318724866056) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876933) (lf 3457357) (lf 1071950177185005610) (lf 10268876933)) (node (lf 91277957943850287122169870) (lf 1135012668878323776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 9298023806540972556346) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 747687700647411724) (lf 16846282987) (lf 16846282987))) (node (node (lf 10738679956) (lf 3219847) (lf 10738679956) (lf 10738679956)) (node (lf 105015777091735) (lf 8265069170114444247064) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 950360685572194312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 1071984262045827084) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13221568645) (lf 16846282943) (lf 801737501433020464) (lf 13221568645)) (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356146207) (lf 8265060171711282511912) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843421) (lf 1044951125180874820) (lf 1843421) (lf 1843421))) (node (node (lf 43433863667727) (lf 3326247) (lf 1098968476816998436) (lf 43433863667727)) (node (lf 59926672416811) (lf 927833891879370792) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 864793387331960878) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 9002803816279254106120) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671546515) (lf 3539287) (lf 936845484885508144) (lf 10671546515)) (node (lf 11879686313) (lf 1008922874427998292) (lf 11879686313) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 9150503900445091135552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 936839987327189004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 105014031999119) (lf 112163273441356) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279136297) (lf 8264916051025648255006) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 116011630624780) (lf 974871) (lf 974871)) (node (lf 16712114389) (lf 6494001589552452780046) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 107762877497404) (lf 11208417415)) (node (lf 57727649128457) (lf 1117002671837872200) (lf 57727649128457) (lf 57727649128457)) (node (lf 864796144299327646) (lf 1008900880973807660) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013430876934635680) (lf 1062924286097981448) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 97316511015049) (lf 3277107) (lf 8560118003799113007142) (lf 97316511015049)) (node (lf 59927477723149) (lf 100065222246446) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485861384) (lf 1008922871206674478) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757368004680) (lf 7674701293364533772296) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 88520954929289) (lf 3309923) (lf 1062950674377441336) (lf 88520954929289)) (node (lf 12282388627) (lf 9150341748868272947224) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 8265069196502723313736) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958123) (lf 855780690384781324) (lf 1958123) (lf 1958123))) (node (node (lf 10805780625) (lf 1135014318682636312) (lf 10805780625) (lf 10805780625)) (node (lf 136901614297257) (lf 9150449838557864919070) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901717) (lf 116009483075620) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 828740400788733966) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548871) (lf 2056315) (lf 747678906030800916) (lf 548871)) (node (lf 10773348923200854310916) (lf 878301994438541356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 94905178124558541550600218) (lf 9297933724652820332584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 1071972721200316458) (lf 761939) (lf 761939))) (node (node (lf 110511187435657) (lf 3326223) (lf 765702100633337892) (lf 110511187435657)) (node (lf 128105521225897) (lf 83572547764248) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115221553312) (lf 9150449846254446313516) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3440961) (lf 8560081977201117233194) (lf 12013707411)) (node (lf 61026184060943) (lf 918836588229263418) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 9150503894947532996662) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 81367887151116) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3959676955) (lf 3178869) (lf 1099005860212703292) (lf 3959676955)) (node (lf 1499191) (lf 7527136356769936703512) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 9298276019115222040654) (lf 15101206673) (lf 15101206673)) (node (lf 130857723101360) (lf 127550328635404) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 872488965) (lf 8389369917) (lf 1062939682751217700) (lf 872488965)) (node (lf 100616656707719) (lf 136352529055790) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723839311917) (lf 9297996775047603634216) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056347) (lf 1044951124375568440) (lf 2056347) (lf 2056347))) (node (node (lf 11476885643) (lf 3522847) (lf 7010591500505180471332) (lf 11476885643)) (node (lf 102815948431499) (lf 918821195066474526) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747289221) (lf 9298086849239174463532) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220741) (lf 3457359) (lf 8707908131370195288106) (lf 1220741)) (node (lf 26941189365801) (lf 1008916277358231624) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306960629957) (lf 7822338323837052616762) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 828752495148040204) (lf 15772246187) (lf 15772246187))) (node (node (lf 14765211796) (lf 3383707) (lf 14765211796) (lf 14765211796)) (node (lf 135802505322663) (lf 9298167903037351002136) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 950373879711924232) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250566740) (lf 747685508603494414) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1105927) (lf 16779165886) (lf 1062946279820984368) (lf 1105927)) (node (lf 57727649128487) (lf 918841539252813888) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638307647519) (lf 9298086847040151207976) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 1062977069569114216) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3244331) (lf 8707908128071660404772) (lf 87420906365063)) (node (lf 33538124898317) (lf 1134999474738790440) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259987013) (lf 927847081589604398) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7674674271766769500168) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3539291) (lf 1098975073886765104) (lf 12282159239)) (node (lf 106114751733905) (lf 1135030261064368224) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858300559) (lf 9150512907644345892928) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 828755793682972684) (lf 16980484301) (lf 16980484301))) (node (node (lf 855771900802154638) (lf 136352529252472) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 66524816023577) (lf 837756396002197534) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 134154579509260) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 8781397854696597929998) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 130852622024764) (lf 40133852209159)) (node (lf 101716168335525) (lf 1008918479804039244) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592317) (lf 7379517379178834346028) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 6789041405042750504968) (lf 843877) (lf 843877))) (node (node (lf 114910844559503) (lf 3473719) (lf 882796790993616934) (lf 114910844559503)) (node (lf 130304007577765) (lf 112159850332206) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7084387493895012302902) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757367775272) (lf 8560226073697495678984) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 101715631349909) (lf 3228009) (lf 8707746009480191049784) (lf 101715631349909)) (node (lf 1089973376620322962) (lf 7379472332187444281368) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1513262256791060552) (lf 9298113886230101524552) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1958095) (lf 1062946276330831884) (lf 1958095) (lf 1958095))) (node (node (lf 15100813457) (lf 878301993499017246) (lf 15100813457) (lf 15100813457)) (node (lf 16711688377) (lf 7822338308443889827870) (lf 16711688377) (lf 16711688377)) (node (lf 6510288921) (lf 950357389050527782) (lf 6510288921) (lf 6510288921)) (node (lf 8121147449) (lf 855761998687207438) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1106053) (lf 16980599019) (lf 8707655917696434176020) (lf 1106053)) (node (lf 11342749829) (lf 878307491996762156) (lf 11342749829) (lf 11342749829)) (node (lf 105015911211163) (lf 1116985074618056744) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 116010288382000) (lf 679963) (lf 679963))) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 8560054952304818077732) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 900803498022076440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069))) (node (node (lf 46730922074117) (lf 3260741) (lf 828755793951522858) (lf 46730922074117)) (node (lf 34637770743823) (lf 1116994971833925690) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388921925) (lf 9298113876334496874550) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 93469226123276) (lf 7315742763) (lf 7315742763))) (node (node (lf 1532059) (lf 3309941) (lf 9003074061943710777406) (lf 1532059)) (node (lf 34638307680295) (lf 7600959361861928157208) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 9298276029010826690656) (lf 1745107) (lf 1745107)) (node (lf 7986913395) (lf 1044939574134423564) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 139104664527069) (lf 855775199403425830) (lf 1409392645)) (node (lf 100066833784966) (lf 927848737836482614) (lf 100066833784966) (lf 100066833784966)) (node (lf 1423205656064114732) (lf 7822284270745919422504) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321741) (lf 116011630624828) (lf 6510321741) (lf 6510321741))) (node (node (lf 1207006482449645572) (lf 3260709) (lf 8781478931584518651940) (lf 1207006482449645572)) (node (lf 128655344107691) (lf 1116979578671136798) (lf 128655344107691) (lf 128655344107691)) (node (lf 8412670170696942895236) (lf 9150593961442522431532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3293521) (lf 7010591507102250238000) (lf 1237015)) (node (lf 11215908654132681343016) (lf 954875280852942924) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1062970472298815690) (lf 7527172407557188288576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788191944845590572) (lf 1044925280483049484) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10551960982613777399830) (lf 107212585435160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076626847213796245654) (lf 8264898036627138740254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 116008006303756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 855771899660582926) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617434119) (lf 8389599297) (lf 101165807665208) (lf 2617434119)) (node (lf 31339370061861) (lf 1116999922857476160) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575611) (lf 9298275998224501112872) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 738665108095467528) (lf 778319) (lf 778319))) (node (node (lf 113810124955783) (lf 3457327) (lf 6789194543922755797030) (lf 113810124955783)) (node (lf 26941055082509) (lf 864785696119324716) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 1008916274136809518) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 3440993) (lf 8560226095687728234544) (lf 31337759301641)) (node (lf 864788446778294416) (lf 6715326495137909162008) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405532684431) (lf 9298113881832055013440) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 936842186350477324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12953329823) (lf 878304192119652376) (lf 12953329823) (lf 12953329823)) (node (lf 11511308769138242289688) (lf 7084369466302363254814) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728663) (lf 950352989795991572) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 8781415869095107444750) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9740205143286557491204) (lf 3178761) (lf 936856485370658884) (lf 9740205143286557491204)) (node (lf 97318121824393) (lf 1008919579315667022) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575929) (lf 8264961094718503436332) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 8559928836122088685576) (lf 876647) (lf 876647))) (node (node (lf 114910844690577) (lf 3277113) (lf 1071947978161750054) (lf 114910844690577)) (node (lf 129754184655018) (lf 138548129792046) (lf 129754184655018) (lf 129754184655018)) (node (lf 8560262142083443769540) (lf 9297996782744185028662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 9003056017858387312648) (lf 15638257833) (lf 15638257833))) (node (node (lf 101715631349897) (lf 3178861) (lf 1062953972912341052) (lf 101715631349897)) (node (lf 12013838485) (lf 9150359763266782461976) (lf 12013838485) (lf 12013838485)) (node (lf 14027448521) (lf 7822347340931912024140) (lf 14027448521) (lf 14027448521)) (node (lf 16040960209) (lf 936846584397053964) (lf 16040960209) (lf 16040960209))) (node (node (lf 123708011454617) (lf 918841536971112478) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184553) (lf 9298167906335885885470) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272277) (lf 950373881725190182) (lf 15101272277) (lf 15101272277)) (node (lf 8121032761) (lf 1062927584633257998) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1138823) (lf 2056379) (lf 1062930883168141332) (lf 1138823)) (node (lf 1026915284316102788) (lf 1116999921515298860) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 855786745484361882) (lf 7822239234749645635624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 950360688390766642) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399556) (lf 3473689) (lf 792723698397610020) (lf 7379454317793767399556)) (node (lf 1400875) (lf 1008889889079164952) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 7600977387255553949740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 6272640657369000624136) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268876947) (lf 3424585) (lf 882798990016872490) (lf 10268876947)) (node (lf 61027123585063) (lf 927847086018904128) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 7379562422871689527354) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 104464342564876) (lf 16040960235) (lf 16040960235))) (node (node (lf 12550627475) (lf 3424633) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407757334) (lf 7822338305145354944536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 87970057707528) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1062957271447273484) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 139105000063196) (lf 792727003643379754) (lf 4630683653)) (node (lf 126456052375686) (lf 878307492936286266) (lf 126456052375686) (lf 126456052375686)) (node (lf 35738356244527) (lf 7527172394363048755240) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369933) (lf 129756532932668) (lf 8389369933) (lf 8389369933))) (node (node (lf 1207006484530044932) (lf 3211559) (lf 936838887815741476) (lf 1207006484530044932)) (node (lf 1417261) (lf 837761899331797032) (lf 1417261) (lf 1417261)) (node (lf 4899528711) (lf 864791188308672558) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 7010555456314998652936) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691241495) (lf 3539285) (lf 8707691961886615994416) (lf 3691241495)) (node (lf 1369129474381430824) (lf 954876380364570702) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 44535523139655) (lf 9150485886046581620800) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 765703198936973324) (lf 16980484331) (lf 16980484331))) (node (node (lf 88521357615247) (lf 13087408174) (lf 88521357615247) (lf 88521357615247)) (node (lf 35737953558569) (lf 7379472335485979164702) (lf 35737953558569) (lf 35737953558569)) (node (lf 680007) (lf 116010288283660) (lf 680007) (lf 680007)) (node (lf 139104933028053) (lf 6272631653468280750094) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 1044936279357980728) (lf 13355786375)) (node (lf 57728185999397) (lf 918844288233209928) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911309471) (lf 900814488306303020) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 74770817318920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 927828394321764490) (lf 3244337) (lf 8560081975002093977638) (lf 927828394321764490)) (node (lf 59926672416781) (lf 954857688666898476) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 1117004865827602478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1044909887320457224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84628054252196339615170568) (lf 3162467) (lf 8707800049377184710706) (lf 84628054252196339615170568)) (node (lf 11289920815357227327522) (lf 6715371531134182948888) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1071971074416623758) (lf 7822338331533634011208) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1648378493627318318) (lf 1098971775351734284) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 123705863954585) (lf 927848735823216664) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711622839) (lf 8264979101420431556638) (lf 16711622839) (lf 16711622839)) (node (lf 1108004269683425430) (lf 14161281084) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023667) (lf 8781442890692871716878) (lf 2023667) (lf 2023667)))) (node (node (node (lf 84122371432583) (lf 3326217) (lf 6789149506826970382372) (lf 84122371432583)) (node (lf 128104447402121) (lf 1117009268907638868) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 8264979109117012951084) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 792721504474628104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936845490254913678) (lf 3178813) (lf 8560172046994641551398) (lf 936845490254913678)) (node (lf 34637904994347) (lf 918834389206007862) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016101) (lf 792711602964119564) (lf 16712016101) (lf 16712016101))) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 1044942872669356092) (lf 6789122479188201341064)) (node (lf 16443187365) (lf 7084369463003828371480) (lf 16443187365) (lf 16443187365)) (node (lf 14027432137) (lf 9298113888429124780108) (lf 14027432137) (lf 14027432137)) (node (lf 16040730801) (lf 936849882931986444) (lf 16040730801) (lf 16040730801))) (node (node (lf 319523) (lf 1135014319085289502) (lf 319523) (lf 319523)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 8781505941087655018510) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 90117) (lf 9187586568371679461560) (lf 882793497827508244) (lf 90117)) (node (lf 10773348923201055662114) (lf 1008913530189774888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 33539064422427) (lf 7822194198753371848744) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 950373881993625642) (lf 16711884953) (lf 16711884953))) (node (node (lf 84122371432581) (lf 3293453) (lf 6494019616045590200356) (lf 84122371432581)) (node (lf 128105521160357) (lf 711652313672171544) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115624272032) (lf 7600923344060025405484) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925351) (lf 1044923083607834632) (lf 1925351) (lf 1925351))) (node (node (lf 3422773267) (lf 3326271) (lf 792726996932493354) (lf 3422773267)) (node (lf 61026184060967) (lf 1135007171320184886) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 9298059833138968330294) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 765693303332175884) (lf 16712016073) (lf 16712016073))) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 1062963868517138492) (lf 7969822190145161560200)) (node (lf 134152768077972) (lf 8264979098121896673304) (lf 134152768077972) (lf 134152768077972)) (node (lf 15101206729) (lf 9298113889528636407886) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 104457765879820) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1597587) (lf 8389566573) (lf 90170691387428) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 112163272884270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738222026797) (lf 7822257249148155150376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 1098994319501459506) (lf 1728667) (lf 1728667))) (node (node (lf 10403045515) (lf 3440927) (lf 9002803831672416895012) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 819742003264143390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 7822347323339725979692) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 1253525) (lf 3359055) (lf 1098971775351881770) (lf 1253525)) (node (lf 91277957943850287122137102) (lf 918844284810657864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 8265042167208377647162) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 765702099425329164) (lf 16040943819) (lf 16040943819))) (node (node (lf 120957017735316) (lf 3391869) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015642841255) (lf 8265096191712208519192) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 116007604027400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250681444) (lf 1099005860212703244) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 11074183301) (lf 16577847487) (lf 828759099197292592) (lf 11074183301)) (node (lf 57727112241189) (lf 1116999922454822970) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 9150503887250951602216) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1062965523690389572) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961593105863866925062) (lf 3457321) (lf 8707718976887310499876) (lf 9961593105863866925062)) (node (lf 33538124898341) (lf 954855489643642920) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 1008908577555300398) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 801715504489578504) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282159251) (lf 3359067) (lf 1044931877553012784) (lf 12282159251)) (node (lf 106114751766673) (lf 1117009265485086804) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 9298077853035035983936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 1044926379994693644) (lf 16980484325) (lf 16980484325))) (node (node (lf 720663361889681550) (lf 113262785069134) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 66524279136281) (lf 9150359766565317345310) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 116012436029452) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 6789149494732342476814) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 114359947362364) (lf 13356032135)) (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 1116987273641312300) (lf 1581121) (lf 1581121)) (node (lf 123709823844512) (lf 720654014831771656) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 114908697059465) (lf 3359031) (lf 8707691956389057855526) (lf 114908697059465)) (node (lf 97318390292645) (lf 102264245534766) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 1117015860944044078) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004648) (lf 8560145008904202862600) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 101715631349911) (lf 3342691) (lf 1071957873766400056) (lf 101715631349911)) (node (lf 16308953267) (lf 6715389545532692463640) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 9150512912042392404040) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 882802288551657484) (lf 16040943823) (lf 16040943823))) (node (node (lf 12953329817) (lf 878294296917508126) (lf 12953329817) (lf 12953329817)) (node (lf 136901614297241) (lf 9298023791147809767454) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385241) (lf 1062965521542905892) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 7010591488410552565774) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 155659) (lf 8389615675) (lf 6494019607249497178132) (lf 155659)) (node (lf 11611218085) (lf 878304193461829676) (lf 11611218085) (lf 11611218085)) (node (lf 105015911276715) (lf 864783491727212584) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931))) (node (node (lf 110512261177481) (lf 3178773) (lf 7010528450110397169700) (lf 110512261177481)) (node (lf 128105521160329) (lf 819738704729260056) (lf 128105521160329) (lf 128105521160329)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 6493992579054663139336) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 8707655929791062081578) (lf 7748434236364146507923)) (node (lf 34637770743847) (lf 927843787484020794) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 9298077847537477845046) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 1044916484389896204) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1302683) (lf 3195253) (lf 1071986461069115452) (lf 1302683)) (node (lf 34638441930803) (lf 8265006119719660945432) (lf 34638441930803) (lf 34638441930803)) (node (lf 8265082710607389065360) (lf 9150593983432754987092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 130857454665904) (lf 129749620326412) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 1409359877) (lf 68727329366077) (lf 792724804620124198) (lf 1409359877)) (node (lf 127005875314855) (lf 138551552344110) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423172670715281452) (lf 7379562412976084877352) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1126020867216195738) (lf 1062965522885083192) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 13624500363) (lf 3178789) (lf 7674674287159932289060) (lf 13624500363)) (node (lf 129205167038635) (lf 927828394321231902) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172896167502018) (lf 8265096202707324796972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 6789167505832317108232) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408773) (lf 3490127) (lf 9003074050948594499626) (lf 14295408773)) (node (lf 35737416622125) (lf 1117002668415320136) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 9150593969139103825978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 90163980304396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14765260948) (lf 3244417) (lf 14765260948) (lf 14765260948)) (node (lf 7010591510958326464662) (lf 9298275989428408090648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 936823495659749384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 765699907113009166) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1006706695) (lf 16510730430) (lf 1071953479075741744) (lf 1006706695)) (node (lf 31338833174537) (lf 927848738507571264) (lf 31338833174537) (lf 31338833174537)) (node (lf 11732417495893935570990) (lf 9298113868637915480104) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1810637) (lf 1099005866588143720) (lf 1810637) (lf 1810637))) (node (node (lf 113809185431687) (lf 3260715) (lf 9003056033251550101540) (lf 113809185431687)) (node (lf 59927477723179) (lf 94567664042028) (lf 59927477723179) (lf 59927477723179)) (node (lf 40136939708425) (lf 1008911876090232878) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 8707718983484380266544) (lf 6715326495144419672198)) (node (lf 12953460905) (lf 1135043455203901560) (lf 12953460905) (lf 12953460905)) (node (lf 114912858267791) (lf 9298086860234290741312) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 93462515236876) (lf 16980484269) (lf 16980484269))) (node (node (lf 855771350710796430) (lf 138551552508028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524279021593) (lf 864777994169073694) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 950352989393338382) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618513108) (lf 6494019603950962294798) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 134151156957244) (lf 40133852209157)) (node (lf 92919941079177) (lf 1117004870861127756) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356228145) (lf 7527091331768779194412) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 639585917903945736) (lf 876645) (lf 876645))) (node (node (lf 97317584773257) (lf 3506487) (lf 936839987327369254) (lf 97317584773257)) (node (lf 96768634470564) (lf 116557896908846) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311039013001) (lf 7527109351664846848054) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757233557544) (lf 8707800026287440527368) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 119307817394325) (lf 3260777) (lf 9003074058645175894072) (lf 119307817394325)) (node (lf 12416606373) (lf 7600833261072361553944) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573325) (lf 9150593976835685220424) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 1071953475719790604) (lf 16040943823) (lf 16040943823))) (node (node (lf 15101075617) (lf 878304192522305566) (lf 15101075617) (lf 15101075617)) (node (lf 12416524441) (lf 8265096195010743402526) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 950360687585460262) (lf 8120901705) (lf 8120901705)) (node (lf 8121131113) (lf 882783596854083598) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138821) (lf 16980598971) (lf 8707691946493453205524) (lf 1138821)) (node (lf 15369314469) (lf 918828887084204067) (lf 15369314469) (lf 15369314469)) (node (lf 138001528610987) (lf 1134999473395974184) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 950367285326413872) (lf 614427) (lf 614427))) (node (node (lf 7379454313395251101828) (lf 3375385) (lf 8707628904894762926116) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 918817896531591192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 7674584199774221926408) (lf 7315726437) (lf 7315726437))) (node (node (lf 1243006692703223812) (lf 3293509) (lf 8560118005998136262698) (lf 1243006692703223812)) (node (lf 61027123585067) (lf 1135009370343440442) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 9150593966940080570422) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 96767761055756) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671579283) (lf 3252619) (lf 8560226106682844512324) (lf 10671579283)) (node (lf 93694038668630720082395158) (lf 7822320290746845429784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 116009886015530) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1062953972912341004) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 882796797167697958) (lf 2483134469)) (node (lf 126456052383911) (lf 1008913531129298998) (lf 126456052383911) (lf 126456052383911)) (node (lf 1423205656265465900) (lf 8265006128515753967656) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8389402717) (lf 127550328823868) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797121270128132100) (lf 3309861) (lf 9002839860469435924516) (lf 9887797121270128132100)) (node (lf 128654404575370) (lf 1134993977180651550) (lf 128654404575370) (lf 128654404575370)) (node (lf 8412670172895966150788) (lf 9298167914032467279916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 3375445) (lf 7231952435987167510576) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 1008918476381487180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1062970472097464516) (lf 7600959383852160712768) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 1062939679260966924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10551960982613777399822) (lf 107212988088350) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651826838) (lf 9297915704756752678942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778329) (lf 116009482878988) (lf 778329) (lf 778329)) (node (lf 16980549875) (lf 882793497424855054) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 9597689991) (lf 8389402689) (lf 855785095008075832) (lf 9597689991)) (node (lf 26940786647049) (lf 1135012667535654947) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372703) (lf 819749693805674540) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 765686706262343688) (lf 778271) (lf 778271))) (node (node (lf 711647915559436422) (lf 3506479) (lf 792724797909237798) (lf 711647915559436422)) (node (lf 59926672416805) (lf 900814493138354220) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 1135017065582231598) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 855758700152324104) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759285257) (lf 3473761) (lf 9003074054247129382960) (lf 31337759285257)) (node (lf 1466419) (lf 6862900447727854010392) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656582) (lf 9150593972437638709312) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298226494919463764140) (lf 1044928579017981964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15100813471) (lf 878307490654584856) (lf 15100813471) (lf 15100813471)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 116008409333780) (lf 2023623) (lf 2023623)) (node (lf 2040055) (lf 6789194530728616263694) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9740205152082650513412) (lf 3211529) (lf 1044949473497514064) (lf 9740205152082650513412)) (node (lf 128104984289447) (lf 1117005970372755534) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575921) (lf 9150404810258172526636) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 666607515668217864) (lf 942183) (lf 942183))) (node (node (lf 792721505079378056) (lf 3309881) (lf 1098969576328626214) (lf 792721505079378056)) (node (lf 129753983303844) (lf 837769595913191478) (lf 129753983303844) (lf 129753983303844)) (node (lf 7969930299079227113608) (lf 7379562420672666271798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 9003074032256896827400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 119307817394313) (lf 3195245) (lf 1071961172301299772) (lf 119307817394313)) (node (lf 16443138213) (lf 9297933715856727310360) (lf 16443138213) (lf 16443138213)) (node (lf 114912858284177) (lf 9150512914241415659596) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040960177) (lf 1044932977064558604) (lf 16040960177) (lf 16040960177))) (node (node (lf 123708011454609) (lf 927848736225869854) (lf 123708011454609) (lf 123708011454609)) (node (lf 136902151184537) (lf 9298275992726942973982) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368585) (lf 1062965521677123622) (lf 14564368585) (lf 14564368585)) (node (lf 8120901689) (lf 1071934784022216718) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1204359) (lf 16846315707) (lf 747687708834709540) (lf 1204359)) (node (lf 1368103) (lf 1135014320024813612) (lf 1368103) (lf 1368103)) (node (lf 1126004372998078634) (lf 8264961092519480180776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 950367285460631602) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3490073) (lf 7010555471708161441828) (lf 1138699)) (node (lf 32438747504683) (lf 1116976280136253464) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 6494001586253917896712) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268876947) (lf 3457353) (lf 936842186350624810) (lf 10268876947)) (node (lf 61026049777679) (lf 954868683783176256) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 7527136375461634375738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 114359947362316) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550627467) (lf 3449251) (lf 12550627467) (lf 12550627467)) (node (lf 105015777091763) (lf 8265060162915189489688) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327672045637) (lf 950350789967396872) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 1044949469739221004) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 1139548161054703836) (lf 93469226270762) (lf 4630814725)) (node (lf 1384489) (lf 900827140340645946) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 7600959370658021179432) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 130856044576828) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3227943) (lf 1044925280483246116) (lf 1171471)) (node (lf 26941055131685) (lf 864783497096069160) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 1008906378532012078) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 7674638242969750470664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671562903) (lf 3359063) (lf 9002839867066505691184) (lf 10671562903)) (node (lf 1369129474381414440) (lf 1008919575893114958) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 61028331806735) (lf 9298059838636526469184) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 792724797103849484) (lf 15906726093) (lf 15906726093))) (node (node (lf 105014166282391) (lf 107214867136570) (lf 105014166282391) (lf 105014166282391)) (node (lf 35737953558553) (lf 7527046288075924013086) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 116010422517772) (lf 679959) (lf 679959)) (node (lf 16980582645) (lf 6789140487533087719438) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1062950677867495480) (lf 10134610055)) (node (lf 57727112224777) (lf 927851487487967304) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325111) (lf 918828887084220460) (lf 12819325111) (lf 12819325111)) (node (lf 123709890896033) (lf 882780298318807048) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 927828394321764486) (lf 3162419) (lf 801731997163995174) (lf 927828394321764486)) (node (lf 33538124849165) (lf 1008900884195442732) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 1135019264605519918) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1062924286098374664) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560988168) (lf 3195235) (lf 882806686598266936) (lf 10330573028832560988168)) (node (lf 11289920813158002606098) (lf 7084306412609045069848) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1071970524325265550) (lf 8265060189303468556360) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503516619794991923246) (lf 801737494051029004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106113677910161) (lf 954870333587488792) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288719529) (lf 9297996769550045495326) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 950352990869733412) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 801718803024461838) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 92918464454791) (lf 3178765) (lf 747687702123823140) (lf 92918464454791)) (node (lf 101716705222821) (lf 1135023667417153620) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691389089) (lf 9150422824656682041388) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 828750301493657608) (lf 1892581) (lf 1892581))) (node (node (lf 936845490254913672) (lf 3195197) (lf 8560226090190170095654) (lf 936845490254913672)) (node (lf 26941189349391) (lf 927841588460765238) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 8265006136212335362102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 828740400519954444) (lf 15638241481) (lf 15638241481))) (node (node (lf 7969714099905612644488) (lf 3342701) (lf 1062957271447273532) (lf 7969714099905612644488)) (node (lf 16443187349) (lf 7822239225953552613400) (lf 16443187349) (lf 16443187349)) (node (lf 114912724066449) (lf 9150593979034708475980) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906709713) (lf 1044936275599491084) (lf 15906709713) (lf 15906709713))) (node (node (lf 352291) (lf 878296496611885096) (lf 352291) (lf 352291)) (node (lf 34638710399027) (lf 7084324435803647606824) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 950360687853895722) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 9002866869972572291086) (lf 136905641107641) (lf 136905641107641)))))) (node (node (node (node (node (lf 90119) (lf 1121531562716496056) (lf 936836693356052500) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 67624059232299) (lf 8264916056523206393896) (lf 67624059232299) (lf 67624059232299)) (node (lf 9150593986187708924056) (lf 1044951123436044330) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 92918464454789) (lf 3326221) (lf 6567806592340562624548) (lf 92918464454789)) (node (lf 128104447385737) (lf 756688309945958424) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624206496) (lf 7822284272944942678060) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 1062937482117349384) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3350935) (lf 7010555475006696325162) (lf 10134659219)) (node (lf 34637904994319) (lf 864793392700719162) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772262603) (lf 7822338321638029361206) (lf 15772262603) (lf 15772262603)) (node (lf 16712016041) (lf 792714901499052044) (lf 16712016041) (lf 16712016041))) (node (node (lf 1269787) (lf 3342703) (lf 1062977062656868412) (lf 1269787)) (node (lf 134152365310100) (lf 9150422813661565763608) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085524113) (lf 9150593980134220103758) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857723297968) (lf 107756703416332) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 873778601320824964) (lf 8389566525) (lf 936838893184614436) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 113262784528430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723839311931) (lf 8264979106917989695528) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 116010825252920) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3473695) (lf 801730897652367396) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 864777999537930270) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111478853765) (lf 8265069181109560524844) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295441557) (lf 3408207) (lf 8707718980185845383210) (lf 14295441557)) (node (lf 91277957943849737030778894) (lf 927851484065415240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 9150485882748046737466) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 792723697592205324) (lf 16040943787) (lf 16040943787))) (node (node (lf 120957017735316) (lf 3416479) (lf 120957017735316) (lf 120957017735316)) (node (lf 100617327796375) (lf 9150539907251877609496) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 950367282642059272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 1099008059235991564) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 13221666949) (lf 16779231470) (lf 96767761154096) (lf 13221666949)) (node (lf 31339370061863) (lf 1135014320964337722) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148511) (lf 9298077839840896450600) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 1098994320709419076) (lf 16980353237) (lf 16980353237))) (node (node (lf 87420906365067) (lf 3162411) (lf 8560226089090658467876) (lf 87420906365067)) (node (lf 24741897609229) (lf 1008898685172187176) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 900825483422728238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 7674647250169005228040) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546503) (lf 3391835) (lf 1062946276330930224) (lf 10671546503)) (node (lf 12953460909) (lf 1135023663994601556) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929432590) (lf 7822347334334842257472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 792726996127137804) (lf 15906676941) (lf 15906676941))) (node (node (lf 855771900802187414) (lf 116561319952468) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35737953443865) (lf 9297933719155262193694) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 127557509644300) (lf 1777875) (lf 1777875)) (node (lf 16980549861) (lf 747675607495917582) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 127554087092284) (lf 7305658333200028598407)) (node (lf 89462576903014139050622984) (lf 927853686511222860) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356260921) (lf 1135001672419229740) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709823778976) (lf 6124958618387998687240) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 97317584773263) (lf 3408183) (lf 9002839861568947552294) (lf 97317584773263)) (node (lf 130304007577771) (lf 105562780467246) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 1135030259721961518) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 7674728314962298044424) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 101715094462601) (lf 3178857) (lf 1098979471933276216) (lf 101715094462601)) (node (lf 12550824083) (lf 6862963498122637312024) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 9298086864632337252424) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 936845484885409804) (lf 1958119) (lf 1958119))) (node (node (lf 15100813465) (lf 878296495940796446) (lf 15100813465) (lf 15100813465)) (node (lf 12953526441) (lf 8265042151815214858270) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 950352991003951142) (lf 6510288969) (lf 6510288969)) (node (lf 8121147509) (lf 7231952417295469838350) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 548875) (lf 2072827) (lf 765693304540315668) (lf 548875)) (node (lf 95119098552453) (lf 864785690750451747) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911276699) (lf 918826688060964904) (lf 105015911276699) (lf 105015911276699)) (node (lf 761883) (lf 950357389721616432) (lf 761883) (lf 761883))) (node (node (lf 110512261243017) (lf 3227925) (lf 7231889378995314442276) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 837753103238774808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3195205) (lf 9002803834970951778346) (lf 1220629)) (node (lf 25841409253391) (lf 954865385248292922) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 9298086854736732602422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1062930883167813644) (lf 1925227) (lf 1925227))) (node (node (lf 1269907) (lf 3228021) (lf 1099008059235991612) (lf 1269907)) (node (lf 31339772796967) (lf 9150449835259330035736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 9298167936022699835476) (lf 1728595) (lf 1728595)) (node (lf 129757943038128) (lf 130849266171916) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 2483101701) (lf 114852565098911132447113276) (lf 828753601639153702) (lf 2483101701)) (node (lf 127004935774343) (lf 878304194132918326) (lf 127004935774343) (lf 127004935774343)) (node (lf 11658900736126696767532) (lf 7527136365566029725736) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810525) (lf 1071972722139840568) (lf 1810525) (lf 1810525))) (node (node (lf 909820593553129611) (lf 3195173) (lf 8560118002699601379364) (lf 909820593553129611)) (node (lf 129205167022219) (lf 954849992085504030) (lf 129205167022219) (lf 129205167022219)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 765686707470549000) (lf 15638241445) (lf 15638241445))) (node (node (lf 1745045) (lf 3539279) (lf 801737494722134064) (lf 1745045)) (node (lf 35737416622121) (lf 1135017066924834888) (lf 35737416622121) (lf 35737416622121)) (node (lf 990906280989769924) (lf 9298167921729048674362) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 855774093314916364) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 3342721) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 6346436652957855711262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 1062965519663857672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 792721504877281294) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617319431) (lf 137455464202430) (lf 855781796473192498) (lf 2617319431)) (node (lf 57728185999399) (lf 954870336271843392) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 9150593959243499175976) (lf 106115691405495) (lf 106115691405495)) (node (lf 2072797) (lf 1099008065611399276) (lf 2072797) (lf 2072797))) (node (node (lf 113810124972175) (lf 3326251) (lf 6494019617145101828134) (lf 113810124972175)) (node (lf 59926403964941) (lf 819749699845537836) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 1116998268757737518) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 8707691939896383438856) (lf 15638257863) (lf 15638257863))) (node (node (lf 1253401) (lf 3375457) (lf 7674728336952530599984) (lf 1253401)) (node (lf 11879653521) (lf 6198817661073102192664) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967695) (lf 8265096213702441074752) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 855777391849848844) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805829785) (lf 878288798956634136) (lf 10805829785) (lf 10805829785)) (node (lf 11511056563710617518104) (lf 1008893184392413214) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728711) (lf 950357387439915022) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 6789167509130851991566) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 1044939577892864062) (lf 40134926082057)) (node (lf 128104447402149) (lf 1135019269370642508) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 7600878308063751618604) (lf 4362592305) (lf 4362592305)) (node (lf 942181) (lf 7231763262812585050120) (lf 942181) (lf 942181))) (node (node (lf 114909770817673) (lf 3178809) (lf 1044926379994873894) (lf 114909770817673)) (node (lf 1062946280693907620) (lf 123154966773806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 8781587002582412951560) (lf 16712016103) (lf 16712016103))) (node (node (lf 101715094446217) (lf 3309929) (lf 882809985133166652) (lf 101715094446217)) (node (lf 12416606357) (lf 7822194189957278826520) (lf 12416606357) (lf 12416606357)) (node (lf 14027448525) (lf 9298167929425630068808) (lf 14027448525) (lf 14027448525)) (node (lf 16040911055) (lf 1098975073886666764) (lf 16040911055) (lf 16040911055))) (node (node (lf 106113677861009) (lf 878307491057238046) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711622825) (lf 9298113863140357341214) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 116009617293350) (lf 5973286937) (lf 5973286937)) (node (lf 8121131065) (lf 936826793187835918) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1204357) (lf 2056435) (lf 855765297222090772) (lf 1204357)) (node (lf 11611185285) (lf 954870334929666092) (lf 11611185285) (lf 11611185285)) (node (lf 102816351084699) (lf 6863008542915004121128) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 1062965522348212272) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3408153) (lf 8781415881189735350308) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 927825095786348568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 1243039678052057092) (lf 3342661) (lf 8707691958588081111082) (lf 1243039678052057092)) (node (lf 61026049810447) (lf 900825488254632000) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 9298167919530025418806) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255266859) (lf 101165807632396) (lf 8255266859) (lf 8255266859))) (node (node (lf 10671579275) (lf 3375481) (lf 9003074085033454960744) (lf 10671579275)) (node (lf 93696104730989123407855654) (lf 8265042148516679974936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 116010825539640) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 936856480001851404) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 139105000128748) (lf 1044926383753330726) (lf 4630618117)) (node (lf 126455112851590) (lf 1116999922186387510) (lf 126455112851590) (lf 126455112851590)) (node (lf 1564735) (lf 9150449844055423057960) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 127557509644348) (lf 6241820749) (lf 6241820749))) (node (node (lf 1207006484530044938) (lf 3326245) (lf 855774093315112996) (lf 1207006484530044938)) (node (lf 1053944578930204810) (lf 774711504548495400) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 6789194527430081380360) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677910023) (lf 3391829) (lf 7674674293757002055728) (lf 1677910023)) (node (lf 1369121227842879528) (lf 1117004867438575692) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1062970472298815684) (lf 7822320312737077985344) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110016824868412175078228012) (lf 1071946878649925644) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10551960982613777367054) (lf 107213659177000) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076653868811560468630) (lf 6715389548831227346974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 116009617113100) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 936836692953399310) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 8120967233) (lf 882806692772347960) (lf 10134560903)) (node (lf 57727649128485) (lf 1135012667535679552) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575607) (lf 837764092583591980) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 792708304429219848) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 3178801) (lf 7010555472807673069606) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 918828891647868972) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 954875276826345518) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 882780298319200264) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573011789929414664) (lf 3490145) (lf 936846584397135922) (lf 10330573011789929414664)) (node (lf 32439284424723) (lf 9297870665461944008728) (lf 32439284424723) (lf 32439284424723)) (node (lf 936862535504150670) (lf 9298167925027583557696) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 1062942977795899404) (lf 1957999) (lf 1957999))) (node (node (lf 88521357598865) (lf 900827138058944536) (lf 88521357598865) (lf 88521357598865)) (node (lf 12416639145) (lf 9297978755151535980574) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 116009886548010) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 792711603769704462) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9740205152083657170950) (lf 3227913) (lf 1098992669026058320) (lf 9740205152083657170950)) (node (lf 101716168335497) (lf 1135020368882270286) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362543153) (lf 9297978762848117375020) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 7674512142180183867400) (lf 942187) (lf 942187))) (node (node (lf 936836693155233928) (lf 3326265) (lf 9002866883166711824422) (lf 936836693155233928)) (node (lf 129754184655012) (lf 864791193677463606) (lf 129754184655012) (lf 129754184655012)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 738668406630367244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 119309428072601) (lf 3244397) (lf 1098982770468175932) (lf 119309428072601)) (node (lf 16443138197) (lf 864774695634190360) (lf 16443138197) (lf 16443138197)) (node (lf 15101206735) (lf 8265096220299510841420) (lf 15101206735) (lf 15101206735)) (node (lf 16040927441) (lf 101159096745996) (lf 16040927441) (lf 16040927441))) (node (node (lf 8265006124671624741008) (lf 1008913529518686238) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614182553) (lf 774711497971826728) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711885013) (lf 1098994318696153126) (lf 16711885013) (lf 16711885013)) (node (lf 113643491687329514818043960) (lf 1098956382189092878) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1597575) (lf 16846250171) (lf 765702107344224292) (lf 1597575)) (node (lf 30239724216359) (lf 107214866432046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126004372998078618) (lf 9150404808059149271080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810587) (lf 1044951123972915250) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3522841) (lf 7674638258362913259556) (lf 1006739467)) (node (lf 58827831894059) (lf 1134990678645768216) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220755) (lf 3375437) (lf 1044928579018129450) (lf 1220755)) (node (lf 61027123585039) (lf 1008911879311720512) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724082885) (lf 8265006138411358617658) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 127554087092236) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805797013) (lf 3539321) (lf 10805797013) (lf 10805797013)) (node (lf 101717107957927) (lf 9298077831044803428376) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045589) (lf 950352988990685192) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1062963868517138444) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 139104597410012) (lf 882798996190953514) (lf 10000343173)) (node (lf 26940786663461) (lf 918841538850160698) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211759) (lf 8265042157312772997160) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 134154579509308) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789794827) (lf 3260711) (lf 1062939679261163556) (lf 43432789794827)) (node (lf 33538393350187) (lf 900812294115098664) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 1116992771199516718) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8560081958509419560968) (lf 1892455) (lf 1892455))) (node (node (lf 10268893319) (lf 3424599) (lf 855780690384879664) (lf 10268893319)) (node (lf 106114751766697) (lf 1117005966950203470) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028197556239) (lf 7822338327135587500096) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726061) (lf 828753594659684364) (lf 15906726061) (lf 15906726061))) (node (node (lf 105014166282383) (lf 107215269789760) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524816023607) (lf 7600833264370896437278) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 116010825220108) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 738668408241160206) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 1098979474886524984) (lf 11208351879)) (node (lf 31339370061833) (lf 954873085252239432) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819325087) (lf 927836086473179180) (lf 12819325087) (lf 12819325087)) (node (lf 123709622460577) (lf 936823494652559368) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 927828394254614662) (lf 3195187) (lf 828753594928267302) (lf 927828394254614662)) (node (lf 59927477723173) (lf 1116987275252531244) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527523827993837576) (lf 1008919572671741998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500738633) (lf 1071931485487333384) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84122774184073) (lf 3228003) (lf 936849882932019256) (lf 84122774184073)) (node (lf 11289920815357025861650) (lf 7822176175558769311768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1712209) (lf 9150503904843137646664) (lf 1712209) (lf 1712209)) (node (lf 1648378493627121710) (lf 828759092217905164) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 123705863954577) (lf 1008913529116033048) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115288719513) (lf 7379562407478526738462) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 950356289404665892) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 7010564466812788293646) (lf 2023655) (lf 2023655)))) (node (node (node (lf 110510650499207) (lf 3195149) (lf 7674593222366639472676) (lf 110510650499207)) (node (lf 97318121808009) (lf 1117015865977405536) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691323553) (lf 9297996777246626889772) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 87970057519112) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3244349) (lf 8707800042780114944038) (lf 1204243)) (node (lf 61026184060971) (lf 954863186225037366) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 78069352218636) (lf 15638241449) (lf 15638241449))) (node (node (lf 7969822190145161576596) (lf 3162479) (lf 1071964470836232252) (lf 7969822190145161576596)) (node (lf 16443023509) (lf 8264961083723387158552) (lf 16443023509) (lf 16443023509)) (node (lf 15101206733) (lf 9298167931624653324364) (lf 15101206733) (lf 15101206733)) (node (lf 15906709681) (lf 1062950674377408524) (lf 15906709681) (lf 15906709681))) (node (node (lf 417827) (lf 878304193193394216) (lf 417827) (lf 417827)) (node (lf 34638710399019) (lf 7379472340983537303592) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 116009885728810) (lf 15101272217) (lf 15101272217)) (node (lf 1121531563521933528) (lf 7674728318260832927758) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 155655) (lf 1121530463204868280) (lf 738671706776043540) (lf 155655)) (node (lf 10773348921001831055364) (lf 107213926809644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638576115755) (lf 9150359772062875484200) (lf 34638576115755) (lf 34638576115755)) (node (lf 778333) (lf 1062965521945559082) (lf 778333) (lf 778333))) (node (node (lf 92919001391241) (lf 3293455) (lf 6789167521225479897124) (lf 92919001391241)) (node (lf 101716705222793) (lf 774702708455473176) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194036617376) (lf 8265006130714777223212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 1098966279136378888) (lf 1892547) (lf 1892547))) (node (node (lf 10403094675) (lf 3375425) (lf 7231916403891613597738) (lf 10403094675)) (node (lf 61027123601455) (lf 900822189719748666) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980235) (lf 8265060179407863906358) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 828743699054886924) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080595979) (lf 3482023) (lf 1071984262045827132) (lf 2080595979)) (node (lf 134152767963284) (lf 7379562404179991855128) (lf 134152767963284) (lf 134152767963284)) (node (lf 14027399313) (lf 9298167932724164952142) (lf 14027399313) (lf 14027399313)) (node (lf 1071986469257216176) (lf 114354578489356) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1089541) (lf 8389500989) (lf 1044925284241702948) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 123158389325870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860077) (lf 9150422822457658785832) (lf 68723570860077) (lf 68723570860077)) (node (lf 1663131) (lf 950367285863284792) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3490079) (lf 828752495416639524) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 900806796556959774) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377247941) (lf 9150512896649229615148) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295441557) (lf 3440975) (lf 8707800044979138199594) (lf 14295441557)) (node (lf 1450033) (lf 954873081829687368) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 9298059835337991585850) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 801730896981164044) (lf 16846250155) (lf 16846250155))) (node (node (lf 14765260954) (lf 3506557) (lf 14765260954) (lf 14765260954)) (node (lf 105015642742935) (lf 9150593950447406153752) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974708232082422267924) (lf 936823494854443016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724936101522781798484) (lf 666610814203101198) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 13221798021) (lf 16779231422) (lf 936845490254381104) (lf 13221798021)) (node (lf 26940786663433) (lf 900827140743299136) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 7822347321140702724136) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810645) (lf 1062965524495695952) (lf 1810645) (lf 1810645))) (node (node (lf 113809185431691) (lf 3195179) (lf 8707800041680603316260) (lf 113809185431691)) (node (lf 59926403964965) (lf 1116985076229275688) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 918839882200645678) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 828737102253850632) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282224791) (lf 3440987) (lf 1071953475719888944) (lf 12282224791)) (node (lf 11879686289) (lf 1117015862554853472) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 8265069192104676802624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 801734195516096524) (lf 15906676909) (lf 15906676909))) (node (node (lf 855771900802187406) (lf 123158389719136) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 66524816023593) (lf 819741997224280094) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 129756532932620) (lf 1777863) (lf 1777863)) (node (lf 16980549845) (lf 7010510423617259749390) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1122313) (lf 3293443) (lf 129753110380604) (lf 1122313)) (node (lf 97318121824421) (lf 954875284275494988) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260913) (lf 7084369473998944649260) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709555343520) (lf 6493893499862860808200) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 114909770817679) (lf 3424567) (lf 855775192826740774) (lf 114909770817679)) (node (lf 130303739125925) (lf 109960827043886) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1135043453861691438) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 8707745983091911983112) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 88520954912905) (lf 3211625) (lf 7674728341350577111096) (lf 88520954912905)) (node (lf 16308986035) (lf 7084324427007554584600) (lf 16308986035) (lf 16308986035)) (node (lf 1513262256791076936) (lf 8265096218100487585864) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040911055) (lf 1044931877552914444) (lf 16040911055) (lf 16040911055))) (node (node (lf 12953329809) (lf 107212987285534) (lf 12953329809) (lf 12953329809)) (node (lf 12953526425) (lf 9298059819944828796958) (lf 12953526425) (lf 12953526425)) (node (lf 8120967257) (lf 950356289538883622) (lf 8120967257) (lf 8120967257)) (node (lf 8121147497) (lf 8781478919489890746382) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599027) (lf 792714902304587796) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 864785690951942188) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610995) (lf 1008898681950552104) (lf 138001528610995) (lf 138001528610995)) (node (lf 680011) (lf 950360688256548912) (lf 680011) (lf 680011))) (node (node (lf 6198790635083801870468) (lf 3277077) (lf 7674611236765148987428) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 864774701003046936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 7600959372857044434988) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 738665109706276872) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 46730922074131) (lf 3227973) (lf 801734196187250730) (lf 46730922074131)) (node (lf 61026049810471) (lf 1008908580776837178) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 90170691190796) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269899) (lf 3277173) (lf 1099009158747635772) (lf 1269899)) (node (lf 34638441930791) (lf 9298023787849274884120) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 9298276022413756923988) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 134148203708428) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 139105067245805) (lf 91270203015206) (lf 4630585349)) (node (lf 127005875298439) (lf 878307492667850806) (lf 127005875298439) (lf 127005875298439)) (node (lf 1423205656265465914) (lf 7600923341861002149928) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 1098994319904112696) (lf 6510321749) (lf 6510321749))) (node (node (lf 1206988890263601156) (lf 3227941) (lf 8707691955289546227748) (lf 1206988890263601156)) (node (lf 102266125508746) (lf 1008893187614048286) (lf 102266125508746) (lf 102266125508746)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 7010528434717234380808) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295408773) (lf 3211601) (lf 828759092486406192) (lf 14295408773)) (node (lf 35737416605737) (lf 927853683088670796) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062963875027697860) (lf 9298276008120105762874) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792233005) (lf 936838887815544844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960965571011592206) (lf 136352529055779) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651925142) (lf 7084306415907579953182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 1098994316682887176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 87970460172302) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2617368583) (lf 8389599329) (lf 936846589766008882) (lf 2617368583)) (node (lf 57727112241161) (lf 1008913531800387648) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405471) (lf 9298167911833444024360) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 87970057125896) (lf 794719) (lf 794719))) (node (node (lf 113810124955787) (lf 3440943) (lf 765703200144965670) (lf 113810124955787)) (node (lf 33538393350181) (lf 837764098355052588) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 1135012667535654958) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 8781478916191355863048) (lf 15638257831) (lf 15638257831))) (node (node (lf 13745439023113) (lf 3408225) (lf 8707746005082144538672) (lf 13745439023113)) (node (lf 12953460881) (lf 6346391613663047041048) (lf 12953460881) (lf 12953460881)) (node (lf 131405532717199) (lf 9150539929242110165056) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 882798990016725004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805829777) (lf 107212584632344) (lf 10805829777) (lf 10805829777)) (node (lf 11511308769138242404392) (lf 6863008537417445982238) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023635) (lf 116008006680590) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 765690006005432334) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 1062953976402378814) (lf 9740061028098481635332)) (node (lf 101716705222823) (lf 954876383787122766) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738222010417) (lf 7822239236948668891180) (lf 35738222010417) (lf 35738222010417)) (node (lf 827427) (lf 7674485120582419595272) (lf 827427) (lf 827427))) (node (node (lf 114910844559497) (lf 3211577) (lf 1062940778772791334) (lf 114910844559497)) (node (lf 1062946280693907620) (lf 136349106503726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906121) (lf 9150422830154240180278) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 9002947931467330224136) (lf 15638257865) (lf 15638257865))) (node (node (lf 119309428007061) (lf 3342697) (lf 1044939574134423612) (lf 119309428007061)) (node (lf 16443187379) (lf 8264916047727113371672) (lf 16443187379) (lf 16443187379)) (node (lf 114912858316945) (lf 9298276015816687157320) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040960233) (lf 97860561813516) (lf 16040960233) (lf 16040960233))) (node (node (lf 123705863905425) (lf 900827138461597726) (lf 123705863905425) (lf 123705863905425)) (node (lf 16711622809) (lf 9150593953745941037086) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 950367284655325222) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 1044913185855340558) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1597573) (lf 2056427) (lf 882786895388966932) (lf 1597573)) (node (lf 15369347237) (lf 1008913530458210348) (lf 15369347237) (lf 15369347237)) (node (lf 138001260109995) (lf 7084369471799921393704) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 1098994319367241776) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399558) (lf 3424537) (lf 6789194542823244169252) (lf 7379454317793767399558)) (node (lf 8560118009301034107016) (lf 954846693550620696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 9298059827641410191404) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181))) (node (node (lf 1243039678253408260) (lf 3408201) (lf 855777391849996330) (lf 1243039678253408260)) (node (lf 34637770711055) (lf 918839886764146752) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 9298276005921082507318) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 10737909772) (lf 7181262891) (lf 7181262891))) (node (node (lf 12550660251) (lf 3408249) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 116007603634184) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1044942872669356044) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 139105000128732) (lf 1071947981517602854) (lf 2483200005)) (node (lf 1035927981128999046) (lf 1135014320695902262) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356244535) (lf 9298023796645367906344) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 129749620514876) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121270128132100) (lf 3162407) (lf 882795691481989156) (lf 9887797121270128132100)) (node (lf 128655344099466) (lf 92368640786472) (lf 128655344099466) (lf 128655344099466)) (node (lf 5302198343) (lf 837769590141796398) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 792708305234821128) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691192343) (lf 3473749) (lf 8560118009296671146032) (lf 3691192343)) (node (lf 1369129474381430828) (lf 1135019265948090444) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 1098968476816801804) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 86441664369572064459407374) (lf 107213927612460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 7084324430306089467934) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 116009885581324) (lf 729111) (lf 729111)) (node (lf 139104933028069) (lf 1071944681774759950) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11208302727) (lf 211114555015232) (lf 936849888300892216) (lf 11208302727)) (node (lf 31338833158153) (lf 1135014321366990912) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 864785690750468140) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 828737101985054728) (lf 6510321745) (lf 6510321745))) (node (node (lf 927820697673220230) (lf 3211569) (lf 7674638259462424887334) (lf 927820697673220230)) (node (lf 59927477755949) (lf 927836090902626348) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874249) (lf 1008918473160097838) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 936823494652952584) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988180) (lf 3514795) (lf 1044932977064640562) (lf 10330573028832560988180)) (node (lf 11289668611578869858322) (lf 6346436649659320827928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1071971074416656526) (lf 9298276011418640646208) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1648378493627318350) (lf 1071950177184858124) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 106113677910169) (lf 918841536568459288) (lf 106113677910169) (lf 106113677910169)) (node (lf 12416639129) (lf 7084387480700872769566) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 116010826072120) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 7010555459613533536270) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9740205152083657170948) (lf 3293449) (lf 6494001601647080685604) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 1008922877850550356) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208975238779568176) (lf 7084387488397454164012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 738678308946083848) (lf 942147) (lf 942147))) (node (node (lf 936845489248256136) (lf 3391803) (lf 7674728331454972461094) (lf 936845489248256136)) (node (lf 26941189349415) (lf 900819990696493110) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262138234951729288) (lf 7600923349557583544374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 765690004797243404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 119309428007049) (lf 3260781) (lf 936856480001851452) (lf 119309428007049)) (node (lf 12416491669) (lf 6863008534118911098904) (lf 12416491669) (lf 12416491669)) (node (lf 14027448465) (lf 9150539935839179931724) (lf 14027448465) (lf 14027448465)) (node (lf 16040927409) (lf 882806686598234124) (lf 16040927409) (lf 16040927409))) (node (node (lf 303139) (lf 1116999920575774750) (lf 303139) (lf 303139)) (node (lf 9150449853405433495704) (lf 6715389554328785485864) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564368537) (lf 950356289807319082) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238745) (lf 8560145012202737745934) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204363) (lf 2072701) (lf 792723705108496420) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 107215269134382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998013082) (lf 9297978760649094119464) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 1062965522482430002) (lf 1728715) (lf 1728715))) (node (node (lf 2885787659) (lf 3359007) (lf 8560081973902582349860) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 756691608480841758) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 9150503889449974857772) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 747672308961034248) (lf 7315693605) (lf 7315693605))) (node (node (lf 14295408787) (lf 3391821) (lf 1062942977796046890) (lf 14295408787)) (node (lf 91277957943850287122169894) (lf 1116998270368809024) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323595) (lf 9150449853951027707962) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 129753110380556) (lf 15906726059) (lf 15906726059))) (node (node (lf 14832378005) (lf 3187075) (lf 14832378005) (lf 14832378005)) (node (lf 105015777091751) (lf 7822347312344609701912) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 950357387037261832) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 1062977062656868364) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 16846348479) (lf 1062942981286101034) (lf 11074084997)) (node (lf 31338833174565) (lf 927848738104918074) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211743) (lf 9150485872852442087464) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980386013) (lf 950373883738456132) (lf 16980386013) (lf 16980386013))) (node (node (lf 43432789794823) (lf 3309863) (lf 1071946878650122276) (lf 43432789794823)) (node (lf 26941055131661) (lf 918826692624613416) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 1135007169977434158) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 8707655911099364409352) (lf 7449944167) (lf 7449944167))) (node (node (lf 12282175639) (lf 3473751) (lf 882802288551755824) (lf 12282175639)) (node (lf 97318390276241) (lf 1135020365459718222) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465414) (lf 8265060184905422045248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 91263491948556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 105014032031887) (lf 109964250185800) (lf 105014032031887) (lf 105014032031887)) (node (lf 31339772715033) (lf 7822194193255813709854) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 14160461836) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 8707601871202370748430) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 104464342564924) (lf 13355835527)) (node (lf 57728186064937) (lf 1008916280780783688) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292319) (lf 954857684640055340) (lf 12819292319) (lf 12819292319)) (node (lf 123709823844560) (lf 1044909887320064008) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 88520417992841) (lf 3227955) (lf 7674674288259443916838) (lf 88520417992841)) (node (lf 59926403915789) (lf 1135001673762045996) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 1135020364117164078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1098953083654209544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 101715094462613) (lf 3260771) (lf 1044936275599523896) (lf 101715094462613)) (node (lf 12550856883) (lf 8264898033328603856920) (lf 12550856883) (lf 12550856883)) (node (lf 44535523156041) (lf 9298077857433082495048) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493358686254) (lf 96761050169356) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 123708011454623) (lf 1116999920173121560) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184567) (lf 8265006123018195828766) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 950360687451242532) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 8781451897892126474254) (lf 2023607) (lf 2023607)))) (node (node (node (lf 110511187370119) (lf 3244301) (lf 8560036937906308562980) (lf 110511187370119)) (node (lf 128104984289445) (lf 1135030264486920288) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115288670369) (lf 7379562415175108132908) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990885) (lf 882793497022201864) (lf 1990885) (lf 1990885))) (node (node (lf 3422724115) (lf 3277117) (lf 6567833617236861780010) (lf 3422724115)) (node (lf 34637904994343) (lf 1008906381753581622) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 9298023804341949300790) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1044913185854963724) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7969822186296669536392) (lf 3244399) (lf 1098986069003108412) (lf 7969822186296669536392)) (node (lf 101167016476820) (lf 9150404799263056248856) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556881) (lf 9298276018015710412876) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906513073) (lf 1071957873766367244) (lf 15906513073) (lf 15906513073))) (node (node (lf 1351717) (lf 878307491728326696) (lf 1351717) (lf 1351717)) (node (lf 33539064487979) (lf 7527046293573482151976) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 950363986388828202) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933496) (lf 9003074035555431710734) (lf 1121531563521933496) (lf 1121531563521933496)))))))
set_option maxRecDepth 524288 in
private def p38498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c06e44599dd6004c02382b31cba3b9429787250a320b8422c8eec92e73b5c4488eef0d6e3a8c4bc91fd1d9236a43be8ee91d4209343f889731d661c7c15882b30822104c055862b1062487e325875292e722447778ea303f214d473a897923fa3b241b98ec501fe0e341ff8357079e236c4cf88ec91233a8c29a8e7512f21e744488ed712e63ba413f91fb1dca167c3be921492e73b5c412897923fa3b243f78695049a1b144b986e2a43b123c02386b9095d48662cc859f1dca483624780470d7212c24b9c97923fa3b243f78695241a3b1429a8e7512ce217c47d897313161ea43d185990b3e19d43c78ee5091e011c35c84b30a1e3b5c90c8eeb0e6a0b8472e521b8816469290cced707123974750842f08660fe416483691d66007c908c71f0569224675185351cea25e48fe8ec9112208ec13f8ee90d2a1fbc36292110b32167c772848f008e1ae425884c70dce25ac43288f11d420f3a908cea3112209fc774897923fa3b243f7869504763b5c75083cf11de217c4c588250f5122464bc91fd1d9247ec77286a124223ba43f786c5049a224490bc8b710b6259437148919d92093436281f909f6013c73786e312d6219447883cf1d02118c072835090d321a444852118a6a39d44bc91fb1dca167c90852159cba3b946d48eeb0a5e14641708c9b0c8e16c2909c99f1189484676b8e5d1dca1e743be8eeb0a5e20ac28c82e11942326c323883ca41b07e429a8e7512f247f476480ff0f260e341ad88db10b6262490691fb1dca1a842cf87ed0f4948364bc91fd1d920e340fc87930a6a39d407f835b11b6216c4b2823b04fe3ba434a87ef0d8a1b8a29ac979008614d477586b3043209fc1b8837d1dd23b5c7628eef0d2a2094906520f9172268446e520d8f2607f44bc91fd241e3b2229ace5d0a6a3acc021897923fa3b241b8837d1dae3b1477782e1105607f43c9869b241a47ec907c23b04ce09fc7518ee9071a1fbc3d1898910b622dc46d84fb000f001c1ad520d9dde3b14396897923fa3b24772852f0a32483410c826704fe3a8c774838d0fde31ac64f87d70762172c401520d92f247f4764867b0cfa1ab41098ee917fe0934751920b846a480e00c82b28a6b027c16692031dad14be29a86190a5d481627c84bf23e346cc0d44979a3e23b9435c82e91dd63b5c72e82e31d66085404f87110572480c73a92051d8a0dcc777869b1dde20ac73a8031013e1c4415c8da924161cd405b89791107252c441520b891e143c25784b3241317cc903c6470b5d4816018848f013e07ec1ff80ff054a231442d887b111602dc08a850f0b3212ca901c71103f60ddc1b8837d1d923b1477783ff0d3620ac3c982a5118a232442d886311f2262446f842d0f460ef41ac51f19cba0b8c759809f05d23bac38881fb1dae0ae434e8519006a480c76283ff054a47c44625203806a12341b883731cea3bbc2cf80b7093a480643f91ff9326243a8f8c85b23e147f613d91fb1dca47f40098027008639d41b583791d8a3bbc76b81fd01fe1e4c2cf81151116216c46d835d07f20ffc1578eb2a3fb09ec8fd8ee504320ddc1b583790cfa1a443598e751d8a3bbc76b8eeb01fe167c0fe879310561e9c4c4885b11b60d741fc83ff05623aca8fdc0470d7208628fcc09f1cb947de1bc8eeea3df11f4740445998b60c3c18d8eb31cde1164509c0a5055d11663928eed0e3e3bac3868c5b08b23a8c8f783191d763b842058ec51426116c6354a1394260e3410e8ec917fe09ec749869f0e66080c4ba91f5932622ba22cc7250e52316c8fa82ad1dda1c7c775870d0d06017411c823508b23b841838ebb04ce09cc7498ee90d3e1afc3998971069a216c06b897d0a6e1d5a22cc05d073e113422c8ed71d923204069846f1d76039474051f59dda39bc2ab831d19323b84060845d177547ce39480ab056947c643d80b692bb218c4ae8678a3df3a8c1938c5b239a0c0418191ed9cde3bb48f5c0a523d31c9415951e78e6623144cf8970a3cb18ec2f88660a3c707ec027830d0445475e2e485c723ad036e4d4889e81b3036400c80da96b30f1c1de83c916b13abe1e083cb16f13a8676b84711d913a667508e991d520bfc7574ea1a3c63a8417c8e9aa3c70c2c17b8eb8a3c317140c791df815618aa8eec7970d521f2a768c7f10fd63b428edc0a523b31c7c15b51d78cba475642286250aa5474e2e2862a98ab0af41ff8c54a3a30d1c07c51cf930e246a8e6cea31d760bdc75945858bf2161433051cb8192470a8e4c249047a3a528e3c5fb0cc547162818554a387062c0e151c188160da434482b6a37f1c9c15951bd884246ee40e881b0d1d1d3e3a781cb2373065401244fb8d8a089227ac4fb0b8e13d28dbc48f0b521ad425951b58d2a1fac37347238e461c8431551b3831a063c01251b1929e1bae4d289348dd31bac33486e8a35f142c2ad492b8bb220fc315486d90da24aa8d6c4bb0ab146ae40c8848a353140c29551a79d363ad41268ebca34b1c9415b51a38c9a06aa497c89f1352224a0c1c2af0566064439387290c5505e60c185cb02f1106e26984990ad224344d0892e8833106c3148418a3431c44398519f8d7e1c4c3ad474f8282064c0e5473f8e7e1d3c3474607832e07122d9c58f0b66181c2d2519d831607128cdc139036146660fd831307fa0a828cbc1f70409) (ReplayFast.packedGroup 6 0x10b47648ed7066e3bbc1c58ebb106a39d43d28eeb0d3620ac239836b1d8a1e4c07f89911cba00c42198977120221ac39b49918d5a1e324bdc6250a6125de3d3811510d2264239bc7a5106a39d419b8eef0b32167c772848f0966143c39b47a5906a39d42168ec91dae0cdc77786b304320b9c1b58eb312f63b140fd83ff0f2603fc1ae87a511be264c4644835885a0ddc764466f906a186c41e442d9dae0cdc777838b1d7611bc72e8977085a19ac33786a11dca47ec1738eb312f6027c15188c510b623e476b8eef11032094219442d9dae0cdc777882512ee1acc72e838b1d763b5c23783371dde10b490a922105ce0dc4759897b1cea07ec04f8031086623e447e88ff10b6218c43288c5131a220415180b70cea143c3d385990b3e3b9491bc48f096548561c58ebb1dae11bc19b8eef008e010c7728e750b3e10cc47e8863131a1fb43d4442d876e0cdc762842d2442010c1c1442d83fa25dc1c58ebb1dae11bc1738eb312f610b26d4c0630bb125de91f8047091e0e2c75d8ed708de0cdc7778eeb1056485410b869b12ee143c259921d0b3217cc6d483711d8a1e4c91b87a69b5336a4903497787163aec76b846f066e3bbc775882b0d3610cc4bb88fe8e6f0cdc7778ed71dd620ac34d8736a49f20543cd523f9dae0cdc7778eeb10561a6c72e8ee50a3248fc4bbc86512ee1cda91fcee51cba3bac19b8eef0d360e2c75d8ed708de20ac91f8e7506e23b143c9898f249b1fb43d14911891a12743d38911248726044c7523f8a3200d4246882b0d36167c219849d23fe23f290aced7066e3bbc8fd92211dca010c73a859f242910b61ff87a512e610b291bc98d10c623f42195221871608648f3c6ad0d661e3247dc6d30469223638881fb013e14648f343379dae397491f833707163aec1be837906e639d47648ec5006211bc0fe80ff085623e447d88fd10b6217c43188db11ae22344488333077e044a19bc3f9247e0e2c9108ebb066e02948d282b71dda1a0c9258ea303f21b1c1bc83731d923b142378245248648da925c05d04690cde72e838b1d7639bc04e837d06f239d4764803108de02bc19b887d248b268446b523fa4420e2c75d923f07f2492c7519245046a006402e91a51cde0c24776524b87163aec181830124933bb47379247814a4692922c38b1d761a0c36982b71dda02941848e6ea4870e241c68ea3248308c411980190d060ada91fce5d07163aec1be837906e639d47648ec5006211bc0fe80ff085623e447d88fd10b6217c43188db12ce2234448835d02260e241c6866d0ce60efc1e18ea30dc648f6119923b8d9e3ba2910c38b1d763acc0fd897b06f20dcc7648ec51dae397423783ff2441479e8f382a292f73acc1c58ebb239a0bec4bd805d1cdd25ee759838b1d76473417e82350da63bb2435c86b12f548de91b8332a473267c45b523791b2088445dc8631175258e33c886b12c51546248805f0aa21b4426252358e220a82917c71b0e3a18aa3d2c38b0f4a3aea90cceb31d76473417c83a31dc147f645b899f11a947b623983328f4b1e9472e4979898e1ba23d2c09f057e0a7a29ac8b908b32684463438b92f2116413392331d660e2c77087a50432004411883a31d8a14d44c4c3ff1dad14d64bc845924663acc133838b1dc21e9410c8011046a1b4c776871304620e8c7628e5d013e0e2491a85351cea224446f8ed710c60b2446482a48717116491a922f07151e9629a8e750d6e3bbc4bc845904ce47ec35684f5243247f47648ee90fde1a4433d92331d6648d47728039091a08cc11a804900ba39bc05091ed24463b841d18ec501fe1e4c00787a5131221628f6c3890a6a39d435b8eef12f2116413391fb0d5a13d490c91fd1d923ba43f78691246a0e2c77083a323d948ce13392330432482e33d867d241548d6133897903f607f47598ec52466086433d867d04660d7c15852338022004c11a92318d060aca917c26712f20fe49118eb3245b0ac4157867d244b004c10c522387fa3b5a8f6cec50f2622443d288db1313267c4c4438b8a6a39d44bc845904ce47ec772838b1dde167c35091fd1d923b5c2329215104a10bc47e8863131a1ea43f783fb8efa3ba21c5c45904ce14d473a897923fa3b2435b821900260dcc72e8ec51dae03fc1fd838b08ca0d5c46d885b11f210ac17082c91dd63acc8dfc71f0565116622c8ed6912303fc1ab44fb861647b4759445988b23b844488eef09f60fec1b98ec489f725e422c92251d66224477791bf1d4625e48fe8ec908b23b841c788911dde1adc0fc85351cea004c05282191cde08ec13f8373009e3ba476284fb01fe488a915c86511c146fe15791bf06e648a60c8841ca3db0c6418b91eca44f0acc3928eeca44b25e48fe8ec908b23b842328ea303f20c2c1fe92211cb9488e9078356a443027c164842b053e25ce90988f888b3224477789731dae3bac22c8eb305961c4475181f90a6a39d44bc91fd1d920dcc76280ff071a0ffc1ab88df10c623248fc82a488b3224477789731dae1adc75181f90a6a39d44bc91fd1d92116410c823b04fe0dcc7748ec501fe0e34910809b014a39bc72e804f006213ec45c885f10ba2374007867706b5488673a8ec501fe1b140fc8da905660abc34587290e4a0fe42088eed06ae237442f88b9044213ec18d80491cde009408585d50382)) (q (ReplayFast.packedGroup 6 0xff42018825000e3a4c0fb8037040222c44c0898f0d4636ac6d391f9054619c433a87170442088c3d187a700a21f3c2ce83970c2a23944d289449323001c74981f71d763b5c1678037040222bc4c989750d462644392871f12d331544b44991800e3a4c0fb8ebb1dae0b3c01b8201115e264c43f8e5d11c239bc4c4c0a5056d25a67758eed0e1e1cc2470c09d015d23760038e9303ee3aec1678e75006e0804457899311fa3a8c1fc888110c63aca440c8c5116e0a8414f8671000a088a431c3f908163b84233842a90bb001c74982b905760ad47594807915e264c47e842a8f3307dc15d829e8cdb0adc7594337813e001c749803303ee22ac19b82a30cd6082219bc8ab000e3a4c0198ee103ee232443188df066e3a8c10482010cda1a8c11f8eef1d923b5c1fe836f1d8a0e441ac438b8be6176219bc8ab000e3a4c0198ee1066e3ba41c58ec50d9e001c74981f704121a4434f86a30d4a3bac7778ee50f2e123c203c73d0d1d0e2e19b8ee90d9e22ac0038e93006607dc2038209040219b434f86a30d4a08ec1ac835d1dd63bbc772838901fe08dc73a80110e9a46da19bc8ab000e3a4c01981f70d32082214ec063046d002602291b6800f0cdc1058799066e001c1348ec900123acc1c58ebb100e0a7417c88811dc2486476b846f11b9201e76b838b1d760cdc00382691d9211bc00387990ce219ac19b826d1dd209a4764899104760e2c75d833311b2218c3f889690dc51e6619b800704da3ba490786bf1dda3b5c470898906e63b843cc83a307f2220442e47ff8ffe1724403520f9dae0cdc003826d1dd209a4764899104760e2c75d846f11c20dcc77786950fde262477083a311020ccc37191bd91b2314e4c989688f33001c1d18881066e09a4764826d1dd23bbc3f789910da6318c11c801b06d21e643ff4881800e0024759838b11023aea4c4c0091d660e2c75d82f924462172470c38b1d760cdc00382691d9211bc0048eb31d8a0ffc42e82f911ba3b8242ec33707163aec00382691d9211bc0048eb303f6264411d82a110ba231246ec33704260844003826d00123acc4c8838b1d760bf417d8eed1cde1b4c02e8239075223743c689911416001c3698337042609b477482691d921c6434787f118f61ebc3ff48dd889a28448de819983360664012488185fa0bec776885f9cde216e369878780ba08e2003c00706d63b14910885b1192218c46f800700120e2c8e688e10f0d216e7518337000e0a0c77486c500120e2c8e68eb3132208ec4c481fb05420a7c33a80050016088c907835c800f00241c591cd1d463acc0fd8991066e08ec764800710b63b141c682211172217c46388dd1dae0ffc90a86750541216e1c58ec91d76489c0038009071647347518eb313220cdc11d8ed706e63bbc4408eeb0e2220ac476885b11f210ca440c33707160a543b78eed07163aec00491cd1d920cdc440899104763acc75180070e262174476c1fb116e23141118005054522061c584751d7521f64d0887c800f0cdc1058ed711020e2c3388ec90012473475981fb13223aec23780070542488c7708c5708aa314a003c38b1d763b242378881066e3a8c00491cd1d6607ec11d88c5118e216c42f88ed11720f3c10f8005000e3b141b987ed1ddd2206004838b239a19c475981fb1322220442d88c523f20a8a440cec91d460e347628ed706e63bbc47c88808e6b3bac415873491030e2c75d846f13222202470c3f911c1001e004838b239a3a8c75981fb13220cdc11d86710ce61b141518ee9118e2324141885f10c63b2445c88df071a001c10f523f91f210aa62ac82b1dd5216642c800e8f0f0024759838b1d760dac76b8c551d8900261c58ebb00123b243c3922788de3b5a3c3d22113220e2c75d92271dc248fc75187870032029407b8e6f15962b441848eed0e4a1b4c158844d04711e1e91f8ea3066e09b4910838b05661c7c3928786a47f489c770922100123b2491f838d1d8a102c15792271dc20024764923f071a3b1420583892442007c1b48689056148fe910899107163aec91f80a501ee39bc1808acaa47f489c770922113220e2c75d82af05661c94776830318ae11346295227a44226441c58ebb244e029407b8e6f060a2b2a913d22710b622dc91f9221056548fe0048ec9066e08ec1c58ebb0e3e1c947768787060e09b475181f9071e1b1c1105227a442264419b823b07163aec46a923f06660c1c913523f93220cdc11d838b1d7602947378305066148861058336a42b07e41c68358a3ef22dc42ec99f11aa0cc2004c85d0e4a002242ec33705060e2c004871f0f0d0026004833704160fe4158483590ba003a004c835001223824afc1bd1d01238619b82691d4607e41bc83771dde39d43c980ff06b9002619b82691d460e2c75d800906020c0c7378eed11b70294392820b0565002600491f690cb07040694009866e09a475188dd10be22e40fc823b05063ba43628223009e39bc052800911c221944af88db10b623e44c886950f2619e438682b305ce3b5c775882b086126461c5842d885a3aea437c99312e91cde8fe83388a5314a4290862a866f0e2c75d8337085b397416a8ed6866f3b5c19b8eef085a1cdc01380471dca010c73a882510dd22764cf88da90df167c3508ec910de25dc07f883490df1e4c41ac36b1d891e96437889c8e6f) (q (ReplayFast.packedGroup 6 0x8d475144058f0e39ba113c007044e3a4a104c0071d261a7c19b800d1d9207dc11d823f1d461b3c4b48e6f0cd2231c759871101420c4415188c9132622bc2028208918f0abc3ccc019046919a600387991d250f361d186cf04e608ca19bc3371cea3aca19bc34105723b5c0068ec9000e3a4c19b8ea3047e167445689a111de19a40a683cd061e3bb423883d10fe21ddc77443cd800e3a4c764823f1dde3a848f78c0a866f003476480071d263b5c15c81f706820f3412c8ee90d9e25a47628e6f1dc202841888336879b19a40a682b90b3a22ac456899f1342231447783cd000e3a4c0fb8da70466006c02e86850da60da47378eed07f202843898315054d19b6389831501420a8a201c00d000e0da43cb83871da2100a1e6c00d1d920e241d183cd08ca3b82334c6691d4619b44b48ee900ba231c73a8eb30572003476480071d263b5c6d3833f12be08e41c483a31dc211948da495f80ba369c463859d1156267c462868504561b4c776871318aa3b848db801f12bd46de0038e9303ee0da41fc82a50136257a6d3c8c70b3a22ac4cf88c5046a08c436983a31b4d25a636782732495231e0068ec9000e3a4c11d8259247608d2336c6691d4639d47598e6f0cda0c4418a8ee11dda1b4c1a08ec48cdb39d475980a10572001c74981f7118e1674455899f118a19b247fc1ad08c116760038e9303ee1672463c00d1d92001c7498ed70cd23a8c73a8eb3057207dc11d82591dd21b3c7628ee1066f0ff414f88c5133e0cdc72e46699cea3acc15c800d1d92001c749823f1dde23fc737804f061a07dc46382230cd219c410189692331231e0fb88b71172267c4d088ab118e080c33591989ddf001c749823f057207dc770838f1dae01444cf88ab0b3b167410048ffa3de3a0407281bd01b207d4320865f0ed2475a472c98111fd100e08480071d260da43c787971dde3b5c35188e5080546d60fb86990fe2080c1e788ad134223ba8ccc0a1061a0a8a476c30f0d8e23b2772c6c70eb13b161d182329ceb397476b82b905ca3bac41380071d2607dc34f8033001a3b5c10488af132623f4750843293230e8c1b491c10d0a263e00c823892eb029415940fd8c8a20da028c8b7118a03f2006c0071d260144775800d0f330b7476b400d9dae001c7498e5d00660144775836f1dde1a8c00683f903ee20ac3cc495f92be034a4b4d2131155244e4a5891287f7001c74982db1dad0146006805107f6102c3b991aa92b348e4455486383ee08221fdceb31cba00341fc83fb00a11e7e326862a8f330824457899311fa10c21fdc09f000e3a4c0198ed7058607dc3b98eed07f61c4c3cc82a487f7001c749869907f51cd625e84f8801b001c7498ed7001a089e16d8e5c81fb0c2c1fe82a1053e19c40028226801b25a40038e9303ee0dbc77786a306da39d401b8209115e264c4ba8ed700a2397400687351d4603f412188628e6b0e741b4801b046103f61b68e751dae25a40038e9303ee0dbc77786a3006e0824457899310fe25d4455899f116e014407e87350f3e1b14431c8631dd11e7e0038e9303ee0adc00f80a506d239bc1c4804f04491cd672e8eb3013e02ba336c2a309671c443898eeb0ee63bb207ece5d06da39d476b8969000e3a4c0fb836f1dde1a8c01b82091162260444788af132621fc4ba88ab133e22dc07e850f015e1a2c33e80071d2600dc0fb80050016027c08a8eb30b32167c3928ee51dda12cc3638015044a0e241b440fd8e1a001c74986a3016e027c759871f0e6900361b68e7512d2001c74981f706de3bbc3518037041222c44c0888f115e264c43f88ad1342259c455899f12b2014411d828904de0f547748ea306d21b1400a802301fa04542cc859f1dca19b433e870d096612c428784c7016e1b9c006879f0cf119b62cf8ee50b321b140038e9303ee1a8c01b8209115e264c43f88ad1342259c33680b70a1e12b426391b48cdb026c04f866c92d301441b68e751dae0dbc7778969000e3a4c0fb86a3006e0824457899312ea218c3f58ee892d31e3c0038e9303ee1a8c01b820911cb22c44c0898f104a1e8a431c0071d261a8c3bb877d12d12176246859f0935014675d80071d26014411e8ea304760e7412a923c8f3323244c988af0411014675d805110ba0fe41ce80071d261e64118823904ee1b4c7748eed0d32218c759840b1dae3b8416783071321218e0038e9303ee0aec17e87130f4f2394150479987f2001c749805d1cde3b5c3d388ab115e267c4c988c511fa218c75982fb01421e62431c0071d260b3c43148e59192264c457820290bb01441ce8ebb000e3a4c0fb82ff11ca36ac42e8ec50f2e3bbc35182031dae22b44d088d723d93b16472839d1b560adc75982ff06d2006c76b82390f4e1af436988ab1dda267c389897d0eb136ae34186890472006c1b44da79dda3b8462ac713233126463d38467066722b4922833291cb0e7446e42ff85fe237600c801f04721a141b442ff85fe08e400d805d06d239bc34482fb0cd90bfe34186d3056e3bb417e8eb280a33aec75180510602473418182ff1cde3bb477080a52435014675d8051133e22ac76b87a7800e3a4c167840306de3bba2cec0071d2610160198e5c880707dc351820280a33a8c75d83b706a6001c74981f7116e23141b6836f1cea3b5c77782cf11ba26447598881080a) (ReplayFast.packedGroup 6 0x496628192578ed2154a777d2551dde2eb292ac457038a18a4423524f826e11149244bf592be2fec4538bf90fa6268c7378c050c622fd492988010ffe172c2ed8603249e2d5c7598bad03a24942759c64f031219644a689a90266111c759525392be0fa45fd525188ae4672927c5650e062ff275dcebb113d49262f4864f031247e40d85245902e2054347523d8b2a493a91dc315228d489e40c845d1099488e2c886430b5d48862c885aea433192c2b785030a594856033815aa397051c8e545ab8b2216aa4abc64d106d25564ab895492bf1f4c4d1895f0ffa48544228ab50ede1dd490c8c0910a630140f48666a433193441952158fa6268c4af87fd13f6205442f520f83d2198a4afc9a30bf630144af88531812480e4068836a3f324bc0ab51ef8266245a8e5c1cf2339257e602864d12bd02660a284bf0bb1025e04b801101313b86406863f106d217e37c885e93473b8460285fb2396268c3e989fb03a61ebc3df8ee910be212c422880510320f6423051ed8ec247363d787bf0d1d3b463e98ed09dc33b848e5c9a303ce2ad28e0c1890ca606c4777c44717e9268e77789a2a36f1ebc3df8ee89dc33b845fd51b588ae0fa42414eef9dc22fec1f48489069e2ad2776c64d10713bae4228ee98ec21d943474ee58c0605f2770c85318121f4c4fd8ed1901a193441c88450e321d943d54ebb93522532759c89f0361114e2298ea3828e0712750c14523953a4e0ca80c5038522de2f1858f116d39d62ff8703100939be2fd88ee9b4f204c62ac6490e9220e2477c1eb11dd0cde381878a8243116c19b41198242046401249a3980a264632091c692bf214c6044935934a268a48bc653087606240d848ef8c82198a476c935118b269448b48b78b4a055c457c935134a2252453c8190fa6226e228884691031b24422485f8fa61bb434788170ec221123dbc5910f7a1c8c34747ab8f561edc347480792ae229a3d3c63f0cc51e1e44f89a9120d1d3e3e987c10cd717d440044b38bd21962235c1950389081601d820488cb17cc32385ac885b190c24f85ac88070f242f7815a874b1b5c36a85d8866f2064199c7df108d0c1634a87eb0dc50a7636b829c85ff1a0c113c057046901464ab889a801b003476480071d26014475d825105fe0a342018227239a0bac5fa4227860a39bc17f8ea3044e100c1d288ab133e25f40288ebb014a0adc8d2870d1dda0c0c772430585fe3a8c0068ec900a23aec1808e5d08ea0cca17fc22708060e9445689a112ce22ac4cf88c500a23aec00680071d2607dc1828ee107460bfc6d588dd085a0adc7378eb3014219b415183371dd910b602e83cd052e08c2201c05108590cce0068ec9000e3a4c0288ebb04a2100a182c0511d760c1475982f9001a3b2423580071d260aec1288332860b003476480511d7611ac0038e9304a20c1472e840385a20cce19983a487f749144564305844e014475d8307060a4922113c00d1d92001c74980511d760fe41138ee108d63b5c167880707490f363678786874b003476480071d26014475d82510b39089e1fc800d1d92001c74980511d7609440fb840b1d660aec2ce88ab133e23141138eed05fa1c4c1504227801a3b240038e9300a23aec75982bb04a2167445689a112ce22ac4cf88c5044e0cde33586710e223bac0068ec9000e3a4c0288ebb04a21dbc27d8ee8844f014475d80071d263acc15d81f7054a0a8405091cd2432217a028c0071d26397401983a500a207dc11383f908160fec7598201013e22ac4cf88c509660a92113ced7044e0e942ce88ab133e22b44d08967116e1194759874f1dda1ddc1e68ed7044e0e940068ea100a20cdc003829323de2fea1e6ced7044e0e942ce88ab133e22b44d08967116e1194759874f1dda01441d183cd08051d3e02888c5074a003476480071d2607dc38988ed0cda3a8c73783a3079a017411c8ee90d7a1a6427dc7f10dc511961d28051066e001c74981f7055e0ac400f80a50d121c941b489911cde3bb41c48ea30636013c10f4405815218aa201cee90da608e400d8402874b01440068ec9000e3a4c11f82591d460f34774405180a20fec72e405180a20d7c1d2846300a20fe4232823b080911961d2846300a20fe43a784059dae201c2ce43a59dc20cdc0068ec9000e3a4c1d284051dae11946338bfb071e13ea3a7c00d1d92001c749823f09f7096491e8ea2880b0d7c02843a580a20fe47708337000e3a4c0fb823b074a3acc2028ea309f622bc4404405847609cc0038e931dd21a641d28eb300a20cdc1af83f91dc2001c74981f7080a08e43698eed0e260c4c3d344059dc20034764805d1cde0c4462b84651dad0e960288ee1066e003476484171dae11941af8c67071e3a8c62b82091dda213418e86d5080908263698725240608e2028cee1066e00347648007041201441498ed708ca089c1a58c7714220ff475982b1055e315c6d580190026029422383a50e9e2eda463c71f0561014611d82731d463b5c19b84fb001a3b241c780071d2607dc113859d1156267c45b805104423acc3638eed0cd31c9415842099dc219a40068ec9000e3a4c12c8ee904121df477546699dc20cdc3348eb31dae089c1fe8bf88cd33b8419b80071d2619a4158871f1cba0b7c7754669866e19a2457c99f11561672334cbf5055e0ac427d80190d06)))) (q (q (ReplayFast.packedGroup 6 0x185249fc9450c29170e49f85c2927b25042e14861927a170a007c861001d4c16362822583f20892981c1390363194c0d853018bd21966327865887c7180c1f1526583e64992232c59108c919b60fd866c8957123c25544b1891e12c23cdc5950f35042e2cb810a8b6316442d845ad8b2216b2286c4930a1912b624784ac895f123c25744c58922131297fc80d21a948f63ec923ca4670b8c91944dd89ba4bb656892eb8c8207a493252db808214b2965c6db0ffd47062ff87031005137697692db16ce1374568491b908e212c40b88150eca217c8e687fe89bb321c1d68a1109ba0efc63392fd18fe246c64586330fae17a450891cb02422edc63b92c30b8e4bac7598c5689bb4bf463f806d09ba4b2c64244dda5fa31fc31784dc923719343dd91c10ffd13762f487d325fe056c25988990aca158c97589871902320c2e384b51236486440284950db6137297ec5ff0e064bce3e988048b5f17d42d7490f921e055a2d7c6470b2204b42d75169a2d6167c8b452eda5b6321c56887d325da480c6458633076e2d9c1d68a1125fe4bcc63f806d096615742b2856325d6320464184c10c96140c3b485310a5a21143589244a5e72d9c97f92fd25e6321297fc133026e2edc8e58c66a5fb1f4c38187c10ff94bee25e85d8a5e71f4c38187fd0f3a0edc50888b7021a4bcc97cc61b25ef18a40d452f58aee16046418c81096e125c26d52f38fa61ff48db8844a5e3192c0d152ef835e184c2a04573897615cc27c45af8f8216ba976d203191618cc5b383ad0b8e17fc63f806d25d60edc1ec8c6717fb04dc259c5e90c9e056c5fe84b2a5d715742b285631902496464152e98a0614c2924c1332491480e32687bb24054b9e38187fca4c319343dd9261106e20f440852d7942220343ef92d6a397117c8e552e581da025a96dd2db190d3a8e22f8ea2a5b7322496d92d2a5c704dc1cc48818fba22023e1c7c30f623ba2970c80d0665437e10e90dea5b74b6c50892df901a193496ec83d25a220e296dca1125b3203496bc845101a193441e883725ab1ecc77452d3909e322a939c6470b2204b493952d18e7249da967c6cb0e1520f63a187c510794b364068c54a59717d450887d3100220143d6885ea59323dc45052c7877e04dc45b490f826e319a437c73310de243a462c8c5123d4b163e983ef2587200440287af10bd4b0647684d8819303140648024a57f04ec30352bd9916213c64352bb8ca604cc0d852b9912e056a408c811101e1a3a95bc629107524664cd8918a55f1d0c95752b5826e4ace2f6815aa56301b456952af8e721a3a956c63f24e14aae2af8c9ca5531ecc3e28ee891bf264c46f43e38fae0f8c40241dd83ba4992953c0c118ad4a963b4884510924a8e3ef8460a34f17dc8d3433388be0cca950c769019a21142e9925c8b47163c2d1529f8e3249da468c98711a20c8a94ec7d310014a4e1c0929307054a6e451929991ce0e62433c00f1296219a8d3c7c7234d4a5e0998156a52b1bec27a5293808608628cdc6530892466a948c5e70cb21584641928f8976495a946c05f01ad4a2e44989239352248a944cad300da2a1a74cc06d1d314a1e3e98ed1250b1ff491e885e885b164421652618faa1bb43fe50d58fa6211a75cceb921aa090484d51ada1de145c79f51a78b2219149304c09a1b2098c8d34c05843a0e6255ac5712359257e4c388d0875b257c55a83ac92bf3014604895ea50704740948024825f04bc08f527f832e072a935c6270a650eb61d6927f0c8249ac44fc6630cca12142e4877910950eb644f845524d50eae1d585d707594a0609988b6a4ff49ac6048c04a4fb1f7c600527b8c36187420e52798b1e1e842d252738f8e16ba603c14708be46725fdc54d01b1257e5fd895f180e21546024ea38c3a3a8a041d1b3034501e60418079004949a61a784889813227c4af8c07109e3024928c80d24131f7c22a884697ff164490448f7934a23da5fcc58f092e1682471c9a911c52fde2fe8662913f49cc4af8c07113e30244278c050c8207ac934489fa4e6193444f8c05175b07ac33287a70b92203441c89fb8ee2211249dc9a91276170a44fd2730c9a2fdc4af8c0713f6179c406883710721abc3a4873917fe18c49288bad24ee227c423818908a22fe293bc7d90fba1a3a928c1d124a2115c2eb8846a4eb0d4c1cb52078b22481a939d26b12be301c5fd8855180a2ad60f48ab4a4e3160c2fc865ea4df04340d2526d8c9a0692494c987125149ae4af8c0717f62154602864124d319942c48ab49803203442340fd8f8e03f244fc65312be301c4278c09101a21144238769086a30048cd889f1352253432c856118aa2ffa933c5030aa549962c48664a4c7115c40c8eef108d181e22e8606a4c3049c2d744538316114a92fc5950c55470637691c1101e20da92ec5770ab1496e31e857d0cbd470637c91c10d1d494e24b9070a3831ce440888329ddf175c485c44f0c0d22a648588a8980718a441b48e79336239a5fec951112f266c44b4bf58faa1f44347411f823e00925abc64d1347204c41b498d932626324afc9a30fa6257c5fd88a717f22fd45ff92531002171c2e586030bea17ec2ff8b57180630145fe862f0c9e496c77784b3129a26a444f81d1175a04cc8e04eef8c9e49547778bad031204cc0d88ebb0965496e2ae85631802) (ReplayFast.packedGroup 6 0x20c0c3c191031631dc62b8bb68107019c004806b09ba4bc43828587069a416463f919909aa4152004c06b010647946429047200a409464481870c7e18f46458c810f4241d40049071092e31fc1b0c5f90ccd061e03586650107020c0359005030e1b72041c187190a2d9c1fd806b09ba284408681531d0201ec04286470105042e1b0810a8af72524371451f8d6a12ba0c3cc8716ce17a4823818707f618bc32c894f0dd64b2a0c3cc871912061c823862f16ce17a41fd83b700d6137474086590116253c4a88c7f0dd6246444b85a502aa1e742df857a830f3224643862f16ce17a432c84dd00ce411c4a786eb0b46147c640894d1246036c035887b030e2eda823c59907f601ac26e8b67142204340a98e8100f6021404591b318fe4bc464084ad24a540962fd866687f701ac1fd8f1b8c8219921fdc06b190e0fec80293190dbb04b464243fb9e364c3c644806b09ba08ec82b8e8105160a04143808b20e640948238c7f0dba00dc8cb83fb06754a8625b928f89fe150278dc06b1e364a3c642812d20093c6e987806b021a3c6c5db92a124db062c9364f1b80d6415c015810d251e32140338c8700d6137411d8647263631dc95286311e3603ec05c827b051221fc812931120e54c6e0c881a4a54b315c5b3528f990e4c3c644806b251e2edc0c592a5263318bc5b385e909ba415c32c8951112e055c09b83d518cd4a96086926d25a54a3e643862f261e32245b385e900d6137409990570cb24a3c4a6815701b60f549528c66a62f05040855315927624ca989c6d304714c4634c91f5232d21ee4a6894f12461bac2d184950a3e02fc6408c7f0c964864296887b01ea320c27e80bb0a814c3e03584dd07da415a986c3ed09b94c2e2d8921d070d219e40688488cf3219c33c400d801a001c1c05309915e0552983c63b0be2197a8e2c84f191101ae0358c85254e4712977d3010c624b162c08c80a54f191c09687c7180606a2035cb67039e2edc09981e9190e01ac64485ef0c5e19644a88897258a4a9c0aa52c596ce01ac64485ef03d2321c3178659129e1bac962815325971fb42d252c596ce01ac64485ef03d2321c317865912a2225c0e78bb70266055c953c10d254219340d4819118ee315e4c38c56a54b0434099884f191619340d48185032206c42228c76a51f2d9c44b8951251d4a8664392d319114a3e98086330c62322c9668c80a46b1da48e4c80d10891f0e3e18844a38b01ac64481e9257914fe27f853e9cdb20344c54a0f86be0eaa506c5d31005243e26e8b67076e0f8448748e18ba6201243dc4b5096e320c06691c48b3b127c05f457ba596137a28fc495092e02fc63f44b98a3e18aa05fc70909e901ae26e823b16ce283c50681cf03d22edc64381330bd2167407380ed01e216bc642806b0c5e4c044a6895101b6248c48c889702aa043c08880bf190246642c38c7f092e396c73684b909b502fe5078a0d0a1e15ec2b78c7f190612dc4cc80bf018202f442c887b11aa02c41988e5480d72d9c2f484dd141e2834642862f2602253c3758581190246642c38c7f00d201ac24b85a302a6043c1f68fe511c23dda8ccc4dd07da20d414b87091d671aac25548358426084491b459d906a16bc5b381e9190e17a40e78bb7026613745078a0d190a18bc98084b312a20edc48c889702aa043408781110b3a320475980df010a022c2568c7f092e136c7ca8ffd097312e4470c8e1013a003c43f4eb3801a001c1bf459d84762844287864b0b3a01ec04291f08b3b167472e88b3110602e241ac1e9190e073c5db84dd0e0a0d3441a8eaf8b5e321241ac06716ce17a426e862f260225344a780db12461bac41a818718fe320424b85a302a60fb48b3921d052d061e5b3883518fe01ac03481330a1e061c2d184950996486464192a71331061e5b3813309ba283c5068153021e0fb47bc80b910fe003c0c3809d035d20d60338b670266137411d8a0f141a131c2ff87090ae613e427a8c83096a12544cc85a3017a02fc015810f00e620d44394bfd897613c24d6c63b0cc526a61df8bfc934b1da42ab49a180b217624cfc1430049266e28d853f124624723dbc7ad0f6d266632892ee8837123420d49938c064b124c5d2a1254924463508910930f17a475949858d7e1d62446c2cd111926062b8928e840b1a94102497d83f246621e3c3c71d5d224612391c883fb07f4448496f83f648d20d9c6530365087e0fc821e86b707f41ad435983fa0d621aec1fd06b90d5e0fe8356844707e4111422183f20882151c1fb05450a7e0fd829e854b07ec15242a183f60a82153c1fb054d126624684988937123424d449d891a12722d3c58f0b4d080e0fb82028a8319442a045a58b1e16922d0c58f0b4106de32981b6835f194c0d741b58ca606d22a3c6510a8d151632885448a7f194429f45438ca2150a103c1f7040d08060fb8200801f264c0074875932621d24a2c9a1128920d64d0883492c326844c5490d93422432456c9a1115924864c389209187261c4614861933621824adc99b133124fe4d2893e923f269448f494193522502482c9051359252e4828984929324144b74915920a2452498c94b1261221e4a5888690ef252c43b48f1930223c2447c981111d21664cf8858928f267c4be467992c219e24a2c95b0cf118564a486149287251c30a49419286)) (q (ReplayFast.packedGroup 6 0x4cb49a8932f00121db400481e725854cce3178658a587163c32988a70fa64bb456f89b726662b4c567862f1016062496588a101b624fc4a684fd0cb215742b183e915ae4b0c3b485c70aa54d463e983e91ce91c0638087fea69f125c8bb534d8bae072a9a5d24510894d260c4844703654d1e56f884f26694a7e9a2880d0c9a20e43578c01253e21229a2c80d12ad4d0e35793418e321a3a490c01312414cfe40c841ca67b1c24402533b8c9618aa99cc455248a211a99bc1e7150d4cd60f38adca667079c5665331802208da997c1e703a22a82996d32d16da17a4655532d8bc617745b752ed83ce2b6a3b6c1e715b1002697680088ed71db43b5868ea6571ac42575329898a1762993c80b1281322635a84aa9423253432c4009801228448d38c88a5a31d243a184aea4c320644264c878ba613e2642c4bb0aa5320e09e817a99031da44224c7f8e864b42568c5810a6128465688c87191231fc642862f0bba28449668c810aca125c40692610b4224cc4918c8325be2112930c64d24c14c9625686baa647189c29853218d6a12c2645c7490cdd322664380091422322c42789931911320e3aa876919064c7e25b853ea63b180c38283f51009032e0658024a633192c90c8503262312c43588530a35315b48d4530f8fa64b0a2b9c4d10db613542b9530d810e05e2984c80d26071f4c42252f58e021a3a8e2c6b9246d2b466438009238a022456851dd86fe47741c349539252254a8e2c0090246471296bd2d70b494bbe2d192d78dd6253c32c52d38ac214fa8e2d1c525a6468a962c79d1075471664592d30012471409192c4a5a700240f08ad0a59711140c49302a58b0fbc0bc49ad8be226b2960c057051d4af64098838a573174c2ad52a588be0712948c7050ffd49863ce8836a4a719340d352238c82069a907c5d70389479638283ed0ffd0d862c18360a39f4c242d244db9232136a8ccc5f90cc541d61bd81a498cf4ae46335073828e1f7c22f83aea0e31894299505784561f8436c48f5901a20e22bdc57b11e9411e3ef845f109940963dd87fea00b014c048500388ba3abe40c88469d03211c42284350eaa06d42a1897b925222923edc74912f631522e1c7db06c61e6a26fc5c3239e137a63bc5090ec6154a476c64124e11386270814391da1682085c1430215319e45189271331315e32080be801300245684723a4ee21122a7c7230a9e14325dbc5ff24c12d9e4088c54934b204441b499f8a0e14b2487c1370786056a3dbc4b70a8115ce003829689bb1b8c4a28966835f01042564009a5d6002208fc149133d02fe2fd865e801300242ae84dd190e0d3408f8c810aca31fc04580fb0012321c08f8c810aca31fc2ae84dd01161c1c2b08c83069a02fc6448b670bd213d424a85730be632144278c8b190218c432781cf176e03dc05d81af2522153c3c541af826619344a6894f01b61bac0d785a30b3b0614251c10d0351047e0048c87023e31fc2b18c83017e32242ae85030c9614c43a492d2823f13741a680bf1912321c004855d0e0e213c64587490f1902fe64380090aba1374382834d017e322c3c68749190215942b08c7f0946320a05fc4dd0012321c1a6855d142202fc2ce807b010a022c63f85630aca320c64085030c9648648d9853101f2068c3a280c7023e12c22cec4dd00120d342ae80fa817f321c31980090aba137405f8c830e0a128c63f85651902140c2ce80df134916766438633017e320c00484dd0e0a128c63f8565190216745b385e90a06137438284a3069a00242ae864b243214c43a28eaf092a13742cc85a3096224e402387a5121e0a5a2cec0090aba1374508810d0e0a128c63f85651902140c32592190b3a14c406f807b010a1d142aa8557236612c42e384c10f6e488a2cec50309ba1c14251834d021a00242ae8a110c96486429887450e76167464285f524461eb434787670f15167626e8599096208441f682968947022c2ff8572817f2d9c2f480090aba13742b1856118fe320404585ff0e1202fc27c859d092a174c64284a30b4624e43d2890f1ce9128e26e808b0012157438485ff09f212fc05f84a314220434490c64b23e101ae24b85a30a36248449b4009801216240354a0d8c6a125c96085a2918b04b43e543fb89b2231428d41878bf6020e320920e80d700240358b67190e4bbc4a68923010604c42df81370266319c5db845f0fbe07240e280bb019a18a464183fb1099020e5b38083190e17a400492ef12a2225c0c381570786319c96b92bc8dbb0504012418780d604348d192bd0107321c6448083030d0fee3aa8544830f2d9c00486dd12a2225c2f4806b030e019c07183fb02a91b76980862d0c5e315c6424187830e283436e4c578bea4c043198631191632043dc85ab0a4a20344194a0d96ce17a400484dd0c5e4c3432c894f0dd616942d1879d092a283463f84972589061e03584dd1422061c03d8085011646cc63f81a325e2191c6408c85095a125c80141879d5e4c340358b670bd213743178659129e1bac2d285a30f3a12545068c7f092e32040c392f0941b17fc3848a0d09ed020e0418c8690f702b4012408399123abc5b38c890106054c2f480090c5e19644a889190b0e4bd463f40839d5e00240358b670c5e4c340418e7b0966038c1fdc1310266470c5db408396ce18bc9868599021a) (q (ReplayFast.packedGroup 6 0x1bb48e653338bba4ccaa17cc33185e158461644598ac22afa198c0a105f61164198542d82460682a15c6d3249550a601982008b83029402e80dc872b180c4024393872a17041c9542784aa096c75a54258bfe180c04a5423806a126490080b0a8431c7c1728974a83f1afca0f5417813e505aa0fc699275e50760199196a83748742578041052d5066273921ca82f1c4c17e833508b3116415151fd809e1b14180833523fa088aa0ac1e30341504e25b85630a8150462eb8845108e1b4c1d3823882bb01540ae90848f7317d432287b90b551d9e3b384c10aa513a627486ab008212c2a07c1e506c1503635386af0ff9041e08380a300493aee2da85bf0cb23aec0d8540b8c9606a2a04c7cf0dbe1fd2a03c1250c8e068aa02cf5f21320b7c8a253f385ea0ac29eec0410d5613a42574f27901a3c9c776529f824a16b2793d29f1802008c3ec925126a20da4953929f101a005c34580210d024f7442487730e964f9415993f304323c9a9eac2b705d54e761a7939c9d370bac1d64e899d36095412482611d113a6e9ea825b04863a6a9ead3d51d15500e85182db1ed95006a0090bb1f120b448a15401a8023d9c1678f30a8030b6c16a909ea14b1da42c5878c9d073a0c81a8241204d421601e80949e4f3c9c842910f05b63d1a842c2c3058a3dba793d085214a0b2479353ffa7fe42e41628f86a7ff0b241618f2ea11f446c7a882db211d4ff61c3810982120da29ebd3fd27ae3d2c1638f2aa7af0b349eb53fd9f1642f4162911ea7f74fec16482db21254fee7aa82c31e65080e1218202a2b30c2c1504f71a2aa3dc41709158a7f30b348c153dda7d2203442493f50e324f749a882b500424a7a9eec353083220344248c0127ea4f949f4871927d64f74406884927d24fd407e877327e54fde1218249213106e60dc80a301a54fd64068eeca7e7118c242848107ce1db29f8d3f127e644941648f92a7e70b2c1708f4ca7e345c488b82cd1f054fbe0b3808ea7db007493b5105a22e0b147c1509ba20a426c161913ca7d71acc9e88218a7d320343269396a7cf0f9419e8480a5af177496b53e586960f9424053e38fe23dd29f0c1d703894dce2ee9372a7bf07c43d353dd85721dcc33487a4a7b73c441618f0ea7b342e47c382d122814f5e16f9088a7ab093c83b53d38886087481853d1802e49da9e7c1d102814f362a1860b8c1619629e5cf8f0fd63e229e4c10d0859183e424884b0fba4912068c60f10c1033e06880cf00494f1e3c6854d0f094f1632385aaa7871da42bb878aa76715b49d953c1832206a23e1c8390f8620da9dfc5ef02ad4ef60c881a6a777186c30e841e8a17142c012442d8be610b281bc301206d06ae22b84848257191c09581aa8283062c0d340c9828203223e1c80d18fe1f0a064c0c9237305040e481c7028a46e29dcd27710954ede0c7818d276b021403d80248343068430e81aaa7671da4281878b0aa61bc437e85d326954ec62b887690f15226e40c889aa75f1b949d6c94911694eae0ed844f09094ea606291a4a73f12dc26c8919273d4e9e383878aa74b189429553a3832e071a9d0c5cb0baa13da9cfc95126652676045899ca4db074493653178b0e03ea0c9c193262d05060a0919ca73b079c242539b8dca01cc4b6c87712d94e6627f8542a72f1d2c41c53958c4a212236ec1450db915fe31e857ea72717842f58b92a723483c331938f8b92172c92a538d85ea476c175520f8c3a186c22b920f2717115c42353898eaa21129c3c9190fd613629bec63d26f9137e32884b709bd15fe2bf8664a5bf019c2795281900e23aa8fcd2df036d44360608fd4974747d443f499d8e0e161c27a47a58f4a2e8c4ce910305b63d125d1c2bb05a20b3c7a5499d85860b147af47a58f4a426479282c921051e963d28f2305aa42224cbc2bb05a60b3c88f493985860b1c8a247a5857e0af479545b3a2923db4164910c8b4f18bc94044cf8bce2e8a264c58f099224cc49c86eb12761e944cb8159099e1fd2265c13323f24aea264c58f0b66169c265815911261e9449d899d0991132e26584d5127626543fa4ba38bc217bc5d146cb8d9a1b2c2ec53858c5e16925d2cba50bd2362a9c1c13702ad4e0624b85a2a6ff15d4332537d8afa199222cc45911ad4dee0c8933e894b12940958464a6a71c0c1f48e750ffe174c3df84f926a613c29bcc7c50cdd4dde2b089868fb718fc2be87daa6eb1bb43ff53739d764cca9b8c56126df13fc0608e80a6db19243a4852a976b0f0c5da536b86a648f29b4c5ff0e0613c248dc7d312354d9e25087450a554d963678238a6c7160407b536180260242035c5df00d54d7e1f4929ca6bb0294012535b889a12023b6c00903d61db29acc77f0cbd4b7e4bd85448edb002496f876ca6ab4d5433753578ada155a9aac77d0ffd4b5663f92d510894b7e9a2864d101a20e435781e70f6620349aa8845136e4b7a9aac9b71dd14d4e0209236a6a34d14326880d10721abc0c884512356300438c85cf24ee4d1e249862aa66f1adc3e552c387ca0a523b6c76d25860022997cb6f16e6213c5b844c989921fd2961d2c325d94cb6657884f19594b0e0f393468edb002499b800925861154996932f0eda1f4c42588a703ce4d42647c769191d4d469768ad3159e18bc3b48ad71596158c4c3532d8fa60f7c73a52c38012) (ReplayFast.packedGroup 6 0x2112abcc7df108955de49f88a0a3bf477c0c1557589fe050aab9c87700e555c632688392adf31fc96c556d8fba2132ab5c627035155a61fb91dcaacf0d1c1785397901a4e5aab2d1a52a8e558e0c7862aaac30cfc1754941811613e249bc929126d14fe27f8923128216e429f4bff8ed22ffaaafc44719955576036815aaab7147ca9485acaab308e426086d30ab50f3614683cd052d555e27b877b09e555563008092aaa7014c069408981124c5aaa8c3e50692552aaa7c3e5067a12228e2c047238955364308942aa9707ac24453fda7fa0e02aa4c1211a590186118823300c20e92aa3c0ab056d12fe25f838aaa8b1f1c91055118b92172c1d84c1988a254443314b5d96ba0f2c1e18c18a4f3178493c55438322206420f4b7b868a12225aecb5d07822deaaa0c5c90b960ebaa94c5cb0b9254a41d8553f897e020427b553d80a6023aa9dc67d0d121f2aa9cc479108d54de3ef884aaa6b205c15a539d884e2e0a986c6532619032e228939c818f031c0655533869e121aa98c2a9083d2ffe2bb85568b63191c5ff85b0aa5f1abc3e555258ed25492a96c6470c5554ae22a8484aa5308a4012552788a21212a92c9812762189428487238df61c8aa91c451235554860f381a0a5834b0414b551f888e519aa8ec4bd0db1546e22a8480aa33523410592c1a5820242852d0a50f09042e0c6810aaa2f114424154fba9f644a296ec769101a4b74422551588a21202a89c0bb0ab554462e48eaeaa1f015c049530b9032477c20f5221a44217cc985550d8ed64982a85c123282916c690e85b0aa130a6c20452c58e5a4b12a83d4ff09595416008801301a54e263e69388925f25ec2a04403887604cca33892f080553a632085f129d1540e37886fd248954068508939221553fe09481a0a9fb063c0d354fba22a1fbc89554f98922164c2ec4835906a0a5aa6ad29f0bee147ca7c4f6d9eda167c7825175a27e45248b6c59f201d405680a916d0b3e45d29ffc08929aa4ffa993c4f909e61aac91b41438b1e18d449f41278bd618e424b87a100ef050c26c4075824e27a2000c075000201da986c189264d27a61f5930c8f2f0e1c1bf879706d105ee4f4802480ff04f403f817aa9f3049490354f78c8e0644a78c12d03494e0632085f1025a48820a2c635270104160a281050049501e0f09406a8130f04a0451fd849247f2506c5df1419525e2f794f0a91b0f94a4b53ef807a4fbaa13c259284d4b5e31792d684071a641014939857624e25d2c4cf17492b463258ad0921f17bc48754118d6a52329f0c13b27c14e4e0309410a54b17bc9c9499f8c96267a102c147254907de0fb8204a9e70b9446352ef8bba18bc977548f8c8253caa45c5f1291d4f7e0f2948aa72317f49ef41df83be4e42750c1cf1d4115661b3923c8a1715642ab84c30a1553d60f889ac922f1f743ec92451dd221221c5c591071516ee06d86531016245c0c485bb1281153e31580a70a9d53ce0f48584933713fc4cd54f18f9e0f0c3fa54ef832e204c324862aa9db065c0e154eb891e191ca74c12d0b59539e27f9412a9cb5394429884f14a1539652b88551501538e2c984910c061f4c2ec54e1949a214c53d54dfa2c23dd428c915aa9bb079c93454db83ce50b2a6cc64b034d535e1a182f4a9ab1a1c3408e890e15534e24784930c96160429654d183c6522a601c64d1806069a8bfd17f231a14647c754cf8322114499f529f8c8e4a7aa66c3f30fa60e52a65c48f092614caa64c27d0431529e31488389d13161ca5848919d12529c448907f04a63a929ffc48f0922180427b508fa7fe423aa63c58126d953161f294c386961222a60c1ff27ae0b749fd54bf882218aaa5ec7f1212152ee9f982eca973164c248949f8fbe527aa4dc64d0926164ca4d54b7a27e3fac17d9118a96b15749b4936d14cb29942b0856514b52996532856314b14db6247849326d94a7e2fb929ea967203424985930c9a062c31554b1891e1244044860109e552be2bb94aca69f157c9a754ad8926124492b54ab802e007404a94a98b0e023aa53ce891d7a427c12090d8a6d3123c2489368a94b09fc94954a38c8e16b2a50c6030b2612443eb949f827e17629b9d37303615276326949b902606443155499888e289aa4bc20b067a0a5aa4ac14b0bb1524e5248497149952461e493be97fb15c45fe548f8c7616b2a46c5a909614bd637a92f4a91719045fb548995ae03045655487818206caa42cc3518621e8461b54838022004c06e548194561a3aa3fc6cf04ce1ab410c8011046951f63cd868ea8f71cac347547980ae023aa3bd3ad0dc551d633e8218a8e70194012547181ca0362a37c39f28db1b3c119546b8f260d72a34c8751191519e0c492baa8cb1ab41429463807e0862a30c8b310ee01baa0bc2bf282d517e1b883b0a8bb1b3c11b488d8d3a22324b9c9730861516e3698232a8b3017411847338e1e1cca8cfc53b233d515e3679446a8ab015c118545380ae51463678234a89f179469a544d91f22094218544b86ee06a2a24c3710351511e11a801d0d1d51164008c349877013461d544380ae23eaa20c31101420a8aa1fc04d044950f638982a2a8771afc3725439809e0c6c61d47318e1e1cc2a1bc05700491cc64138730a86b0f941474c3b8d8e088a61ccc3d1876158461c543386fa06a2a18c8051002))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa0d8c84f0716078cad5835503622a741aa884f09fa142a2d3c5030ada495a285cb452666253406d92cb162514062bc84f889fb174c1aa884f0aba13f492c8b3e89fb195c2e985c906aa213c5a2855d07861f3c32585e70ac62c4c59692cb088a492445088a3021a1bac44b88e70352570448783970c4e1e7403383530a6214b427c83850e9a1c1c8fd41b18716192c42781e306aa1f8c423847b153a06c434080230b261a3424983690f9618ac0ce83828363213c1aa8b4507160d544228847086a213c0f195ab036112d6060829b1f9906c60d8937303122c4a0d8c62f07861f3c2f3855d036204349248b128363192c0d481850c4e06c4298852d1142228c3a284950dd6239c77485a1072e1e749b5438b86aa21544278b2086ab215442787e303c2079c1c5927329ca2e3c67f95ab078612d46a1864b0b020d540c888190a02164431584fd0a0614146a5850b24ee1d14253852e8a17213c42a88190bce3abc21a8ccf018206d474088a30ac6225c69d93c9252d140642788550fc653942f38d51099b18bc40c864b2782043494b85a7112a1e7437585a3092a14b429785050e8a49dcada435590aa213c2c08cff0f9e2e3c1e195ab14a629543f194e50bce34849658445249e228c452810d112e239c494815b072e0e64033802b06aa01342668d51022a10b44458d3b10b201b461b834d276603dc6a580bb0a02504a266c5e7109e21545c78cff078656ac69092cb1146225c0ad87cf088a22840c485810fc6539432981ad0b1e18bc9b988612ba2133469d9591128230dc8cd8cce896b0e2c42781e124e6079c42a8cff171e142c25a92a78c8e4a5609693c0896b18c469092cb01b6253425a93008a1718c428781e707162154427927319fe1f3c0f08b8f078656ac3f194e50bce194c6a8858f252a064495385c90ba6142c0d4861925ee352c2b0933309662534033893b096e34ec2c3932709e6250427c80472ad1142e0f38d510c62143c0f08b8f021a04a408e9297112a225c3758951028a4c0469d855d0ac24c9c6a580df0ed2142a97bc57724ad4a9e40c88450ed2333c9b88d4aa52b34840c48445096a4dca939d29503ce49ca94ad2a70716079c40686310c9a21540d695c7107a255c9cb95c510721e7400495810e5a1ce427f856126664b5c4a6894f021a036c48f86eb0352129428d958d030a063cac98495290e0ad49e88587133a0864847438b83ce078442a884f0bce0e2c3ef81212ade2e3c6908d43199e111ca3388a501b624a44a69295025a192c2168d3b25ee21144c587551a9603042b193cca52b213c09088551a42333c2239467114622840c481330fc653942f386531aa218bc9b992952ba3163c37585810c9620243128817102a24fc568852d0e8a125434785a10ece1f946a5853910c14a56427812110aa34840c48ccf088e04cc9b9862f28ce228c44b88a10dd616043f194e50bce262c6a585631a7657043ef88450f3a1fb42e1815b1dd2019c2509294ab83192c2d085a5092a0434ab5d56b0a5955be0f3838b24e72154736c80d0c9a315441c8a492add167637784f4871718c40f381e110aa213c090838b171e34846678987096b15942b08d3b1a96262c3128980871704843ef838b101a19340f38e6d108e10d40f08855106e1e74ae095c72b0204cc2b092d70b3a4dca1c5c7df024221542f3838b0b9649ca1c5c80d108a1d5432681e70716203441c88370e321abc3d895d0871718c42b08659129a248cae992d3096a0e2aae8ce6d0eca5742ae9d3990952030466255d194961a3a91ed23d1dd1521e7368d332ba2521c66252a9901a322c9548844922f245c42355d19a32111c66255cf8eaa55e2ae6ccc72b97159466255c98d6248daae3c80d149a55c2ae2c64d295e4b72ae1c2c7207557064e992d8877b0ef41e48b7cab4b14cca08c04528214c6621f95a49183252c460456f8ade4c62adfc06d080556f609189e8ab7704e421f81b4ab73091c61d55458c8a5512adbc74d068e0bd2adac8450ab23ba2602c1390892301294dc6b10d5e16aa8cdc1390892466c10e929a867f082c19f82f49283174c2e48707128156ce2b080c1273156c6043834d01f54b6e325862725b646caad7c627034d20d60458707133a0d3441a55ad8f6a170a204d2c9081156ae0998139170156a60168206ab4f2d145968497166d4c46988852cab4b110465b55a38b0203e298dc6412635568604580faa80f01740694937892e24dc254531faaf61da42ba861924f3186c2a98c838ba62112254c55f263d049631b927880f3501c2fb8125253e063c0c684a9004a01e4641559f8b9a18aa265c3c90995136e26d8950ab3b0644a6c559b8e9a14c2accc0c11f61565e2c3878cab2b1624333528f8ac24a3a49bc9370bc1563624b85e18bc218d42d0558b901a55c297dd58b0c551f863f092faaa27036c09c8189088a4c340db84fd2a2549863ef845b24c112ae35884aa894b19349e0407f8c02078409284a500fe4a7c247958cab272034ac8c461108d563e10e8ce4ab1b46cca0347c58f8a1ecc347487f917621fa506c4b71419562e40c930b083e1436394850cab1345dc28c8f86ab0f173c42255858c8207a49de4ae381822b8aac1c6b10d4e13c2ac0c80d149655c2abfc80d137a55c2abec1e9034155ee3b4857526fe475c32f476b8ed6) (ReplayFast.packedGroup 6 0x4b72af2c3d30905578e3b493088987154c2ab84c301a51e663cc91e89003180c40055e1813a02caaefc04f0602088aaeec05704d60252aedd097215a092483c54058316071a850d0a1280a0b3c1688f8aa80b42847b482db2809428616e82df05a63d7a250d0a109423c94170940489430b5c25050a1a1423ccc16a90bca6530e9499455d98e4e0ac2aebd2f9107157563e783c11809574e3ef884caba31de442255c782421f7c15b8727108957162ea81c2ab57140c3b493b30ece1e2c3c495a58d4e1c2a308c611036d567e09d81d9039156060e9919caaff2064422556f8e260c4c150556989aa1262aa3c3f1298552e63aa8936a63b1f4c98e54918e520aca94bca07109e562c63243afa52e0e0a0a4c149075d322e0c4843b03651bfe7688c8a8b6f1bfc37992448a7306d40d985b70a71195e00c82b68a8b229432b89290b6a1512a43c8531a5d50262f59408a70b17749c2525f8bba497a4a0c587128105162ef81449b571ca4aa348dd8746102c46e8dab056d13262f684c8a6a717fc9a944e18bbe138299cc7df2671473e2f191ce883700bc20d52b9a572212aa39d2f912ad504e282872a91c3171c4704155a59a055294ac8192605129e09193c082ab20640aa81e303c2064432581b1094e4a545a587d326064c7442381210eaa10d45908b03167e2b24578937182720cb410e80c111a206d294ac64b0322206496e815503c607840d888531cdb264c58f48d191a222926d3c74d0a652eae3a685790a612b460c8940a86ab03041aa48598e8a1e32266c7051009128616c8f2a82ab055442981ad0caa118c0fa94d30b02192c0d892951b4e04842508d171b1e2eac1dd85e30999168e060937082ab21640f3850f1cda079c32581b1252a12845c693c902a9128632593c1025204740c888190b024b7409087d326061d943b091cd0ab256d442f87450ffe1ff4568878d07da171c2e5850701d60394119947282ab17a409981911032128432593c1021a4a542c092dd0242353c67e8d49199a13340608449077e06d461a88a11146036c3758897129a168c0aa8659092a134c4ce8d388adf254c2a044a18c964f04094929529a60644250856e90b319540d681f503222064228841f0c964b7448b889b0e8a173c9858183068a21629e4c6330c5e363a40ec06d13511d8e40e876327914f4600e80210922034c2aa53cd826606d29e4c5030ada567c93353a1821a1292962c129035117862f092c50a3502361f5808d0e0e4e829d3c60129714cde37d9336a74318049d0817ea6e311040da536b87aa0a5a9b3d2f913f54d5e2238ce8a68f022c14b53378dde1a3a993c50701594b762c99346a52f4cdc1bf52818ac62c62939c7490af214aa935c1332921497e31785a0a4af140c2b68530a3771c1c27851a98a064d5a640c3452a292b8e223844515c129560608b3e94a7189430d85309303192c935493d921a259a085c11d02151d46325875105ea1ae42994859842e0bd2305c8a501b624a44a6860b0a8118361a593a68a171d9c1c544bb8c4a14c42bc86290c4a56940d444b583660c844af88a486ab21144238755086a195c0d9860d0c2619644a98542836306c4406864d06aa215425a812126a2526c62a883915ca2bd463f92dd162e04e49b88b18896b06c4406864d06aa215425a957f03c620e4793843510b2142c25d8c81136231fa42cc9bb25ba2c2a25dc64d097618c42f3946701b6253432c855d0a1652b496e450b901a270cab844bb901a31544e092dd165d12d60d8880d0c9a0d542f384bb03c6494441c8f2718aa4e5c39c843508f60ac425a86310ac219644a680db0a162a349658a8a8a1704cca338ae3036912d60d6853701b22c2457c8a9315aa2ba41e184b4897706c41aa88552afd12862b685030ece12ec63b838b0e8a12848d4438b8d1e46ec92f41b183620d5442781210716078c44d84512a464dec3e6876906a6142a29cc60d0cb1142ead58a9d16062bc459f83c3089203041cb92810369129e281959f0b4d06c61aa884f0716078c0d884a7162513f63ef84551095129e31889cb153a13f42b28561165a129c59f44fd930e2bc2253c7692a4a260423e939483630d5442781b10a162cdc1aa87df0716115442587690eca1d5442386250c8e213c27e853914ea4ce43a284a70a6514e61c581e306aa213c29c460992462534980453996262a7457881890266111c06091f90a7212dc596450b83620d544278b3707160d5442787e30a162cfc42783550716078c3f1850b10b256ac30448958db6525a304c5e70ca62c4c58192cb0f9e04b406d88a9085a25345968659096e182449e485990b22cfa285c5a70ba6142c64048598ac62cb429cc12d085906c61c581e306aa213c0d8853909fa2cda29cc53902662a7229cc5391625195e45280db125225349e6453983122d14578844726e513f622a87df10961da459f855d08aa1f7c4258765108e189430d856313962cb49b3933883630d544278b37109e0d54581884f0716078cad583550362202429c85d30b4e21643e7884f0bce195c27e8b3e8a730e2c1aa884f0a722162285c56d0a1521665898189088a4dcc5a2453990121f3c42785e70fc6157432b84fd167e142e31287690ece2604a56884b08fa1e243c587452a061c2a27ec65316262d140c492cb0b1e228445188610a72)) (q (ReplayFast.packedGroup 6 0x4f44d04c5d88764c6262dc51928453166166908297ef1a8cad44bcb861e3f2a5aeccc11796111465c4b458ed24c0a419c83318c12b2e0c8841323bd26463e9896b0ec21d944d34833906607a45654833a6fa26444d68c5f18b60d8462c883318ca1e84ac6893312462d7430d8b450cce172442287550ed212a462e4b5d8cca2d162c48aca90670d8462c89ad18be316c31f87a726fe203433285c918ba21144fd875510661e7449b49919322318a4cbc1212bb219a442245bd8952179431885bc92732d144cb893922052d1684c90bd058242225a1c7772c7d2d064129050967300541b44b31812e39ea575c7f115d52c6e12b824b20f52bf631481a695d71fb48c44ad9804a0664a9844e1892e1382561c74326f12ab60ea92be92d71dd4b1f48e9837a51c20bac46f0dc60f44478896a82c705d40b185d8907b05b401e828701c254f2416c69f05be50722a7c80d0c7e3b8441c883d25a911ae406864d0316074c3d385c50b92172c422854f23850716416846b16361144416846b163627145a181c5090612141f283d3064e2b0c57e8aeb043a2b6455695d5089223a44af95231e4e1d545a28323063e030414c8b39277627145a1884f2af62d0256cc82d08d6498c58d41c588d62c6c56c89c5168611ac58d8f27109e2d12082c197038a50140948105034e02949dd4b27889e2c360e88482938b11ac58d88a7105b27145a0864115d611ac58d89c5168207ac2358b1b138a2d044168b3127ce2b0c0ef8aad161a111c5fb91c7233219942428b43164e589404b87810dbe3b8a598c9c5168211ac58d81df155a2c345fb8189105a115457e8b31238e553c5a18ac316ba38ce3e7919a966311ac58d89c515b307ac5a04935938a2d04416863f272d20b64169637168920b656c89c516822c342358b1b1016109c9078b4303be2ab4329818903d619041b0937d26fe19945938b3116721574397863909fe49544928935127e20b471b87eb0ef638ca92ac4ff096e15040608aeaa41f27145a0846b1cde2c6a54bc1d1241e4f3a083c45703ae04ec9f081c924aa172408349c5938a2a5cb1c8b43109e562c5a24a97961a11ac58d8a97076e0f941f483d315862d0c57e884f0f9e2d14b028aad0312466c5754a97938a562c5a28633109e2a5c9878b42952f2a5c2358b1b161a27142e495091cea2d0c4278b452c0a48d49548aad16722bac9bb8b30aa13171c54b8655161a11ac58d89c5164e181448d8aeb08ae2ab44c385632c754a3663f87732391198640584272a1116f64a9865888d758dc2358b4110a62d122ddc5bd0a8d11ae3308aad0ca611ac0c49637168a202c4288b430bf616ec92d87550ed22cc45758b390c72030427f8c8b1d472284452893f125216e42a340bf8aea02fa235cb0d2c6a2d1423588190cc22ab42fd87d32afe04845758afd0272496c3b48b311672030427f8e810aba315a308c653124e24b443088a90c21198695a8b432c6e58f2235c851168507660ec85fd028e1f7c22f82051d46567c23586230cc217642a5928cac7b21445a250578c82415a95ac6410bf6415e0e98662934f47343fe4809887a11dc3c3960c8b771f4c4e291c92afe58fc981962d168a2c3430d8435084a2024b1e85fb238e55ec05f857d25e62ce459883b709fe18e423b89070b76074c5564809a6062714b1f87d3064e1e144048aeb065a0cac5618ad907c21d1c40292450b8e415a404c9c52c7e0c9c3c2872d0f161f4c8e48b452afe2c3421293031012186c57e963d0bf649c42be84750ffa4bcc5938b310f3a18e441683ef07da269c54b962500a24ad2b1fc85f102a4c0ab1ec853168158ee2b28b390b4e2cc2b1cc9c513253b9609d812307de3b92a53c64d294d58de40689c52ae14d369a6884cac6b27144099570ac6717ec3e987fcac631d1434744db8bca12dc2b184db0cb158be3df86a70ffd58b63e9884aac572864307562990aa4c0c65a56278d9e492aa3dc5930b2a187c310947aac4b2a5cb11cac300da2c9ab10c6ab096151063889440ac3f144c2698498ac3b17f4333561b91ca10c2b0cc063046925de3c980ff12ed585e09f86010fc1412e38882a4a06f1d342974fa9843a3ea2672d4e519c7293c53f885114f933366728ccd19c621446654ccd90a6213c6664ce599ce339442a8cce98233044607884f18253edeb0b904b206e3edab0bd61706120c6c81556179f5a0c0c7d45615896e049ab09c0190026024ab08c16d28294fee00c8013011d4f5e9eb93fb05c20b2c7915007a27e42dc11e90e889df13bc01b803b202d13be8038039216d05de0bb84ef012d06061c68180840f08fc103560f8c52072a9c1c3bb27055836060960b827206d2b04c76924ee4d2ab03c0450a59581622b8f26ac07073c8e156018316072a75dc50f0b32125ca838e7e97ef07c45fb492f818211040d98ebb125d57fe0f0942cabfb1e4c488411381fe044a284c5090ab557eeaf984ff2aed57e64278a2aabef0a5c1478057047157d622e81971d5e46ac2eb91eb0395060691c889d287e19cc1ad4107830205f4029803d020d49be9378144abe7062409c8445036d57c632585030ada566a03cc1e100f157be025802900e557b61438171011d428602980910026035a250d0a109414bee40c92faabd70744af4c18b29e3191ca78529798c24a5c63155e78316) (q (ReplayFast.packedGroup 6 0x23ac4038adf019631f40c492bb0f99057e5b181d91cce30041d6815f196220cc54b8c0597821124aea88eb100e0c94af98c791032548c06584511dc61da406c8fc6864b02ec0608adb194a1da45ff925d0c4a320a0afc1d91802213c6318a9717860c9423c84511d7251b40af4325909e318c0ec8b631cce2a5c5e18449115e41b44278c6303b22d8c7338c01152e2f0c22488af28da40c20afc1d916c6399c224884f115e0edc63d815f0eaa1da465380c12be6228c45288e712be0e4c19283ff205d057e4278c7b02be18cc5b181c903b2399c60083b7034a1a9c3c4855d130e1f361f3932e834b0eb4922870b108a54943e68ca7180a030447588072be5057e5b181d91cce22bc1db867b11021d943ee86cd2c56186c31086291032115c0d28c7b17860434927932f02de057c2ec4eb9909e2b7445781d918023ae4119945928b619ec34195a30ea61e1275cc8af20693666119945b0fba47220e4ca171436213c50c41c78392071c2eb862927153216119945904621a1c00891b8977b4cb46554bb98ae232125b1c1d918022d8c23193df07ed2d8e45781d91802002432086650aba23bc2ed919927be26b41d6937d24ca4dfc04b93cf17722d8c6378c6918d64ac475d4bb9875a2ee46568c91177e1f3c5de4bb9812e0eb42c78eb90f9e2ee45b48bbd169d2ee63e783ad026e4ac45dc8ad30f9e0eb45dec6df1b312ee65dc8bbd0dbe137a75ccb71192a327c0368eba9b33025c1d681391d722db4b118ca31b32137a75cca870b1e01b426f8ebb19312f2e08681a0915f22bc5e581eb00112f2e45781d91802118c0f283f6915f22bc75c8bcb101a3f040049641143255c27e0c47b1e4d3ae6b24800903c62dc44278b6e97972dccb238bca9ccf31cc638884f18e92f2e0f18008915f053460081d907ee4cd44578c0103b205341fb847b1e4e213c0d881d1178922be0a68c0103b20fdc23f847b257e4bb20ecc3d3115e002442a81d918020f5cb1e83ad255a4bac04b880d24fa3b841a8839f06f2542444848afac8607660ec83d3001105664578158876b186c90441d983b25924b2341d98fbe265c2318c01075a1954419832d03b20e7c22f92d925d60ed41a895790c3655ec06c94891f822f2c7ec43b583b2117c96c92eb18020eb432a8833065a1f7c4208769076a0304acf80d927be07761d6864124e2025c9448e6683b330041d6865510660cb423195370ed2076496c844125d607721dacca910a2329a0eec0d906a252247eb41d98fbe211c30d92710c5254dc3b483ad0caa20cc196812108c6051c0ee81cb06a20764850942b076a0dac75c8439159d4b665e18851178930061f6964d18024b641f2800910a2595296cd6512c993006b26863f25b2300440685c91092197c3b88838ac9b593c406964d142e55c2b26d2d92c9e4bfc1f2964d0011593e1f69653196232cc428964eaca70fb4b2996472c9d594e429964f87ca002296cc3e507da593c1ea80092ca2214496c84612ca659569758adeaca71904770837b27814b6642890570b924bac4db92d915bd59469758adcac9f0fb4b22c0092c925914b23564dac92591cb25c8552c851f0e322880d0f85592642988511961591e659885519694aae30d9302991b32342b192aa991b324c2b08c8c8cb318c432c46098c1212a2b22d6412c872864ac5564190aa58f650b958a927b012c26a807312da1ba2370c69709a2126449e86e0ac7706fc05195c389860362609cc131816214c60755a98d8a0934027830d1f9501c6025802f0d3a134c038961e8303092c0c0496192c2493242ec03910b951ae07f8180a4871cb4788416580aa0594047501d81fe51aa788d5a91e2e3c441658f1e97ef407481482cb204519ce35184d504b62fdc45888b5248625243d186730dcd40fe81f82dd2b8540fe81f82c320cd58e63628fcaa99300fca64563780824caab1ac7c10ffd58966a08d7f10a635ea599c853166557f6afe901d05b640eaafec2c9058a408aaebc377034156be09685b0ab5356a481f82c920cd56a617082cd2075567e423847906a155b6ab6959f05aa0afc81d559f9e2e0af4788556da0723c4c1649044aad324f4374554f8d121d4aa98c59f007225da9cac59f007257f2823c5ff0fae0f8499e4145a72a0512102c2050c52411aa84c6a929db220438554d58c424c0a943c603250d4a163e99284a8e31f4cb1f87fca7cf08741324de79c1e38341c68de6a72f38444158e16a713203c2e1464f8c9e4b4c9c48860a72b24cc49184a8a6f31f4c757535f8bea1f049af52b9a72a4ae2384c70924a94dde3e9900283ab04ec0ea94eca63307bcb0e52d585b23b6a3c3c4770f0e47ba964c49722993b960e68ee4a40f04b4903476ba59219822dbc3e90bfe1f4c94e88050f7e1ebc2db876aa57f07ac24252a983d626b203fc5cb20ad01e603c807f29a949562ff84f8a42f192cad78532a41f1934aeb52018d2e55a28c4c1971032117420f435b801600141c6835b0ce60892841c1cd23853f2e90b82229dc708cca2d956c9c6f58fc3c14cc18aca4cca068c8a51252228c32984b7018203442a34c5d8f4a0bac004417584be05d25e4d1f30e3e101415a4bc78f76479243cc68906d110de62e8437179e10e45e34437886e10f45e44071922a21e40384c61a40202da62fc4d52845268624b8d38827b) (ReplayFast.packedGroup 6 0x49440f9649001201d4997815f064a04cc0e48c79088e06240db88a312b6225c473951b18f2111c99781331962057c63887cf078657541cc8397075a086c1a9890f277e019c086829507061b6c3ce949683930494b24800902be54520d2c1252c9200244278add034a032c63d41a5824a5924004881f109e2b741a7807503924cbc31983ef1786318c4c3855d034a32542b18565194e56ac64f41a5903e01d409296490392213c56e8c630c664cbc1f78bc3130e127c1d6855d00120d3ca928ca70ac2327c30686fb1cce10b41df878b0dde069237dc4552a6e1d9499c460d8df62162216c3ad18c6111c997815f1cce516c1df821d249240b4086842d0ed9127e2ae8009069e21b464a870701162674306878d0ec21ac43a9849f0eda03ea436c5630aca329c9d98c9e87df00240af845707de121e0e8848687df0d3c56e412580ea0494429800907de21b4484899108ae1ddcb16499193ca2d0a484c0090fa6057c40285f50eda4e3c1a78aa090db0fbc0928853001201d4484886d10a6002422a962d035a1f4c0af8e7506960d3c3bb8769075a025c9588805291203642fa876d1cc524261f7812510a6002403a8909086a58b41a78a87035a1f4c0af8e7506960d3c3b48777075a516c04b92b101b252247388e69049a3992484c3ef024a214c00488a700ea24244c89467069e2b3a4c8c075024a0fbc484813310a600244c887d302be39d24c8c8a3112e17a41a5834f075a4ac40ad83bf15992426429800910db0d3c54343ef90da1f041f748d1803a008c0a594f887df01d409288530012057c1f7486d824a214c004815f00ea1f4c33583ef8eda1222092c15f024a1ffc38283ad02be049494e85ff0ffe1f4c335807516de20cc50b963f0ed21be44b587770dda1dbc65283ef065a002499c8c7128b60efc10e90e3104643921f7cb6f19260eb40368cab07de13a42978c9d191a4b221f7cec110463afa092cadb024a1a0c33d807516de20cc3e9881f02be0fbc0048e750dda1d9464993032afe576463c842510da0eb41a68785119f1e2c2c0875290db057c1e2832d00da44bc314861b034e03ac07286139d9e3aac18a8e6887df01d43e0846307671db40af9268827f438412a90d0824b285c3df924523da4c0a083cb1b1d3d01d603a83ef142e264a03ac3ef1066285c0af8cb12c9200240838bc1064a01d40928c79024211448d58c710ed2112406c8fe307824f941d6412580ea0fbc419815f142e5924004810717820c9465884470c260494638813f0fbe0ecca9b88470da61da492280d91fc61fc43f68ff70d523fea092d649024a0022309c3ef2c92002422a8c71024b078cb24800907de057c50b8107178232c441983252be6228c47395d529860eb203ac3ef1066207c0af8a172c9200240838bc1064a32c40f6861308aa11446388c792be6228445186eb11ce57541d689e900ea04340928bbc8ff707b4934461383da54ca2edc4492c1910b62b18561192a10b464f43ef90a6542c004432380da4aca0afc15f07d200241f783230bf6300462b808320ae0d440eec3ad0caa20cc196857501b20774a448aa08727434c7ea830d22050c8e0af83d91416057c191860307d200241c98b7310a62dba1c9cc01075a0c8c309815f14160fa400487fb0bea17fc2ed85c7076e21b44298c71192632ac0368637026e10f410e832d02b6224c44c889711c6230c484839327ce11dc1a981ff104a0e1408691ce90db32cc63a8c97195e18bc40e855d0ac6159465492591941184e0af8a0b0c250c8e505815f180216ec1918613906631944298c048b77516ca6a80608647282c0af87d318020eb41db8c85086a264444d957f08ba00243aa832d0ed20c8c4298c75178a32a410e80c111a25832191cc711782329410e8139064a0c8c46988cf100e21b447381b70732184c2dd499182be0fa4505815f18020eb4004832d191e214c63a821d19321da465487650ec2286c3e991cd13221ff43818777192e158c86b4c99941600244298a1b02be3264b144c8f875a00241968a1718e208746479303193351c430d862906f606a2647c009196631e42128a170fa61d843b291cd0ffa1ddc8694c859416057c1f48009190a214c6474c858fa6211c40a962d14363212647c7d3108e2054b168a17190b217c77487bf0ff930161f480088c1318c43044b63991a323c2b28c989417480c0af4a09808a12b2457c36124e21f3631d876c83b30744242415f82be2d8c60083ad1962076463887cd106608746028a970f99057e3e68b6303b230041d683b702be28240e4960526a2282c94b415fab1630041d68e33109e1f345b188af03b2399c75c8c7d02be2f1422b8c65190a4f4a0afce33109e30040ec88af0f9a2d8c7338eb918fa4a5c0c4815f18020eb40ec8b631cce1f9c1db919a9d730eb440c926308a23b8c6328bc5043a11248184e338f9a2d8c45781d918020eb4639958b152e4a5c5e1821d089238cc40c84511dc640c2719c3b70f9a07646398b63115e31ec1f3932f1796493a50cc23328b61b5442547cd96c659120afcb632c8a057c0ec87cd1412562a3e6c1d916c6057cb029297180236649a888af075a0edc3e68a0b93ca282c50c8c83831238ca3e6c3ad043a193447a8c7f23921dbc81a415f96c6076460083ad1cce4a5c10e815f196a2a5c5e284492baa)))) (q (q (ReplayFast.packedGroup 6 0x24fc95a8ad3296629fa56dc0d723852b4e49f92b50fa610940a68ad515a6297a56ac48f092217fc38193691cea13dc1f694aa95a7123c4e381cf29a629a424b906094e713242b1855d296a4da45314a6f8b064da249fca6f10a624fc4fa85fb010626ca49fca6f10a61324539893f0aba4da452f855f159d24fe5378853099229cc8f788a5125222840c4880b127e2b3e53494d3138d24fe32884ff0c7224fc2dc854114eb03045134a73a3de22840c4880b0ca217ec0418a7509fe050c5394a7594b62702539c5af038929be53791ef01b625345399203099229fc2f48a6d8cb229b4a6989ca8cb3158432c4a738bf6020c538d203139529be90189f894b717ec92d4a4b8b0e4da251fc3b71ce928c622f8021003a051c8e580d72c012896320819125b928063eb8ada9387204c4ec44c98992292c4e18a7110aa214c56a8a7293874bac4e149f38afa4db24ecc19725b9132626489d926a229d24eccad314e627644278a7093b313243f4c1eb099913265128a7515a629cc4278a710992077c4f944c9944a29d45698a73091e53a453787a10d1a1a043e5864103d61fa451881390ca61f3c0118369002e1a1c00e93df13b246641e18a5b099204341d783e514021c2c04a86df00da3bc2512cad314e61fa451887cf147e2b3c538939113b20f0c0ef89f3144a06248cd8a012aa2270a567c7e9146228fc5698a732c0a27cc51292cb1146239caea8a0106960f9456784888fd31fa49288a748fd31fa45388ad3109e29ca3f4c4550fd12b6e2fd94f895ab480c53a4ad395aa2b4a56bd03f17ed2b561f48ad5039227ca56ace6f14e24d7c53781890fa62b5451884452a1628c409c81ad11a217fc9b98a6529a6270a56ac3e908aa120c0f389c295a7229c51f4acf836207444f94acd8aba52c45324aa18c4217623afc71f12e91d767948f49058e3df2338c75d0ce21d7a203c747080d2a1e34a84d510b9286e240848901be06f4aa94a1786f21ff250ace8510463a1a505c7050f09281e1f294dc92c707e4363896293d31d343c449b79d1e091c83d428d851a4d9414b4991847e44da484c7b327110f863eb83e103e122be3eb870507c220123f4c1eb2bc91f360e794d8899b190460c449f83c256f21dac3ed052907c62fd84cc82bf04ec841407580ea4bac0af41dd88be54da0afc15f0012127c0ee8add10a22b7a0afc075076a057c3b487cd03e227a21dac46300ea0ed40f981f1115e2b4a1dac07506c24bac569415f936e264403a81df093e057c5e28aa103e615fc9329595135a2eec30d85c9177e21143d094b882bf131c1da807503be057c48485fd03e253d4aca925b038a2b543f4849701b252247f24909936e01d40f58653096e26442f5849f00ea26b49be890915be2a1c0e28ad50266163c31a87a100ee56343f39314936f01d49758ad68f9b118c3e6499183ba242456e47cd8ed21f32484d2eb00e921b62e488ee906717e447747e9941206bc0bc43b59212127c03a834b075a1fa44d6836126fa20cc3f887ed07820ed427e89e918ea31bc6348c6b132231b21dac90906960eb43f48833078201d43bc87692c3a19941da8a0690670d3c0ee8adc8fe70624afd47e980ea1954484883306960eb423181dd03e21db4983877909fa1fa463983bf16e11fa63f987e909fa548c03a81df08c60774457886d0ca61f3450389b702720f0c0608b6916ca57cc25b88a310c22a1c2c781f3135a2db2503c07508c622bc3f687f118d231b456681f30afe49944d68c6b0c5a01dc63747cd80ea55ec3e689e9aaf615d430d86670b9221124dbcc6d07862daa4c8c63900ed242603a81eb02be1222436cbc3176a2d3a3e3c63f1759127e03a92eb093d07763e3800900ea17ec82b80750bf6020c62b93df02be1f4c40287810e0a077242cc1bd01b120069c987fb9b524ca203bc5df092e157c25b80768f8f39bc03a46ffa06a096480d466b8faa1bb4402460d8f1a4d0c3c5448783ce12220d2d4a5070101d60d284870b3218243b68075001249440af848924d20d2c1d68d99159a18340d28009090e1664304876d02be122403a8a07252e3b449aa460d843a2a1c1df902c8c1301d40d2800902be1fec24fc9b72b1506960d280752c96480c03a43b38ac24dca03ac1a5090e01d41d980092c8e182424f8ade8c131f4c0af8e75192e286c3ff880112d658fc3828b4316e61da41d683c5195231941968608893f01d424383b30012591c0af8a1b093e1fdc98746098ac644d224fc075034a121c1d980092c8e182463e849f18c918263e98a1b236e55fa24fc3b30012057c3e9839516e620142e3879d1cea325c50d862f0f5e1efc77496290c4a18a497b8ca90ac64b5c9998987021a253c5e286eb039e497c978849719410ece56f84630b320ecc0af87fb15bd121e03a8487195e127c2d78cb4893f01d42438caf034a2154004849f2bd62f1224fc1b110aa00240af8489069e2b7a243c1a502be203424393450f8e32b450a8855001258145df864d036220e49468488890f06940af87d326121d543dd866b10024a7450a8b6d0bfe324437f923519362d8c3048ca2885b4e1c49343ef925a22a46454325805e48020d2c0752c7a32ca092c7610e5501d609281a52c92002403a834f15b5072622b8b0c80eb04940d2815f00ea2f04b24800908ae121a03ac1a51066) (q (ReplayFast.packedGroup 6 0x1c2caeb8017003a024444889b482f719040f5889e82871f1c49a8a7f10160fbc4ee817b031208dc1fc84c90ca2526495d88a1114a22a447b89290cc229a427f81430c7229dc30a94eb138e16e42f981e7069e297c2af84a9125e1502330c9e100ea198451347c782f608dc49a83ef031206b41fc84c90d16008400e925127d20adc06e80750f8e27745198a270f9e0f0c060829b23363f341f28a02926b0fbc0bd81ad07f213243458021003a179c0d8893527d20ad403a89b301ba26c44e749b3846e0fe4345802109924fa415a8189035a007479392cd086a037495d80db129a196451189b181820a6c7d54935926a05ec2f384c9109e28dc96580db129a29b249ac17b036206b411b84c90d161a3401086870d020074427845501ba5204223959887df542c11b417b87de08dc0bd89b291db0f4ca8d417ba5d627d40bd8601909e27e20bdc34f07f21a2c0108687003a207c92893e929ba05ec11c82b713ce279414d860107ca278a300c21d065243321f7c2370767008400e81d103560d3c06b8457280906ae0e881aa82f7005c0118021003a05eca598a36846f08dc1d988550c020ecc1f78237027623b431d89dd126a123c2c387df239627d4201806719c613d48e4864d101a1dbc41c493587de23b431d89c691db18049d383ee8c030ecc1f782370c0223b4a078e89138d23b631d89dd138e161c1fc848f0922214453f94b313ea564c20185c925bd18eea47848f002e124400e85f913b6160c4e946018766215411b45e18c02527a1d9c13b046e18ec26483ef14fa23b44ef85e114f2123c24994e50c9a2034a59927325ba27dc5358185087604cc1d948ed9d12272231dc8ed07dd17862f08a7d0c7649c22f0c5e1091e4a7a2f0c48f0926277c2f494e50c8a49cc5358659296625344fb80db23dd0fbe11b813b09920fbc4df92eb27be284451789f3136227244e089b30abe13fc2f684930c82164c406862b030a0fe4247843b23de132c450810d123e1baca4589350c6a125c2f04a2f939221444e54a11804200740e990570b962b6a502c74b00e926fe1f792eb137d27fe2c09036925f1a2c01082b7144e0c54184903887df08dc09d83ef13fe2154a598ce287df08dc09d84c9125e132409d823710aa271c6718a5f13ea531c25b8a6909fe157c53a89f509920fbc2a0492f94fa27dc4e48a6129ca06242b194c714d613fc318892f145127fe5028a7c846f08dc4de49d3811e13ca11bca5d027628442648a51046e27b44e98a4729ca12dc2f394c7101a292432c894d01b6248c96592d32b9e28ba4e9c23713da4ffc4e994e5298e29243188561146108de4ff8a510d0e00745278a4727fe161c4e983cb29ca531c9708a49145e08dc1fb8a1f0ac2437a527d4e50d021a1c263870b13fe294436f848f003a531c9708a2f046e287c10e83c121f24384a4991a707ed284609d8a510992123c4de8a5713a629cc52785e7133a291c2b194e5298e29243188a11298e2924406848f133a291c25b834d07f2248c96994e70eaa55e434580210d0e007450f82b704720c6c1848315219929ee060934894e7162498c4a57937a04ec2648a5714bb4bac5274a57891e2674523856329a629243188a0513da28c64c38a1e940b52cca7249e18c96123c2498da693b7123c24885f90b0646ea4dcc45f0666051cb07497b8bfe0fc499e460b81ae072a29fc355144506de5258a5c827706dc1f481b70a7e25ec09d89b10992008400e860b1366115c0e880d72809182e4e387d30bd239d44dc89bf2a3e030425b85630c1514fe0db81e707d249a20dbc1b7137a534c901897b036e293c52486310992292c52385630276274c3288a571016276c4f681892602253406d853f25761d5421a962c93b706dc52b897b149e292431884c91496291c2b183f90d160084343801d2396073c50f82b70472276c396872f2ace00224edca49096e123c2d79493133640f4187903293af253432c49d59ff23f444ea8fc908f20bdc7ec49d59fbe3f9c1c68fc8926701d41dad4c127ad04eea85813b036e26f209dc97b036e1324a6d89d5149e158c247813b14ae1ee4526862f0c9a0784a698a49292613fc1da891d1266146c92f926f0e5a1e7495b43b592460ed4254413b8276534c52449d59d12291a09dc4ff149e1584247929f149a538c09d8e8913da298c523497b836e39bc4bd49cd8abe298a4bdc18713790ed63aa9308836f276c2fd89e1139a0ed42648a05036e23463e988d0836f062421d8a010262296c53789d713aa273c27f84b70abe03042a0897b036d28169ef89db93c227344ed83b50992123c4ee8a0509fe28c453f89c71d12297c2af8a63253e29da531c6390b1e125c2ef930d123a24cc28d88230b4128c61fc8a30940b276c56749e193b60ed477292b513b927364ed89f5076a4f7c4e649db940a276c42983f913c227e4518c60308c6164c24887d3293e564a4f0ca0513b6214c21d818914e627849b9813129c5278624885930c06527c3e9846307f2123cac9929f14f5276e42983b5140a2734264848f13c229cc3dc89db0bba1f4c4068355139d281642983b52966278449fc13b29c50ed656988530d0e24fc0a68463003a1f4ca598a73146208e451b8137077616bca70862f0966019c56a8a63103a272c5028705069a0ed2569c93f256a2b4c2d78a7695a7) (ReplayFast.packedGroup 6 0x44242ec1eb16f51f1e350953080ef18d403b4125902e04920ecc44f03b11ee63ef89968f231a74b0f476b81d657b2340c021124119e60f394fe82ef0a2c0bb46618d42217231dc03f2bb9185613b946e8c1718fc9bf44c989261322286c0ab0a19180605594908bcb52b400b45bda95e005a2dcc8192b6916b619e95188a831c94ab244cb8bde132a25dc61b097514fe0e780f889b7066c985406b8c6a01aa264d3d1002d122e0e781a087eb0a3c0b8829087df1f54367839487c3111c3b5435589420a8617a8074846f192c323923683df027c63040b381662e8c41640b38066145c05941c7a15a1fac85941b38366071c84e82492189071e121823d22a106ce87d90d704aa41f20a1c1430366302412f825d1d4906ce0a18e9d21a209848704143828606cc12382491d9506ce0a18eb5049e44da0a1c245049a092c75e413f827e050caed8245049a427a09fc1b3027e094412c90d8836741e483b825f20fd050e11e8243132104ee4a5890282230bf438983ff0541032e30385d7244d02f622780cd274501a606084410365008e10591dc802f02f401180cb00d2272c00b884f0222008c06589c6817b02f403480170fc6338c088c237004502f603480170fc6539203fc2bf222101a6a4d80238276008c52092eb1375008e09d80231472215400b4023827626ec09d807f148201a400b81b1069e04ec03f8a410992534c51e8561002e04ec03f8a410bce01a40d684c90d161a3401180210d0e00744278a4501ba287415b8f2724a2203406083551f5610d44218a2d06d208e47d682fd13a901fe975811080d3005c09d807f017a290403486412bce071c51c880d0285071e034813b017a01fc0ef8a4080ff01a403f814583a2498a03fc07f017a526c00b87e319c501fe034807f028906de2eb9002828b01a422e95808287214452240bd817a01a2087c5ab06fa16b205ec0170fc604ec264848f0926164c2488021003a215405e8a3929ca065ca778813138611748018849149219142e485d70eaa158430381cb01ae037c24580e709e502f600b884f027602f4b028a44817b113c0cb8021003a498c80181db0bae182a034c01700d227d409d89eb0c0227d49a8885513d901a609d89eb00d2526c4fc406980d227b4428801680d304ec3f489ea802f043c09d8017017a27aa00bc017046e050c0348017027639bc51c4143802e01a409d84c902862804a508131028a274452d8a6f07c228f451d8a1d13fa12dc2af85ed01820f140368c66828b04840a1c0170276050c11b8a2c8287050c09d80bd1439050e00e86870472008408780dd087e118c03480170bf604ec264868d0046030405e836908c23f747e3838d043a3f8c4fe83f511a102f611b8017821e005c034813b099229040a1845b144e27d45198139018220643e980bd14d213fc740855d0abe4da452f4143802e04ec520937900d1043e00b80690276043c95a8a40821f4ddc034401780d2050c0a281b703de4ddc09d84c9002e007449f89d1021e28e422b81db2c5a54cc0e393a907be0fc442d89fd143a292c1a78a3b012a3a62087c10f149628ea087c5610b7a1d54984810e83df04ec9bb8a3c836f05140a18069027606dc0f784c9027601a40a18145036e4a541f744d984be096474543ef949628f451d85e50cb2253449194e7018228720dbca4b14ca04ec264875507de06dc4f885bd13dd06de52581b714b2179453284c90fa6206429f41b79496299426485af09b2248c4a68659266617940db44d98eaa292c25495b31441122e5238a4d0952254c99943ef947a28ec1d9c5e50952248c4eb41458286051403441efa52a27aa0eac5ff09ed051609d89c11376229c264813b137626f40a28561091e1ee44e28b570f3a4e8496b414f90a626f20a2c8531395050e05e94d3022304ec4dd410f90a62912034c5b900d102f640c84930b26064499d406980d229ac4e4813b148613240878a7d1d1229842af80bd155a27da05ec9c903de132409d8a43145202f4010801d035a03742c48fb4821f132409d8a43139201a451480bd14d6123c010801d159a2ab406e929f03c229e47d98497021e298205ec0bb018207544fb406994d6132409d8a431392561453e806914c202f40f38110817b277c09d8a43017a0446a4d94e4817b13242b0813b148602f4087c9f713921324010801d1452037406085871f6902f62278eef274602ec0a18755244d01a60348a7929ee12dc535958514fa15844ef85e9039e19644fb894d0266036c4918999018228a2034c4b714d6561453e85610c62277c2f484ff135e1944245858f092e05140e792ef0cb2136c4fb8111021e25344a7895100d2053c06d8923123e1bac48c8861133212a428d925f09b21e4436080bd0e1e1a6c33c4145828a526c5404145ab0a29f4535881f17960514a7287552a4508de40c8a248287526c540863326022534491939914d6192c40c89d88277050c11b813b07de0ecc4fb43ef828604ec11b83ef2a16277a1f7c13b02860fbc53e84c90bd2150451a92cb01b6253432c8a6b0b73534c4e44541828604ec2648237035a008400e84551452037422380c11f62079c4e443ef828604ec97589c882f70f4c2404143846e04ec1f781430c8207ac33185c90cca05ec3bc8afd108905ee00e868703d605ec22a82390d0218ec975848907ca))) (q (ReplayFast.packedGroup 6 0x3674016893f057202dc6fd8253040222ac45a88ad2472252446b81351c0600047048547066a37941838dff0c2a381434c84d7287500066ce81351c0600b41298201115a235c45a8949116624c443b893f0572364c2c684ab1c0a135c00086e910aa0cea255c6c90eda0c9c2b441359b3a0c9c2b384ab1c0a1dd46ce83270ace12ac09a45679b3a094c193893f03fe0bbc4418771026b38146ce85671c1100166ce8731026a1b0470284ab0009220e49f82b903fe36dc1778771283e3822255c93f03fe12ac17740058e6236740168df704a608044598877110624fc15c8db700e6001405746c3a8563822360cdf7026a159c3ba8e088ad324fc0ff82ee8acf00b41298201115a235c4559239127e0ae405b8dfb0a8e379413b86cf066a0c249258dca8a8f0c0cadc41358c2e171432f400184a600b434c84d708561b94374856700e600042b486bf0d861b042f784ff026a218449385468e631cc46ce44ab8b22131c26a8e010a4a12aa35ac6210b2a164430b86e50dc60c1426384d50fc6382c70086b519121f2c29288388e6300b44ee8e0504b6080445a886b11d2381c34f893f0572185c2e2865f0ef238243988dfc93bb185c2e287810cbd080649f82b904012766364876c9377164c2cb8057004a188c30f808f01c202b23b5c76b1ba926661cf945493231dcc422493f9bfa01d416d8db691d3185c2e29358917f05c46ea476d8b2a164c3539340816f02dc3adcdf71bfa0b3c0ff867385d601d205bcdfd016e37942ca85930eb6382436989351b3a1db438c868f0d4e1abc3588e051c1638043f788250ce51db66fe81ff117e24fa3adc7550d471884ac3442b809601ca1bac4d5187d0d6e1778074840f1fc423a83d0816f08fc2c88207116621dc05b86a50d461a647008e0b1c0a13a46db8d9d00660134039806f098e054ca088dd0816f36dc10388b111e208fc6fe835b1c1602dc1c484710fda0f3a05bc23f040e22cc4559239113a22c43ad8e01007637f40ff85970b2a220c16d80b71bf20da41fc88e506e90d6e0ff823f040e22ac91c889d1166220c3ad8e01007637f416d80b706b637e21bac47108550d6e311861706ea06a205bc4a31ba20d6c05b85150a32380c70386230b22185c0d381230efe0bac6fb846f0ed9128e311861709451d6e45a8949116621dc441823f03fe16446db80330eb637f416d88e91b3a013403984c7095a143c05c48e98b2213a470286c5132223a426386e491d3187c2c8861711d126462c884e7095a149449fc2f300e91d6e02080451b3a3744026875a91d34c442564207840e08fc34f86991c0e38146db942905a21df46fb4207840e00cc6db48bf85ba0b0c703475b848200b40a99461040d196e32185308c131b1ca1c85f791821d6a261c53b287222fc44380c2894f0af47c542d385a6129c7a282cb1ebd129e17082cd22050b4e7b4910b0592451215dc2bb05a20b6415f909285770b4c79982bb1ea90b4e16082d31e450ed61be83b48373146471f417f8a2e390a092c1bd01ca2754253950511d211f42618bfb0a9217dc4ec8461103255fc2e787dd02fe06e4069862b014a276c2b8865b0c9a08e43f18ccd0cb619344e0864b03ea24fc3bf81252c1226641a08213076a18220bfc1bd08fa276407284c317f61184abf85cf0bae172440c85f711d21524253950500ba014c4c881f50322276c315864b0c9a067c0bf8571127e0fac3f18ccd138226664dd8b1d10a234546278d6d1332087436f90f8932306f423e89d901ca130c5fd84612afe173c474865b032226424edc5912a59276607281bd09862fecabc81bd08fa039447484c30aea07d4310854b293e05ac97c49d5803a008406945f791d2130c2a581bd01ca2fec2ae84a708fa02ec4ed88452afe472423085750c4207d41f1949f0bee275458f8b4713b2253406d8c8b290d276e47484c30a9206f4072855d08fa02ec2e787d325461f7c41f81910c56196c326864713aa2c7c5a389d9129a036cadd88531a2d276642993331b1d275e2ef8bf893ab2f844e9cbef10a62fca4e8c0a5280d271669b8d3903622f724d9c565168d25be6b788531ad5210e32593108993174c4218552898703940de84a72a0a11f447489c503ea048c264861b0c4a21044b784c2899313244d983eb06a21da44228783139f1f743ec84069367048c3b488450b92175c2e989b30c32154a4e2d31f11d1270e24b8d8e936754140bf896f2aa5129e474931f037a039423e8777136618643128535094e07d24e0c1b110aa213c5f149bf9af626ee6be88511a7d26ce0de847d01ca07d43c084c90eee5414474855300be26cc09191f0936723a43bb878124f126c63258530935f34ec24b8d509333266424b931f1b19266698f8d6c932f350469f884f1a85264602d805f23ae24ac2a4865e92df006401091f086c70d8c1d84535aaf2118210fc21f0a6a25ba151c713061e30ec29a82a292a7104ca5f493f8a46191c256493584e2510a497cf8d217e0b7c8c549219eda3d8a0cbc197267d247e52a8af0920723dc5138903145257e44818a2911ee289c48f8855143d247eb028919802e17942bb84930922008400e80d30ed2156a481c0172bc6005c2f2857711ee289c24984910042007451587690ab658b4069845710a6287a47bd31f002d234626a849a913f10dc5ae4111857a) (q (ReplayFast.packedGroup 6 0x34ba30aceb7049e450a0dcc25b20f505fe0bf81b91c8d164e16c8e388ad3392472687ef1c550bbe18182ee8acf0b9c03a44e99056392a273c61f0b22185c8e2920d09ca14c2255c5950b261c7c359868e88cf00648d2417f8a2a05fa1d6c39f28b10e46135822685df09141c686c70441085610b80748403085403a41cb9056368a01dc2fd287900de0b38dd88013245444280b8800300046ed86230c2e512c177803b006e37dc6fd839100120914a298de48013188c30b81a9006e37dc6fe8db705aa00ec1778dfb075a0bc41c889d91c120bbc0008ddb007600fc00486230c2e048c0d381e70402072c6e58de506362ada1c8cdfb05de00046ed8009006e37dc2e785c51c0a097c183837d0722382a1d6c0371bee00046ed9465075a097c70242ef8076002401b8df71bfa36dc16a80011bb6188c30b820b07ca09ac14281a91c0a37946fd80011bb6173c2e885c506fa0dc470588031bf20ec43f7838d18e500ee01b8df71bfa36dc16a80011bb600ec05bc20b00e900ee6db8d9d006e37dc00484631bfa0b540008ddb0b9e171405b82f1007637ec12e830706fa382c1778e050723200c3f78dd503ce2b1a177c0371bee097401b8df70ede0bbc7048de50a8e0c0c8fb43758a8e0c0c12391f685df16542c986cf080d02de01b8df70002376c1d68261048e09747028de51bf61ab436783d326620862004c0371bee37f46db82d50002376c05b8011042a00fc10883ad00123674130824708de119c7028de51bf637fc1cf945c816f00dc6fb8dfd1b6e0b540008ddb0c46173c30b85c5016e0c1c1be837106ee37ec0d3846f0012082c17781cb1b3a097455d81e9039e30cc5d781b12889072e311861f0b26165c0e542ef9bf637e401b8df70b9e17446f283b1040709141c68c168403037ca9e41cb80ae009404780df015902de0918306806f00046ed80b7041600ec0008ddb016e0ba47038dfd1b6e188430f86170396382c41d882b006e2b246ea80f11c0614c428b8c44806f00046ed8dfb006e367412582631bca381436786ad0acd072e0008ddb0c46185ca1940b78002376c3118617286600dc0008ddb0b2217342e28e0b060e02dc11d826704f609fc6f28dfb1c0a1a543f781cb238a483427c85251bfa381c6db82e100e9072e70286c51b3a01340008ddb1c0213543738965247208941c683711bf102de0008ddb0086382c6ce85cd0b9e17148fd8377043238046fd86ad1c0a200c27b87ef04c60dd201bc3070002376c01b805304fa03849f78dd4806f00ec6fd80011bb609f431085cf0c2e1714183837d1c1600dca6494650cf61acc70288031bfa20ec70387ef105602dc62840378002376c183837d1c1600ec01f86230c42187c2c985910b2e185c17480ad1bfa20ec70380251056015c01b8de51c0e36dc6fd80011bb6187c2e785d10c2e3804299851906e20ec46fc838d1a1502de12682271bc900ee0008ddb06ee0c1a01bd1c5241a001627385308003173c2e280b71bf624fc15c8001007638140028dd102da00f41bd836d1bf21d6c143883d1376372c6f28243009e080c4559239260a0e241c88dff08f21ff41fb40059baa001401b803b1c0a1a6400080b71bf605c43ad828701d6025c26381cb1bca090c36293af0401072e00080eb016e37ec0b88287012e11fc01d86230b9a17442e289bb008213c42c1945503ea0e7c0e541178d8a577a002c93f03fe00146ea82eb016e37ec000817103fe24fc08b80530076171414393fb012e2ff406b4005816e37ec00080051c16014c01b859100824c84263876b0076381434c8001016e37ec6fb8255040222d417789491bca50ec13a86c2822f038417540058002045c00280df1ba9128e02095c8800b045c49f82b9006e00ec702869910c622cc4898001000a128c700866109a2380c0768dd489470004311861f0b26165c02082ef1bca015c43d4005822e00140004117927e0ae401b803b1c0a1a6443188b51292045c70084a309563792177c03b1c0a000402088b5129224fc0ff859105de12c4263813485df1ac417744ab8076381436282430609128e0008041016e37ec13a8057117e023a09ac69904861b143724117927e0ae401b803b1c0a1a6443188b3122622c44478001016e37ec0ff859f0cc2131c08b828705d500ee01d84a31ba1045e04b814d022d00ee09a80010b2213a470086a5007602dc6fd828b127e0ae40b68097098e13b44318e031166244c24c85151b6d0c1e3118617035104d66ea81ff127e000407582ea800b03ac6ea40018c3e173430b85c51b3a04d41838e030956000435386ab1c0e14ac70084f30a26134c5914001826a367400282411bca1b3c0008df70acf1df419ac77728f5001625583071c06367419a8dcb0096173430f8555000237dc05b8dfb026a0a24002802d04022b0456288b30ac655ca255c93f00020d1c6fb43359b3a04d40008df712d23794120802d040222d443588b312260c1c701893f0572188430f85950b2616443be87771c0e3824395869f0f221ccc99b8e010a1e3aca183c13500021e046fb41359c0a3674016825b040222d44a488b310ee1a640008df7016e37ec09a8e03060e1de47044307816e37ec6ce802d000237dc34c825b040222cc43b88b5129204d470186bf0d6904d626b8073009601346e58de504de492c35e86e48003) (ReplayFast.packedGroup 6 0x458c88883151fc12e6694584a896ff0bd4178821705520aac43d4b73802e15dc51647b78abe1eda5b8d1cd23c92dbe4298cf096db159440e4b6b99b6342c10e8c4496d3337c66d83b319a52d9666b8d07043a31022aac555002d1d063a093d496c714bc5aec74d00e9298631e8a608fab1dec3c083548fa31f543e8840696b30b7c78b4b4f868201d252ec34114b927fe4ff8074961b460485c824321d52b7e906852e874b17641d2961895bb1c1cacb4adb8ed22ad23d9c7b30ab12b5633d86fd2bed2b4e4298b46929f253c32c4acfa44a0aca566c05311612b0e80090610b3e41aa556c8491503205c4c44a7f93c6211253ecfd52476440a53cc45d235529de801845d0bae49fa53ac2f100e927c64f8902e94e729cc828435ba942264a15dc2bb06b529ce23a90448dc31afc3704a6f87b21ffc37686f910be49142e14a6da7e60bb2535d245260529a62ff87fc94cf135c5224a658c4a4c0a530c57d2b35297e11e90b894bb1c1410595f688a7087487a41d783ae114a20ec6250c4e107248bc3f3299a2d0c2444409853610223b5c76b122d2966aec930294af186c312852c8667117c3b5833294a31cecb18475b90a634420edc55b002d02f60ed80bc8c0f57d48c445458a8a214c3ad45459b1e21546a8446b94a235d42358be90a8a34f452b8d29114e4d443038d7694af295c6bb8a591732299c4c94a5988d62fa42a28d3d14ae35dc3e98a511aea29646bc863314ce0fa49878e7519aa171c6ac89870ac615746b8876923a9295e52b8a5994ce562a235c46b152e34f252bca511aea181e4278d78836f06dc3034a558c82074c332446b8a8a2fa452a8d750c82074c23591c71af221446bb4a5590aa214c52b8d768a8b29446ba854510aa35da2a2ca591732299c301854514aa35e497f95e31da24a1c6b8929d073633542ed8d0494ab29444298d748a8b29446ba8a5514ce4c24af18bb70eaa35c46ac8cd50182158c2a24a5994a235d453388551aee214c6bc8bb71ab229446ba88551aee04cc98495e30eaa35c466a80c10ac615142d14a57a40635e252ac8531af1294697581c4949f293c52890bb05c23cc2528c2dd05be3e22527cf9f21920b6c8c247fb8a1a254a1d4c3a707521fea087d21d021d29360f5937c94971e9474d4927807a03d209fc76f027d03363b481cf01991d7649391150eba0b1485740cd819a15dc2ab925d0c4e5712524c61d0841287e50f8a49059e0b447c74a49a806452250fd0c121460b5479b469f943e1a7c3a59566948f5164a2a80f28e6f1354522411786021cdc08b4a45809a1b149cd4a078d2a1fac372469f943e0d3c503869e9487171c2e486d8947b44841848fce94733c1472a81531eb9280621086271402066249ec02f1279281e5038a389477124c50046198c3218740564a39958619e410c4a37a27e3d8c1649106946b46f419c4a338fe24442518cead2242151c8674a2f9cb23e342a38f3e945b12442498553002d28ae1608074945328a45158f5d05ae3df2515c2e105aa44e2514d12f1eea0b648b04a1f83ce287ca539252944f128c2784a2587d2409250fca1f14471ce4510c2b30152494a50fc74b294e287a4ebc63513ad287e0f392528f63231caec88388c8b191440787b1106d28062488a01002d287632895748b671eec9ba44a78b66129c7c782bf2245129e16a82bd1eb10b4e07b92470f110b0616982c1143a0afc2534a1d8582447c16a8f5485830b5c16c82c11e95284618090ce941f00640098587012928062bb855492730ea41d1879b28ad0aee15d893893fb0abc50980a9038524e649c89fd05be31624fecf25058e3d124fcc6cb0e1510260c48409259527de24b856525dd27d61c6904c93e71144242952308a20d143b9807520de3c64170905e8dff27cc37f902c93e727cc82c823f204d27ce121824d204127c67418243049e39da4f7d0511cfa098c832414982920eaa4f6ca0f24c20d7c0a4c6d30291065602980d901ae06549f093fa93d72b244f3c84f158d052611982350fbe05224f2c3e707ca025a4f1c6251082156a4efc3670f35068e0e7818b1d423a4c94181a293bb277412b825d213d277689b8253215926ee06085449293214c60b493f9032245a32dc74d13fe1604adb82f1241a36ac32d493985765402498c2b30c020ac40cd862a913f4d4415840b385be02ca21bc437113e24c4221844917ad24c69ab8bd0922722ac5ac8912924f1d7416682df210d244e1e283b916fd22fe2ff87d325cd22d63e2881112ad065e22e81968a9b014c2a680e3116122ce34e8035093122c605280d6915722ac5ad8b5916c122ae4558c17078630d2455c3bb16b2307227cc7770ef213e2447c6b305d2532429282e9241a47ec13f84f891071a6412d919690f7486ca3e487782320682432c5f50bb1218e02d88648f7b542ca9e44cf974a133c2ee85e3174d1e462218bcc8edb3b7c4118eda8ed7205440b8ee9277106e60dc8e9e8eb7213c6a7473385fa434a354c5f50d521ef43fe417d8ac620720bcc01b002a05f4aaa81788d531aac35485aa8e63174c42546e7868e01d2372c04f0d8a0c047e541b9837243b2368c6d109891b0e4288d128d83214c5e946638c36198a21fc43b087e33c221cc44108722f6a35ac30d062a43c2352c2eb0d3f1e9403a42ed85da24e403a466190aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc4653810d08ea1b6ca8188450b921f6446293c50d1a1fb46a78d411a92283469c468da31e43cc1818ccc8c9f1e242ae812f0b1215dc1aa921d05061b6c0b145479eea28a48b194df21ba00a42a3887f0171058e0d0920f25f207840e788452af21724a518163138a11d46b84163899e058c4da864f1aa61a346bd49b59aaa1a346be464f90a234fc6a696151a8d058e2a293330b1e25344a889231382058c23a885329be35fa0b1cb8d1a82352467e8137096e193a097c355025e0ddc4da816319660d5435687890ae2005c3b54cb388f60682097c9b5025e13943c443a1814a218a097c163091226d4263812f074235c412e87890e06160c0e88cb4936b058c4da83e906aa1ab409789b506ee058c160870b259e1e2434386cd1922162c569c1eb034126d61aa921d02c604bc2448ad30f1226d4737858a936b0b04097816309021bb46598ac3136a58fa659d62728da08d422680631b56156a569d21d0d5a1c2c3678ac3158e07ac0e88ac503622a7a561cac31d8e091474f4ac384ba34a23cfd0f321d2167c804416382c604bc1aa879f06ee21be97c93028f3f19743a791c48cbb197472c8edb1d8e3b5423a8519162d19766ac847529be2afc1968ae882c704bc1aa82c10f121e7c1bb8ce302c6160c907846d95a632c21d0ce591db63b746838ed511661c3c28c869d10dd058e35683770db648742c5948b06f219bc0e28163163e2c5458b8b1916421e8403b416399661c2c36692cf08da405456181630cba0fdc1d089f88f3f1ab467180170a1a34f426384e50b061bbc6b8847519623564a5388111b461e7a6b8cf7522c200248ad4d5995762c5c12e94de9a7b1ab490e870b0d9e28ac694825d08ea2aea694d0dd29be091c55f4d1195822a540368b2499c71ab42b8870b259e1a1c3668c918ed6211453f957f150128ae72c8edb1d3e3b1c76a824508ea146461649899cb23b6c28c8ed48d1b11d4a6f412f825e0d52160c2f1145504be141826d0d5a1c1c37887051a0a338c24481e30f1232442c58481041601d41608a29025e26243e5953b0d1a5822683d2d51cb126269538647021e284c8f985ab8b8e156a097c58b243a335c09787ed038a2cd454d8b4b168e2cac4fb81530ed915262a48953131104be32385b10b5606742e385cb1a0e2e9c03291af025d341e32385910a92276c4a98a8099c7338c682c66f06fa483a671c211243a1e241058075058228a423a8cb10aea1904a74801719c6335c3f68b1e99c70df4a9d91f12782006415a4cd79f1e0b648c64833a7be20cc04b4cd58fa6180c3fe8379072904f604980970c0604f2655c261048e43b23e3ccab1d3e3b541228ec706f20ddc1b5876d1dbe39cc3e38ec29957091c12e90ef21d24374017869d06f20ddc1b590f32012436c4bbc59f104625da626ccab189a214c6284cb5953e2b140d88ac6996738f4718859f1ba52b4e5698b4b10aa2d22569c85115a532c65908b1f109e2c72657cff11fd63e9c7fa8fdb10461f1a656ccad1db209748af4cad84c2097c7634cab90a221546274a3d947a0bf417d8ff284a7094c74782612175094e12a82531db126de4db8253047a3a7a08cc119011d0c2618183091f8932a635f86c721d92566a1c895903ed30ee325818283b712440ed482d89aa20b22fbc6c70bee30ea089c1530225329e4088eec994b20644984ca180523282061c04b0185328e1f98096994350e443f80b09933014c64c416d82da42124b6d2470242216a07ec0fd238920b60178697085625b4a1d4135848604d49d6882c993f0b8c0528182993b1acc17494c8993702746494c6185c647aa24cc03518c21262004c03505b2146400488b29933038c0494c97807e014c9e38285012532560b8816d0341324e26885150d2e508a62fc6930a32317a601c37d180532460f58c8f87ca1222646c20b05e9322e67d8ccb043a30ca644d2950eca1d8440c91cd0ab2101c5bf4c858dd6275a233c467262502662ff809890ef2624345887698fb335c668849719c131ee59d855f165129fe3b48a7e98f318fc47a4c7595ce01b455b4c739512030454a4c71954a2b940608b18922f078c48b4c6f95d203045974c6d8e3e36ac20282b698d753f415b4c69831255da633d24320cd3196168902298c73dd462cd0a7058a44425acd06716b2408a620cf75187f429c16f91608cff19fcaa74c19a17e3e34162912098132aec0368b14980b0d0c9d54c01a25e0b448534bfda0d20c3c81d4bf9844e03da5fbc8512a912fc6105834105211f161078ad48dfb2034abc87610eca24243e28bdb255e084c37e86ba81a317ac0684bef90a22fc2460c713009a1b1c1878223844623043ac4be9a7c63e2249bc01317d110b649b842d09512fa628393108a5729442954bbf90a22aca034c06901822b765df88a493bf526cac54913869a2b72468c4631225220e34b88d081670274059402d805a220a459c5191165206e40d89de8d0300643404bdb8eca1d843b480170d1d05d635f81748b5b0f942d64a1b814a286a5e6ca2d1c6d2f2e125946a978b0c548cf4bc38c4e58ea5e0c8511539182629d831b0c11066e0cd850707152efe49487b68c2318443db4bbd8fb256425ddc8531afd273e3b485772afe273c3c447b789fe1eda5dbd28d0efe17925dad56d00e92eb693b89fa974f124424981da974b) (ReplayFast.packedGroup 6 0x150429987510026164425844658afa1604236432d8c961e3429886ad0c4a189c28381a906fa1f1a0aec35502ba1a340ae80230ec20d540ed82c108ca1ae4196821706d6533c158470b98de2aa229bcbfb03b2491a196c53709125454a8d81e303a2469492093fb0659119629b8769002e1d943b09277248a4ce4363889b2716516c32391a5238a542c9fd8801065b12245618cb483b70b041098769002e1d8493b889b0659057601183550e16076c9758ccd117201d4232878d2b2e21ec01f8c9901da06841be815d2c06085c48ac769002e1d943b08bdb24ee491448a876a90f74bac2d88ccd117201d4656821711011f1e3b480170eca1d8493b887b0ed511960ed802306aa1c2c9758ccd117201d4ab387650d5a0ee436384c70c8e47143e38227110235c423a8465048a3cfc877800921d124563b480170eca2dfc2e1c5c32b21236e05281c101b91f1e01183b9098e1dd416980fb01ee04840f0942b07ee35c43e388aa91730cac194846483b7008c1aa870b03b619049ef9271243a025c16086c70cba0fdc10b87b883b7076c666470b8e160b0410782850f1a03b40d08213110b1da400b875786fa0dc491e420f92264bac3ab88db01e607841078295042622063b4801710030dac1bc923c841f082410786ef0d8e191c30247578eea03dc64691ea8e170b04236864104261b1e3b480170eca2f6c922876b0b2a1b1a104c7b904111bbe3b480170eca1d845ed9277248a165440046c78ff61502345c0d92006491a2fbd065049240ba2a4d0ed21e6402454390e88a6f190447781eb0b8a4ef40d386290a8113962728fcf05ee3f12272c2fb1421127673582fb1d590ee636486ad0e150cb6105866885070a3c36995f6844741ec7de90bb140e43020edccb1065a31320b1c03f28f104be08f83b080731c0c6944023804604bc3c487851c220b04b1f93032c5a1a2c24981db0c36152400b402386aa1e143568789007215e4011870b19c62202011c789007215b42c0850f00460d543c2812f228e08ec141828504da12242408eb721a63d7c42c8fd5013a328201cc02306aa1e24097914502c6160c0f5921d007212220b1c3550f0a1e2409791450446058c90e8039a27e0ddc01c900e8447008c2448487090204bc8978355228e1e243c283b9228a088c263857109ca13b489f8eb7005e3d7c28c88b310b224547ea8885013a02c2111c7850d5a1c2c343822287731ab48a2870f04760a0c3788707050a09b48978489090e487475b90d303a2162c89f86c70a6e1a742fb831b1faa27546538f5f0a320ee48a487ed104635fa1dcc02f091a07e41b9912d071a50fc45c890d128a12743c785990f95008e3c28789025e45148a3870f06aa008c2b685790b02005c6a780170c961ab48a38e1104760a141368eb721a601343b5950301722304422831b220617242eb85d324ee3f5439480d9031624aa011c3550f0a1e24097914500461ab4141837702c64be4a76416386ee403c272913f00731a7401c837906d645244bb912c80471e143568789228a44bc01192eb0b064f7c90e913f02c61c2c04b86cf1d6e434c1258f5f0a322afa0b1c789004615d400b86410f0a1ab470882c10a1a1daca8187fb0c56062c29a4023a25e008c68287850d5a1e248a28ce507721c2c11186cf21a6058c75b824b0b633134232c4651865058e356946502c6559a232cc4d186e213c61a43b98d5a1bbc2729245108a55e43ec83b922920df423287ca87731fb44118d5718a20ee468b42238f0a1ab43b58789228e1c2c967858b0d9a1b3c6488a7f21a6440c64b8eb704962302011c7850f1245149fa82851d6e09b4869804d0e0e08ec35691470e1e33943b595031182211488185d324ee1ca4011858b01720c6c7ea80e7208902e636382228047451c13690d3050a3adc11d88c122061b1c026912f0a6e156c3ab897f117608941c6912d06e6102c1b885b10046284a05ac8d710fa000e05a8003017135de0f4857e9aeb062ca6c4d3d8b5e4832515c64b0cde483c41c941120e108ae40c8817248a4ee41158460825f04bc1aa87890f0a15b42bc801714560a0c6a74a2b85821e24097856d002e16042bc857d0f0a0d545158489090221643568d3d0d5a09b437887050612329c6accaef15e2213c5764a2b9456353e3568d3d99c653b4694c6ed0d5a338c32585af241a14cc4c0850503522fd434791cd06e21e6a671c64b0c4a4be42998043025a12c2515c6ad0c961daca8188452af2173c93b85050c56254c0c58460945321bc506c377138b4c0c97c89c186fa1ffa4dac5c70b9221fe36c934a825f04bc3c2405580aa05940478161091116261bb92f8825f0d5409782850f1200fc2768c99174e1ab4160963f02c713b438592cf0d9a058c07685892bfe06840ae812d0c0a2a844404163812e4f7c648858a825f04bc1aa81630d1b121c0f395d682c704bc5b9963f02c5193e2a3859f22fd151e80c8f090a32405a087c5f50c8e043a0b1c789025e161c32783550d5a1c2c0b1837725f222020b1c12f0f12161c1aa86ad0c9e1c2c367921d0aba16242bb86db02c6151c515837d08ea09743378c2d025a52148bf464f8e0e0d54141812f090e193a184c30921e20c047f9464f8e0a0d541368283243a193c2a3c5471d8d193e3c4855d025e16242bb8b7306aa487413686ad0c9e)) (q (ReplayFast.packedGroup 6 0x1504878830b22411c2e88b9173061e439a304c6a32a6e212c2e480608b0743b483d825921b9150618c8313219d07562ad81d50b150bb6260858a811b1e04516808d068e0d341a782f305da462c2c18ff12c7e33343dc831b28da43ba176c2f3011a0d1c03a834f069a1e0451685410c121ad438582ed2c7e1ee42d88ccd137e2dac10e884f1a111c2e1a3858380ea03945ac408d85e61e042c183450c0202342ab870b1fe2462c8c1853b165e2cec59f8565109e2c9459e85af26a51c2e1a28781011a01d41a5870b09fa51b2385c60905da2ba435a865d05be1b1e85f831b1f791ad679f82df20f519767c6831b1df902363008a13014a023402d805f0aa603640e8890a85e70bcc499464fa306182685c82df1f0d160e3c08a2d2c7e11b2176c5370a2e4f747c68f2b1cb23bf479f870f05d91536b1f8ccc8a8351b4a2880192b8d14deac485170a263e121f9c47d18cd0bb61208608811b22c4069855303a21754485404b809643c486783151f89012e02586b5061e3fca025d12106363f3a011c02318f200e2011c0390046023402587610f1a15d400b876510f5012e0118039011a1e342ba857d0b06012c8a18e11228a1904176921d07e644fc20d91490d6e1b1c16042ed85da29b40c887fb25f5106e3f588230836270c6bf441b8fd6208c6b743f3a43a53a2046c0390096008c3ba93070caa190462b9271011a0ee61dc8354811b1dd48a0914506aa4834142913f1d6e1a74289841a80e7450464d913e8073008c025808d06aa38448a28039228601cc1f988a70a823d7c1609247234a3f5400c80130a9214dc04a864e8a83229c3e9954707e225ec0f38481214a21043258541058114de69e8097227e05bc75b43f383c60fcc244416f813a317a039c0390f1a008c04683550ec21d943e982c10a6e192c2c085791a7a14cc90b86271b5606a403993770ffe1ff40b781f48a6f008c025808d00720b047af878d22860d548a285370b0e1fe469e8fd5227e027462f89151d6d14de32e808c865b146424c410f9faa434c1c9804f2c7100e602580230eea45048a2808d06aa1c0c69e913f0a26179401c810f08d61dd42f287610df21b248e69149247a0dc48b6420f84823ada0edd12f21a60e34896408d811a0d5434682c10046012c04681db0f1a0d5470885371ebe3f5404e832d0af2083a196c04b228a450c3498023214a131c62d913f0d72471432386c683b7008c025808d06aa1ab43ba86c90ec2179493b924527160b043b480d91faa45048a28f5f065a145c385408d811a012c8a2802306aa15343e391430f1a565c2c0921d227e341416085b10d26076c7af8fd50a320274a1186df2c491f1e16083550d5a4fd42d88bdb0fb21dd48a0854d228a22e47af832d03c2145c4408a11225e0f141e58d408a9b4fd423641dba8561534869824f1d6d023601181db0119083e32587610f8e329415841db83b60d52046c04b00461d549fa876915861e341aa8b7f22921adc04682c10b02083c0768885034102369fa8ce50eca2b0c1aa87550ed22dfc8a486b7248a1d84708808d0582192c1058930811b4fd43aa876915860d545bf9149214a0b0435b87610d8e191c8e2904504160df404682b10c0e07d25bfd143228a1fac4118d891b2211b43c695970b0235bc1d98d7e95874fd48a287750e0e45041aa82851d6e2b0c19682c09587487489f851309a62a1e6ad8d5d109e357a0b0c17302c21762536c2ed0e4a29b250bc019002602524bfc5191e7d012e9fa804a84ab095411e82492175095683d825521d9245e1f884868f3f446c17b90ea8c071144923454785720ac20aeca171009012e011815d0096192c52d87690ec21d943e9801706aa0b0401c878d0b0215e469e92170a6618942838dab108e486c228937700e64a1430181f482d305a40fa40738c96532c8e6404b82ba008c1aa82c10ed21d9400b8073009639bc4538917234a491c00c8013046a152404a85470c9f079c07945478a8e42922a4c7d30c9d151e3b487750e06151c90e810f1586071455e8ac1269e2afa025c07300460b041aa815d0a921e343cf804b122b03b40d0887386fa21c61bb87fe8097008c0ae8355058201cc2a4878d0f3e1fe42c3810f243a15744bf8769002e1f4c3b287250eaa03cc0e791cd0ffe29bc1bb836b28b64be4657923d2b22085c1fc80751a0e335c655804b181a0cac61647f98ed2005c3e9924723d632249bc479f92fe19763e990a50c9f22fc1bc8e748a931da400b87d30eca0b0439283550eea1be442f8acf0a9222e40e791cd122915262a38703243a1da400b865d1326025a2a3c769002e1be43fc836b247901ce011815d05821d943928769002e2dc2037d065205e47f47d7404b8096151c015854900e601bc3278a87076621c2327c79f0c9e281c8bc48719a8a214c6c1454990e221cc44e890d203a15245039156950f343c6c08beb19c204dc9b74a1197122e6c4298b9c93ab2a744298a9892ff1904b1986b70d8d25de4a98540928b45e47f591fd21d122e60d080f906fa206c923487ba39a58ca3ebc3e9090d11963eb83d91ce9066e36e91c282bb008c0ae864b0ed21d843b2801706aa0b04196857908ca1f1c30082b30cd214cc35c819a8f8f1da400b87610c961f1c43d845108f631aa43dc2170ed51f1e3b0864b090254544208dab056e) (q (ReplayFast.packedGroup 6 0x47ec03a93f50eee1de456188fb0e6e532407586b710e2068239bc4f5062e1da43859181000e43ac7c3869700521cda385c8ad18710c5e27a870b062e25d66988d5b10a6357a47dc07523f62b0c1a885b111f603ac78848fb89ea1c2c5438317915a0c5c8c048ad89a2134c76c46578d6e145e3d78bda862f001c12790ea8007008c032800306960d1417987250566006447d93f5068a01d417991eb13c61c9415986690eee293c1a7834b0d6a0a4c453845118220c5c4e1429383720234b0893fa8007008c03282f30e4a000c36982090682516c11a81210cad0266a2d8235003204848d2400380ca008c179872527ea0a4c0018341069a0a1c1598019002611b498e87d31cea0242001c02300ca0a4c179872527ea1ddc3bc89750b621da43b285e500060d1c075866905664ef49bc840b0026191c5f540038fa61f8c01182f306a21a2c15c8003230242e487587f91f0d000e3f18bfd16ca29e44f8800312ce1b8c36291ad157d000e5b28a79115a21f404c90bd1e56145c0014099a83a465c6df8027013125d614993f50eee1de4586897516660d1c0758b5900e92cce59b8b33162d25d661a91ad12ea090c28b90bc986b461428b8f88981b3fbc1218fbc92eb3cac1218f8885274fd43bb8975069a0a4c1f6846c92eb1ddc0dc82f30e4a4fd42d887d30ed230344ba83470d1530363b4850d0ef217943b287e30eee1c9405982b90cd20acc0c8881926f2102c00989db17d7473445f9325247902ce0dc8bfd0166460485c8beb21d52ff677e8fc51fde1fe47de40b383722d9453c80b31e5641ec7478a678052299a059cbeb21de02cc79f4beb8ff21b140168e5893e327c48174b65a30a42ec0598f8894f31a4c34c90bc872b29e48114099813205c41ca4099811e025c04c81f494f340bc121906486230c447e2830b1f9d0c4618b8311219d0c367f490e7061a445a046c08d0b0501969fa806493130c74188912092ff457c0168ec6911b223485d8e8f04c6429a446c88d04ae096476c488da2be096c76342c7a30e447418a8fee826b445c85a82c722e102361268243214d0196011808d00ca0d2c1a281350d5a086402192f9034211f4424413580460234032834b068a04d4a91922c9103532433e950b27f60aca41fc9752a0a51d209ac023011a01941a5834502691ef67c68f4b062a3bf22add24b2a0a19ec10c44f386ee11fc0d0413589fa0fcc09a962d08f227121f9c233046219ec0088218826b13f48fd80750ab6223427994c90d6e0fcc8fd93f110924be41bb8135071e2bac65e455b87e61502279c88d1822262466d8b65109e336220dc03f0f790196046802309e609fc133827b068222041a0860104fe1e0c1a6826704fa22c4485891519ca17242eb85d3107e106c2ad80650b1613dc02391c52366276a20dc9150fb2172448586a304fe25d45098c9f014a049433e8a790c8e034c8e287cb2a7e419c8329061083641aa440c075138a3334440804a8b573e3479f830f1e9513ce04680230b5613ca385c70f131225fc87745ab868e0b8c2d587810d5a28b45e6860f0e1605aca36470b999a1c2c02545ab868e1e0c5f5962d0fa64c0c4e2861b0c4a18a41bc81a7117e1ff409285ab0b152fae1a3846c82d755e40b58afd8c362bf2506c04b13df1504385c1250e1513ce011808d141a47ec35188b1122a17242eb85d313de1e04356946509e627e24f7c023011a283445885b106a21e0c07780f103420ddc4f74b7f8a2a3e2a506c3510d462834a3f86090f0603c42bb85870342010c1bb8123025a08644e2867b0c0a0ea41194a0d86a22dcc50686ad1686086466694ff01ca012a506c3510f0603a4078804b034228346664ac3a2f63e14166911893131c3c4c4824f230a14647c4488da19e43bc79f888d21d104d68888f7522c222348ad408d8046023417986c702692ab6556825b1dba39ac18e8ed2955b42fc7de831d21691976556865c8233014c01e811893e33c5c3fc90228d8f0d041a2834705721b1c43b95c72af205ac30d94fc90ef49041188233055655fc33d93ec82d7182435181dd2af21f7c1d381f525f205ac1d246c790ee11b43f192952606186c314872725f2069c15b801927de06e4609865d21da43c483d8e9f0d7e00b232ec65d0d8e27c43fcc6c50d321b8c9d6941c83731fe40dc4aad8d8e090c4f8d18706363fba43bca590b6229b409281a113e229b409280a52aa6014c01e953d14f221da536d1ab1559296694a8a81260504d609a82f30f72548c458890b122a0ac423c847d0fb219f40d08a11918a4ff24f1cff11dfa0b7c7de49c3a16a45c4499c2df1f0522e61188233003248c2442c65d0d8e0b7c499413580ea023452782f30c021e0c35187b911623334442834d122a17242e987dd1172156c09a858b0d6a09c411c84f70022006415981830cfa08da09ac65d0ab6162c26386c7026a24ce8c5831b1fe12456422957f2bb1242e8d595d9109122e603a82f3142646ac0928b58910b0bcc3dc807506a203bc2d888850d6a490411986d52afd22c694a8a588d6b1ad487747f98ff22216121824f1d1d19ae3358238910315040928c66805b1a6412d9477005921ee2c5809300b2278a432cead0cda39aa3fdcead1dba0c5473547f9a1763b6412090ec8f8f1644432470fa2f23b5412790e88e172ff481745418e16) (ReplayFast.packedGroup 6 0xc3bf8a2d0efa0d2c0258a2b147b2edc6664a2b87da1f4cb1789b5100905c60b886a4893320f4608417182e20d3c24c49f9a1763e24162911c93e3441485a44998932283455b49ebabfa3c5a24cc6a5000605c43be849882e305c435249b790a62b224d2c07506562aea4c7d2770e1d20f663f91c88a6f434c881830f228d0e568a08a5f21d5095612a90d327ee450a107c20f136e434a0b8c00302e2263c1ca8bb70a6e31340928afd26050e56001877d02e206e4046883d072a049497c8848931f05c4001877d131e0d1c3a38abb00061dfc516877d072a04943b5498f86a203840dc89ef1815155e3d589a482e3012c0018171176e304a0b8c0030efe1df44c78b0d02e214ec6068fc482e3000c3be877f161a05c466e8bb70aae2994666417193d602340dc8853072a03ac0b8835127d2025c55a8cde93d7332c66491a9156a57324e1cc530dc5263e8789187048642fa18cc319122925bea2d892e927b0264a9184fd248124be51e8a7c925732b48a1912f04c63ada129c25321323adc12d914291f700bc0148f84915b3adc7ea912f227e450c3f8893c893b127475b4225911a0e7c11247998da61e62442c03f00ae058cb0b80929103099ca64867b044d21c6a12815c805b096c01687e30e1e16c4432c7df1b310fbe1f183ef04711f76a8188448eaf1a5c37140b9809a02e239bc39314762d9c6664723908a504c93b432589aa55a419246cba2364fe47c344e592ca0e3491c930482ef0c6cb1c416582ee0594365439389ca0e4a387d1c90b611c2e4f58ac48c2b185412482471db11c263848247048a3b1a384ceb7049644ba363c09702e627e2107c9b7041e426235ad4c928ca1adc3ff46aba1e2458c1258edc8caf17d42ff920c8b0718749914549a19e44441258eac8a6700fc2a4813c8933023423f839486331b544c782ae81331b4c04c4167926a046627e9454820f0ddca0540b3a4f64ef201cc039020e437201cc03904822c6c85340399d1e08fc76340038072000c059816704ce04641a291fb07e614bc3bc84fc823302cc01c816704ce000c08c87790af216040b582330cf61f74671884482cf02cc01c82f302ce0d2c1a283118f7222e2149c39f1119059e059803905e6000c325831102ce1de414983410c021a8c48a890b187617242eb85d3015224aa186c64b03521a0431181828527000c32580b305e600e418881670b0215e451587790cad059e29887830c0236ac3698341024208ca059c0390166059c17180030c96046430085790a6648342c8812d0d0230ea0b3c0b30006192c92b803902ce0d3c1a58345279e13cc8fd80d9242e14bc0f187790f0215e497284990619059e05980391a0a000c325925702321de42c08167199a15e49818d3d20e1059e025854101b204946ba41198232192ca6585310a5e1e0c31386b90eae06a208cc64b29961e0413f85311a9e1894313850503524cdc1be83710fb21e6a059c0030c96495c01c82f301660d3c1a58345279e01d430080d90d6a14c44f187790f0215e40278319149e28ac53c81191822548c14982ae82331f8cb1c81b919460232059c2f30006192c92b94cb00720c442c185790a62189431385070c0236ac41c81a703520ae41a08347016604640b38a7703e9160e01c800305e60c443258a2b0b061de42c08657068201d435a83191162333218cc92f063222144e18a13024a4ef232bc6c706a1160e179864b24ae14c431386011b56069c0d482b906820d1c0598167012d02ce0dc85b126ee1f8c06c80b28623192ca6587810eee14c429786250c4e141430081a906821c8c02286ab062253b229bd62d0b6112660f1806508fa1502247c8e10e1102362c1808d22be08fc85d441b92de21544288d6c862316bcb10430d9d3e3b6c76c8ed51cd63b1c756869d0fe256a2112caad230e3fbc18e916e80cb31d45444023a30e19b47f7400790ca3b72001c02300ca1de43bb8003044a0d2c1a7834500ea47ec186918123063e1c8bb82cd223631844408fed02de001a186c34b068a1de43bb93f5069e13cc8fd84990622106c4408935068a01d41a78ae9061a11f47884311a3f613d41888317915a0c5a188ca870cae1ffa112c003004601949fa87770ef2089449a82672856123c1889181000e460c7c38fed02de45da188c4f509320c444ba8317a2f2135c76a431189ea0c5a112c003004601949fa87770ef20c4411d827d04f60d041a680750a6e4604003918321d6457402686930d8a1fc4371896524720894236838d25220dcc7b84537869a0d0413d827d27ea1ddc3bc85370e4a0acc010846d0eca2dc229bc07508da2384384921d15860c5e24c88ad12e90c46001802300ca4fd43bb87790e6e0ae41718347062e0c442a4846c893314dc24c917a8be721546b944998a6e2dfa188c09719aa11b2186c31106190c5e24784f5062e1da42f99181000e460c88d8f8722ee1a5c26a8537013e12622f9c70b22f245ec7c290e91daa1a4c533448f891e1ae4023921d238a08dc2f9812d24090c5e18b870e8e6f000c011806527ea1ddc3bc91fb06a221c43928acf05661a4435b801901361cdc07581a106ee048c3ff90850b62131c4f888fb2306316c7c349f1a2f243a4126915a91f723ec6498f3f049a3dd247dd18518b63e2239bc73722ee45e47c290e91daa1c3c533487186a2)))) (q (q (ReplayFast.packedGroup 6 0x12f624480df052907de79581f71f09045e019833b128a23648fa81f720f642ec08b8fbc893318547af43f58bee4112087c39507ea434c7ea9143220644bc36291e30fe222f408788f10d2a0f3c8a4837303b50fd617682bf219e045c7e743959ebe3cfc2b88f8880e73f540399142861314dc3d284e300050bb688e82bf1f11083e7c290e9216e1fe48bc41ed9e7e0bdc7a541998c9655aa0b2c1651ebd05de12a86c7280102362fa87ad0ff901be24884930aa9012e3268bc903320e2a010c04b00060084a9191db0006012c38f808d0042548c158874705ce2e9c93b88450c3618a403782ed047a1e2c148809381da069a037c00300961c7c0109523011a0ac43a38ba7056e004c00c9277108a491440a874d03720b9c15c806f04aa1e2c43f84bd098212bc2c5868d06121f5c24c406f974e1decb1f933700de03dc07c81ed012901be049820f0e150086025800300420b9c359871f0d9a2e9c93b89148043012c0018021014a1b343a391be8043008411d8003009606e4046871f174e08f43c5829105da16042c380ed010a4cac0bb82b900dd05de03a875302ee5002176c08d0006012c38f8ba7047a0a443c583950e8e1d3493b884505da49121cac71f174e08f411d81b900ea46fc0549401072a05de35781770fd6287a1cac23d05221e2c3a985790d560fd4a6c423d8d4e1f72010c003009606e4046871f00420ae43a3874d0d9a2e9c2a69277108a189440a8bff047a1f8cb1f825518260c2432e90d2847b16c412a820f047a1dec99b93dd072a401c28a8a87132e26fc2b185f28d9b06e43488a5919c91a4638f92772afe476a010c003009606e4046871f00ea46fc01080a50a9a1a442d887e32c7e05dc467469180421a8c12a820f0d4e1dec93b80f9108a205492293370d9a058450b454d974e000c02581b9011a11b4b1f8255157626dc56241b9907a1d2c01091be811b000c025871f05ca05b4359808d2a460ac20b6d421174e1c7c93b957f29e502362a6800300961c7c1729421174e1df43bf8bb7069a46fc46388b1122a242c00c840b0b6217242e99277011a06e4357958302da0e122a6c04b00060b945db88b108d90ce638f8339118d05dea0086910d5e287c2a6822321a6451c7ea804f02ed088e16882228d8f153450f454b85ce1acc2a546ab80324d82037c06f0d1b434c84c91471faa256489f461584aa434c84c87f9228516ae89f82d1216d15367af8f3f140e3bf2271c71f0a9a0ac2176c6d909c60bb22b8c1171df91536409864d0322477a2a5c71f159d15260f380f8806742640b28fd5227e00cc0fb8ba32bc1113622682b08a8303e4a6c805325b508f67af8f3f047a3caa29bcde11c220b446df4339902624c2110c38d079d05c601f887082bb00fc3598219284a1f440ae404b809605c41108a2885fb21cc97c42218096000c0b886b30ef61bb45168a6a83f31acc3a58bc7043102e630a80b921a5059689f8515228102e630a80b881ab3e347a5866d1df902e66558e9e809702e40b880d500961a3206ac00302e202e402584dd044200fc0b2878b05fa08ec14084890902115c48c84fb0a96216403a9525276648740fc80d485fb1e2c01f86b304321d3439e82fd1932152c9d8801685fb2e9c3b5927710fe2114271887a82cb00fc35186b30ef60a14a328a2d00aa1cf493b8845102a491499b81650d8e1222110c04b0172000c0b884dd06720bf435584fb0f16118c6ac82210a8201d422b89190a950bf630a90f1219e434c17e8d5889f70e4c6ac44ddac0a246441e4339809602e400181710d661dec516876b107a1ccc6ac845707260364a928a7d0c4a53b2153cf091f0a167c7c742218a6e0ce446c88bb145e0afc51841f982e2000c359804b00ea14dc3c5875328321c340fc8965128e0a9c15f822122410a9e7c6822199521d620fcc1f9057e448488c911d222232a434b84fa83f33e347c28f8919524f8c3ab40d58a6e434c88191471ebe450c897913f03f2027c3898ca90fe2123434b810f0dc613740f1805312ca1e3c8029239242615c411082a701aa0e241c683f9003e0da489640b98096000c0b886b30a9208ec2a685ab16e620f4399878b01c6039c2c080b90e7a1c2693b8afd108902e638486ab00ea1d4c29b82bf0e1a02e2399c23b0d660a143ee86ab0e1a1cf403a85370e120afc05cd0cf224202e475647099f1a3cfc7a588c11cb11aae51590d28b5716ac236454b8d661d3439e927710fe21142a59245097a162a2d5c00300961d2c8e4807518fe14dc481454d80962e9c5334549800605c42d586b3009616c46728a67141a29e439e9277108a18a430d92f9034e0ddc06f81430a921aac38487330a9929e60b8804b000616ac03a853719992836001846d0b571ce43a593eb239114de29b85ab057e29e2025c00300960d3c5064a7d8aa61324260934a8097000c53e800302e20ba435982190086012c53f80110026034c556c1d1034129fe53f80028097000c0258bb71ab129fe174835094fb0d2c506ca0d147905c60b886a494f3433c181912094ef34dc2af8d4694cf000c1c9883d199921fe93b887e94cb162c04892b900b24fb453f4a2ba206451c4608eb693df2b94576885315e11f7693b87dc82e305c41a6817100060d2c3bf8a2b13de58b498181251786297e30d81a693df27bc51e4a2b82e2) (q (ReplayFast.packedGroup 6 0x487435980230e3e06e43a94023915a24bc17680b900461fc423a8a35021f1a5c37486e309aa1afc76e40b981723e12003c0331476008400187470e7a001c13c878b01da1c2206ac84f1a71001e001803300421d3415c823b01ee1dec2c38297243a0b9c456800708ea008e8b18f75282e4442003c23b0d4a03dc1368587243a22b419d88d911aa314c43a921301aa001c01180b90d2e1354a1d95ef1fe502e68be94172231008e011911c806700840018771006609d407b403380061dc43b7823b004202e414182970116043c09080030ee21dbc01086d314760ae43a3874d080e4914b1b85950d4a03e40198c6d234a067c04d84ef02ba0cec23a8fe122ba3dd48af8c9b22b5057646c88d723ea21f405781f68173000c01087710171045e7f782fb2239043e03a82090f4a02e613580f6811b58bc53540858b8e174ca064073804209a4243404b93de1d0c08b4021809600843b480030ee601cc04286a5159a000c0108773010a1a943b7825500961dc42f287650e3205dc147808d03b60f940ae408d8042000c3b78773010a0954352877102ee01cc02585e50eca1c6415c874b0e8e1d3420386c724ee50d408b808d08d90216039804b000600843b885e50ed21dbc3b987190d6600fc5ed92770ed6165404280d910b2115c05c82190a661d2c0dd40b9800600843b885e50d661dac042804b0ed2216438c92770d161dcc1058bb4810b008400186b317b6165438c87710bca49dc039803f00961dcc04282190a661d2c17384fa810b000c01087730ee21acc3b285e500e6012c38c8281010a08ec3b987710bca1acc38c92770ede118c44d820b00ea19a408740738096000c01087710bca1da43b787730e3202e403982910d4a05dc34591eb0e8e49da0bbc02100962adc3b48ac1158a000c3b8876f0ee61c640bb86690c0e07b44d2910d153d07b644f88a70e1505de15c874d08b21b1a039c00300421dcc3b8804b0bca1d943b487190d6649dc3b580730d16036442c84570c2a045a039c0030d6600843b9876f0172012c38c8073156e0e4c1738ace80e7008400186b30eca1dc42f2877300961c640398085810a045c1c981db02bb2dc4236411793de2bb4572864d10aa155c57740858e960b9c1c989ee80e70084001876f0ee64b0a025c07300421da4001877302ee014c06f804b010a1a92025c11700061acc0258073007e08643a580210ee217943b7817700a605743b980df03770fd42d84177822e01cc025800300421dc42f287650ede1dcc38c81770d4a09540dd91bf0032004c0ed85b10fa650944d341db8e320ac43b885e50eca1ecc95741bb800600843b9811702ee1dbc12a807300961dc42f287650e320ae43a587470e9a101c3638c130b6249dc046c68d0fc6023424c8bfd094625141808c9b1e7d05de039804b000600843b885e50eca1dbc3b987190d6600fc10c874b05ce0e4c66691cd0d8a48f208bc073000600843b885e50ee6152406f857109121acc40040b58d3e1f5c608408787be546a039c00300421dcc3b780b900961dc42f287650ed21c6407b80fb00e61a948f592470e961d1c49f927708a232242d840738d6649dc922876b037a520c10c874b03ce16c464491cd14de5642025c0210ed2000c3b78773009601cc14886a500f6037c042d247014a06dc06e4073809612f400180210ee217943b287730e321acc93b876b17b601cc045808701be0a042a8808516e202d42a08752816b16543e187b312121814ac981c10bb1021600180210ee629cc35987710ede1d2c3a682e72836021466689970c06059408b81ec810b0084001876f0d661dcc3a6941b05ce0ae453987710bca1c6493b823b25e64a442e583730762021430180b503b6059467a40b583da02d408bc51520c1021600180210ee629cc3b88085198e572c6654085a1d645748aa8a73071a32e2039c00300421dc42f286b30ede1dcc4008294809712f411d800300421dc42f287650ed21dbc3b9871901ee022c03d808503761a94025811700ea0ac429b88191262192cb1b87530d5e05dc1118072822f000c01087730ee217943b2876f0e320ae43a3874d080e1b1c93b9637022e00cc4a2820f199a106c268868c841f000c01087730ede1dc436387690eaa1f8c04682850d1a083c2688974850b31f44298b6880971d0c40687490e964abc2868595009506ee01087690eca000c3b9877101ee022c03d84c5010a021c25e85e50e321acc140868f24ee49142ca81bb050a1d4c5b887370f7246fc1588931003e181c321865c850b00843b280030ee2179435992450e3249dc25e876f0ee60b9c1c98ccd25e64a442e5837314020ec429f959083771794359868f0b2a1dac93b80f7010a021c04580f90f860a1496886050dfa1ecc2ec81bb2b2512f600180210ee21dbc3b98549097a155414880df0ae1152600180210ee21dcc2a446c7a2823fb48c091fd21d51b161b587fe86030c045fe468da28643b41808fee8cbb1814a4a4615a05e411417b903a8c071e7c8a0428580de03dc3d5828505021ffa2fbcb8b078633ea2b8c5710d4917ce50d86a48ae3121430180f8806700cc7af455583ce0a0407d454d908225da05ac1ed016a0cea1cac7d314d1083e0b2820f17fa0c048768f3f193643aa08bc1170729138e60181a08983460476b84d522ed01062ff804109e1) (ReplayFast.packedGroup 6 0x59419240078042000c003801100ae00740168271126a327411382ff28aa51445d3867b0dae012c1a8877f05ca01044c78ccd03da0b1c3048259073e2e92020c3e3012e0104047404b80220084016827102cd00b600e8011000e0084016822728aa1b4c36b804b00c2333449786a32b8e4fec2f0961280c30084008802d044e1b54369805728a2515400383e302e24fecae386a480970084008802d044e1b4c08c402d803a001c030846d0022008413a8489090209e4016878b04d6015c00380030d4a1c7c351951b2a2a115cafb8ad506320adc36b86d50e9a004c00f816113f6012c53240618022008413586a5000600840038011005a2e9c02b827504f20fbcb17871f02ee2fd435581ba805b0074003802d08da0084008827904d609d4a8d8282805b000c010801104f209ac13a82830e32001c090802c8097052c2758aa0805b0a0c1f190470d560adc352401d8042004400e8271126a06e200ec021002200740ae8226803b000c10780030e960044010826b04121a92008c003000e0044025802d00c200843be801d0c121c2c236834509fa11e41f9888c80c3001c008801d005a012c010846d1ab224f4497402d8042000c031801d000e0044025929529e64c0c40a877d174e01841a889ef05720ba420387fb03da0b1c35e802c80c3000c981871b0c4a186c351877d0efe0d1427e806080cb19ec1114063803a0084003801100964a5403189ef125e05ac9204063974e58fc3c5855d010e533449e85bb125e17fc2fa8ab715c22bc45768a8900ca071431b89a8803b012c00880070042000c369945b046a007403187730ede1c2c23682530d661bea031c0030ee6008402586d3046a018ca2d8011000e000c3b7877107c6495404389ef050a02644dc849d022e135c0fa906280970044003804b011a0d2c236408d83aa2e9c010804b04de09cc00880032c5e0d043bf848f011a4c0c341861b0c4a18a43a781f70ea50a165948b1510a62cb20fbd2c51085075602587730005043e0c8841e8097004400380210006012c087846d1ab213f4a91892f050a0c6417381f6821f012c5d38011000e008400187d3260655fc312871b102a4bd403f89ef0f1624bc45882b70e8e1d3412a84070032004c0ee86d72ab207542c59237072a16a497c407f87e201be4e2829680970044003802100061c64369804b08da1dc40378b708097004400380210006012c6ac87690ede005c087807504121e9408b86b304d21dac37d9515086a115c16287f127c601fc89742c596962c045588b1110161022087c76f2919012e01086d300061c641f88771252201bc8e640118022000c39c87430042043c0dc401180062edc001820f000e0044406823b00061d2c03a87390e920084369876f0ee2082403787a5009609a407e811709ea22b4a5b832b0ae62c52008c00309ba000c3a4874300220084369876f0ee201bc95788110c8a0f94244829701fa13d437781e30c090ac69288d98853b11f47934117822e450a142c6cf04da08e4352801923b1057636981b88023000c5db8bc70006008400882350da60572008c74b002200640fc91bf0d4909563a3873d04562eb2107cba7107907de1f2829682ef58bc5fa8e7482bb2e9c0ae40b5907a11b2049cb2b13662cd2003c0070042000c0bb8ba7016a024c1a3877d0efe01d4107883d045e28f42d881f7241605b2117c6090d464c0c3e9861b0c4a1c6c030839f074658bc73a874f0ea64c44b03837e80c30a7411994550462018433d9255002217d4988875283ef27e43de81ed03ee0b1412d8fcf0ff62624a2a839f13e108960118d3e841f000c3bf8ba700420fcc8fd883d2af2295c112409382ee2e9c00380210006083c3c58581107a024c11283110d49089635983f30ea61c6cabc409382ee001c0108003174e20f4107878b016a1d1c39e9277108a186c31482550d4a21dc1178ccd131e024c112422f82ee000c0108007041e1e2c2c085870e7a2e9c3a392772afe095435282b700264cac422924510ee08bc30485770d460ea41d3839f11ba1b5c35e82b9016a1f8c3e3942506fe094c08688ad050a11d44bf90a6850b30cc6168c2b13ee30c212ac02100061d1c0bb8ba70e7a49dc4228007107a083c05a82e7125e0bf466642238d061d4a05ac177000e0084001834f041e13f449e860928aa291c49780b508f624aa107c6cf0ef62fe20f6c1ed217d07de1638ba504c609643fd8881183207b67de83152111076ea3f8a24837321948e44177800e008400186d30ee61dc45fc410f8da6516c4849446800f0d3400340b19f9e0b147de4033aaf208e2003c177037201d40198021000e09dc3c585870b0209a400187a501621ac42578013237d02c6001802104d201d43d2871f04ee500413a823b03b607b401a81f70ea61abc50f87eb021e259c43e890d116246fc04d80b111063adc1688e8e816300d4107841b092e02c2107c9a1132d07de010807504d20c220f6cefd1cb220b47c641db8b563e120ddd57f056d06e6010800704ea03cc0bb80030e7a1d1c0198a3b24ee21140e7822a82ef0f94003415d907a000a05cc7530d060232011ca770aca15846994007800e01d401980210006008c13582790f4a1e2c38f858101da02e43a987b915a902e6001807514461e92011c0030066001c03a823b01ee4d8c3bd8587052e))) (q (ReplayFast.packedGroup 6 0xb464278b1084a71b7c0368252858f03043f942c5858a2f4c2238cba858b11143c8427795222a5403b8a92828b209c779410594821daa05ed3510fd209dc0a28105002e02f44e342938bc6169213bc29308a20f4c13b927b028a0f941b782c51762303c6278a03183611240018825104e46443a3876a858b09dc93d83e506d6191c325861b1dc60b1c44d88490b92174c17a876f11222794251877109e109de22881911032533c44d884906da173ca05876925f505160a28276820b07442278105155909de09082c5299e0b1c1b695211566229c228827703621212162c3e9058a0b1e23f8284858b0b14149884f16010b1614983e5109e2b1c1f29527109e11ec40c94cf1dc60dbc001882515de2ac422484528527079c142c223299d09e60aa959c84ef345c673844913e6079c5a54273868a546a138ccc12362275a137c9bd1cd909a69408b1484ab04840658332842f25bc1c940cb8cfa085c3a394ba80c3032c0309188829757d40a542538c6a138206bc55f01ad08be1de85f682c3108c0b0415d868e057204cc55f013100ce1e1803280c70f14031422780b6236a0b1c26b02c5088e1b681a0841f0d1c4e74209927251b2103c3ed14b907e61278a4483df0d1c32d41ed859a07ba0eec88f2389076e12f820683b3092437241d78f4a484425041d58f72118405c41bf901a14d443341bd8b021e243c586ed14a106ee09c858f0312177c25b88612a9a228c29e95f2810f246404341b987da1efc380416188760cbc1e28786810f1f4c1f6816123ca1c14ac887bf25e61dac4208086832b2cb40368ac882ef0eec40441618e0a05820b9cee51232264a0b8d011229e167c8a9416b8bba513a0b3c45b13d9059633488b081cf140c073416187aa479497987af0f7e24645ed8087260505762c089e8829719a44fe85d7122905260e795e881cf1da407384c92afd04660c483e12a3d045e2238ce68227213c54d40e78ed21cc42d340dd8b8a060caec91e081af125c2ef84b70859026624b86350131034e0a484fc817319a448540b5966a214459b40af877e5572053c4ff096e157c49d891d0a35028e0158112813312dc4cd408d89fe2732043c22b1369007631b801c80ff50dc097407380ae0252037ccf5077e30b2031c14d078e0efc67e4061a3d64e8a02acadf0eb900ce3e792e2805b2f0454d40218a0e298200ec63908d500461e388aa800f0b9c8fd4003800600840038011003a03841388935044e515436b877f03ba0364a0380a70aa500760108007002225a4001801d005a1dcc3bf8a2d00c2492ca2c867b0d0600cc02a898e80670084008800700c2492c00194590efe1dcc019801d12d208bc98181dd068e18943b380d880c3000c00887730efe28b4016834d016a00441a0807500061dcc00e8007284227ac092962c80ab0a4c304403380062edc008402d800e000c00880210ee61dfc1a58a2d2496516433d86fa803b008400380110006007413382e906a21acc10c80e529fd0076133924b0dae1a0c35982e90432004ca15805d003a1d4c1a7877f24ce035a00ec26705d20fcc1e9924b0daa1acc10c8043002647ec4b4805d03b60d3c3bf87490ab6035c27a9545028e075c3b386050c3e0e92008c021000e000c008801d005a00cc925805d28a25164a1586a30f16038c442402da4965164a15805d005a037c9f780550be611ec1ee839d0d4a065404b91db083a2ee202ac03f02c6543c02a8173060e1f8200ec021000e0044a15805d00c2492ca2886d500c6094c00e870e80c70084003801128560174a28924b0daa51640308609073e24ac4e2870e80c300840038011285613f4a2c40418c622db2016c489075a1212008c021000e000c008826b04ea17cc01940118042001c0018011006600b40088021000e000c35291db03b22742016c011000e0084001802d00671a943af874712da1b32016c6a500ba1d7c8ed80a5180a03742bb802d04ee0f6c42d878a805b4d6c1e6401180220104019846d006601040018021000e09a413686b300ba122424088590ed21e2c2b6951b04721a0c01640338082008413680030d660044003805d00e63394030878b0b02039c03187530d061c6c01940638d661dac39e825524ee06fc52f89fa80c3010400880730042000c3598ce50ed6001c02e871910b61da45ed8841066603742ca80a7014618ac105921e80830084003805d00060104030880d107a55e4343823880c3216c3b492e101b10106010800704da01043c580e709c5010600186b3000e008442d890917b500460018021000e004413a805d00821724382826b0d4a476c030900313a1018600380210d4a038c4b6878a80230fb40084041915e19aa008c70500de01045e38705052e0044003802100061dc442d848f115e0a1432b804b862e1302020c0030e0a0a5c5e380410f162dcc2c0962f041602e2020c705052e0084003805d2522000c3b8885b01f622bc32b83732a8206f4020899f24320372020c70500060a5c38c8bc72c5e00b6105875280231c143f1823b0042001c02e800308c60fc4244962f25220a5c24081bd122e541406981f9013658d41be8681238a01fc38c87710ea60ae4008833b11b2235c629887d005a23ec0578f871f120c5c374402d9db2396476b8c931da9004675b9143002244fa00ec7d3260655fc54086a48023) (q (ReplayFast.packedGroup 6 0x46fca79801912a608d4a4e864b00c90c561a38075210e00a418a90b10ee61d72014c0292041030e1a380750ee642bc794809d85c2429a014c34700ea0d340758f291d1a0274014832d01861ddc3b98799215a42bc83c84d70d2607e2061d0b10a76030c444894b0ce10cb6794809d210e1d743be8773215a42c429d8bc51306221c06143178912005418b8074864b4e745d44319a12a0b6c7ab431785d653cc0574311a18e0b6c7ce42eb85d62d62184c61b27490c0600b935c85ff204caec42fd85b642420a7d3fd25262ce410c401791ee005a05fc1cd2859005e0a780170926124417e80bf25ee272a05fc0bf002e124c248884f25ee272217ec0170926124497b89c685f7062c0e99222829f52cc48c40bf8b7a053c00b80bf138d053e53882fb029d02fe32080be85f70bec0e8891885f746d448c412b88e6000a03cc1e1025601e217ac81903224dec565842080c3073c03042f1a3ca4a540dc851680c3117403040e78ada039a134cd1d2abe2f7a112c26904490bb61768ef505c23efa176c2dd05b63c02175c2eb05ba0b6c78f42eb9e1e0b8481442d1857a3c0c2cf8f4e858b0b54164900b0b3e441a155cf231e9209647a9428d9e263c5c1678f0e84e7180420a91d2815f57f49ed89ea803b17b40574015802a0d0c00e848684171d0417a41c9902a56b200ad3e90029049e89787f12285041634e832c812706c45a64015802a00741394015803a217400a4091904a000a00ac09115fe024c0488b49003a072455782c5114e00740e481bb2a1616bc57681c50c6e04145948003104a049c562833d041600541688797114204343758292824f08ec1df806d043a025c74e924128b65164309410595da271c3e985ff12f616dc2dd8ac501b22cec1df821d01823f0a048c09116060244049801d03922a8c453950b0b5e2a2c2f4863315c22bcc0e2880b15c6519c4c3858f04a622842ae8003104a1bac2d093850a2204341638af88123024c3f182b908c6024400184331202241442b409181260414001882710422094453950b0b5e00740e481c525fa0244553812704e22a7c04b8aa9077e01b43a68ecc812316bc0e281370c66229ca85801d0392049c0488c75156e2b9c4d491cf04e2157408682c715d1049ea85801d067a082c00a879702521c142d640918b5e0714319809701222ae455e898704e2158c55f95f1158102462d781c50b1e04dc2f48633077e0874963810d12324c3c2e3809104e22074036817d0aba056c74e82c71126516c5849513165d0246224858f0bd22c1c965898704a622842ae86eb058e16842888b22802b006c00a809105190416453950b0b5e00740e487d30006209400e8a8315122a340e281390886062473a8a9126e609c42b18a932be22a52049c1272bd604145a3810516960414580810515620414a858127055618cc54d812d003a191c1a2891901962c4496580db129a4c042ae82c724421ed45ed87890f161cf499b8092858f0b1ca0542ab825a007432385910322533c40c84512a862b44962836706ca4b74155922125f62b643e493ed2a19041609395eb020906ae09681a0820b041457f8105155e049c09682eb026e0f0c00e87cf020a2d2457683452a2a112458782d105fa228c0d58ac485d70414162d50b153106ae10582c4824f00740e481ab169600740e481ab156200740e481ab168e542c54d8003104a4f242678919003a0d14a8a81c515de2c44a8f8987024e22842ae86eb2b8106ae00e81ab16f62bfc42782e783622f520d5c1051692542c0828a99000620940d581bb155e0b44451895b112e239ca4b890f00661b6c033824f291a2b12082c84f020a06c455942d1a8ce2c3a163c74d0b050b16473927506fd094e3298c6928cd06ee1628bd9058a330c2248cec835700746404105868a007424440bda8aa1bfa00ec01d1f824d141bd91a2803b0d140d580bd003a0f940f383452a420f9c111837706f6535c0828a4a817b0fa41f280bd003a2b2205ec01d07ca02f40dd81eb0c824dfc1b08a4d25522a7c55c8abf15820b4455e41bb87ca2b141f289e6803b08ec00e83e703ce088ca90837b06ee535c1a282eb020b1cf43a3834503ce02f42de923d0d2247440798a0f056d00761f4801d1696041400e8ab303d606c45a44105803a2d2c00e8ab3068a54ac00e80bd076e2c0c5898c8315e10076082801d03d6000c41481e30376094c5588345153627240938aee84a7213c23d81eb068a02f44e380cb0ed506ee23d8345017a27843a682f10ed636ac3a8401d820a0f9c1a282ed07a60074558891915362cd45778639024e19049bf836125520b9a093cb35168e261c04985612a4a2cf200ec84f003a2aa4557864126fe0d8433292a915562a9c2ae8126803b121421a884f10160bec17e864126fe0d8433292a90aba00740e287a103762be457b808d15f506ee2c781330f9e06ec1298653164a0b1c57341bb8312194c5978c6f164612dc0dd91f885fb213c0018aed15fe2094aea88eb11c6201c4ca95f3281202ec0608b2915b62cea17dca99152619049bf836125522a541688a9085db06843a6837705e90b9e59e8b2b05a302340e24105868a02f417381eb08f60b44065810485cf0b445888b0f0c824dfc1b08a4d135a19942ae8b0716162c24093c12703890b965c281b116a5049e25b86df024d) (ReplayFast.packedGroup 6 0x8416386250a0a14bc0229411241a58841798783056e048442383f724360e0235acd7724b617c42fc85c5149a18f42be8351126e1a7c2f687a48d571e54462469f8a1614bc29686450c4e4b1234ecc09151d1a4e3488b2108462c4a348c429084e2c1233fcdf31bea20ac6f644e98c42187c33f84e91c6905163b6882502891a3e16e8f368d1b014c180468b86de206a106c20d05411a1e094811d0049140e32081eb26fd0f76281874507b90a36343828d05aa3192343c28d208a0b6c80f4675823a04a418042a586d20e12005d213113a0d5c1ac800b0cea0a9233fce490c5501e636480788cf7347c68e81b117ad16d606d894d114a24a432c85b5251d19e65d08b9b0abe2e52338c5150dc119ae1a3957e8cd313542688ec884a3094475e423d8ede08f2293c5650ac22c92130c5650ac22e4212dc9dd04c2096c84b44b98a4e12e2332c03d29524212130c26113b919763288ea28cb72a6c5a28c728ca71604ad844a98952026449288231909193e2c395a08bbb177450e894e86930d2429d46458d6608645ae419386ee0dac0c941f98d2e13540fc456d818a186215cc56d231101d6ab0807481870ae406142ff85720bfa0a7c2b9029d018615c80608c730ae433f42f585720bd218ec2b90639075e15c81d684e70ae4139420b841601d230acbab00e9184e3e28074858f0b1c03a460fa71a01d200ac01500e9019615c80648197032c03a41d5857207520b2c2b902c9095612a807481bb0ae406e40b9857202e20a5c2b9029505760ae80748043008403a460d8572482a304c2b9107d181e15c86b48c070ae4485433985720ce2300c2b91229113615c844c8bef0ae4a3143f385720fca2fac2b911710c3615c830c8be70ae451045ed857230ea239c47300e917965f88074841f083c03a4207840e01d22f0c2b9237d177e15c8ace8b7b298403a45b985721ec22dbc2b9126107be0f780748b5b0ae45e445ab85724842203c40700e916a615c875e8b4f0ae4a6441a58572069219fc33f00e916969f480748ae70ae4565457185721ee22b6c2b92be9156e15c95348aaf0ae4aec4555abe201d22a8c2b91425153e15c86008a9356dc03a45418572477a29fc2b9118d14f615c94648a770ae49164533857219a2295c2b923d5146e15c91e88a2f0ae49f54511a3a201d2285c2b923f513f615c91f2867b0cf403a42e985d201d2106c20d00e90b8e171807484330ae410c435185720d42157c2b9055d13ee39e807489df0ae43a942b585720ad2159c2b9056513ae3a3807483070ae40c142a9855201d2129c4ff04a50e56b1787bb072a255a271c429000513860e781b689bb3e943f58f9e899336442138d2a898b00545da44a18126005403a84a10f4a1c7c44f44c1802a079c51042d19e260b5c78f4093802a0b4435b821900260dcc1be80750342483c25281eb2422000c049829d058b0ac47ad82bd1e8d0ac616a82c921fd024e00a82d106fa068435b82190cf250540f584c11532005416886b728c60df40d081eb00060864009920f094a484403a82c50f765054260926d05ca0ffc14e84a305623d147a4825d01262d82158c01505a21adca31837d034207ac00182190026483c252921100ea0b143dd9415098249b417283ff053a128c16a91012016028c4458bcb05624332172c2e51705130600a82d10d6e518c1be81a103d6000c10c8013241e129490882c500ea0a7425ec4bd0947128c16a82bd1ca512f626082d5059212f2260ca39057a3d240a98f02897b44040a9900a895f3d9c1649108894739541648ea885a3005433786b30432010ca394171894605c416a82d71f323e942cf8f0c858b0ddc1bc9472854f129c1629175054e0afc806859f223105c60b882e112410b1616282d11241128e8ba82a705b240648bd859f23190cee00a91e92a4501e6392833a802f005c03c40cf802e033a24ec01714dd095600b8254837b005c0de407f802e01fa11ec0170479126600b887e8927005c53e4491802e1c8a115c0170455123e00b89b4890f005c307412f802e04ba0cdc017033511d600b8a6a88e7005c6444459802e2dc222bc0170a55083e00b820e88a7005ca18444f802e48f221dc0171169068e00b81a28867005c3b54407802e101a216c017255d107600b93b48813005c30640c7802e031a1fac01725090fbe00b8b4287cf005cb1f43e3802e25aa1f0c0170a9d0f7e00b93368717005c1c543dd802e142a1edc017276d0f3600b85b8878f005caad43bd802e3baa1ddc0172b150eb600b95248753005ca9443a7802e540a08fc017023d0e9600b93b28193005c064439d802e246a1cac01710210e4e00b930e86df005c8e64367802e217a1a3c01724ed0d1600b92448687005c8f84341802e46ca19ec0170e7d0cee00b868e804b005c0124333884e000a197c1f30911095e02e829484830b84857908104963a5a11fc2dd04823b3411f8ea68483095c12090e2865b0cb416e8e6104ae3df2196ce511e42092c79443118c9e0c4416e82e11e5d0c7603295a4862b00542508074846b0b741708f28818747a4179409d802e1b748ce4029868e01d4014875d0efe42ac18a80c280533ca41a380750052027485740c39f76039481040298efe50848558fbb062a030c8588029063a42a418d9079068e0d346ef860100ea3ca485382e1215e))))) (q (q (q (ReplayFast.packedGroup 6 0x541f2821886330c6416482c31e6919a6ac78d1489b3313c2138c24854b0f4c152426384c61362057c0af002914c62988f748cc7430c7c982db22e1193e48f8ab284b30fec527825904c6394444682e11d2d134e26b84d31f2d18fe8b082cd1ee918f626b866922cd184e78880148c17190491193bd031e0aba304c6b30bfb16fc10c45eda0f20b6c79e45c39c5609346f9414f856a19f4344814e8b7f010c0d0455b871e27d2120c55b0c5504d612081348af73e741649126816302c420245758d66010c10c456f8ade3d4c17091288adf0b2c1648f9e8a73444c8af82c91ef5148623f82ea8a07212c42485c90cc50fee11a8c4085fb27e417e82c907f5137e8438f4905b64442266ce391b8e0b6c6f144059dee3bd41618efc86c300541b087f113f10d8600a83610a710fee1618f3086c3005416d82c92979085e30180b9108e146c2e784da81bb153c4a9823e80ef07ac03b848911de00543208f1b0f021dfc9de81a104ee03741be821684ef15ec2ba4217880a05de2b782e1059253ea03bc1eb1e3615744d6836129a24a9497583e51066140c0ef8521004200540e285bf00ee1cb43bf877b02ee085c7708b2c842f005401081eb135a0d841f2852125d6140ca6888331e3615740ef92a5038a16fc03b872d0efe1dec0bb877111de1724266952b0c022c1c06c8ae7084e085a0bbd2a50dbe09dc0e2806d1a222a4c0bb84ff096e18d41fd42779db23af416795d71d2901de00a802103d60d844d683e50a424bac0ef850329a24a9478d855d038a16fc41995070cde01dc26f8277153a569c0368ee684ef1b7c3d0814500da09da26fc015004207ac1b0852125d6077c28194d1135a0f9441992a51e3615740e285bf00ee19bc59687a1231a109c2668b0680ef19bc03b8b2d0e5e2c8a03bc66f00ee2a4c59b806d028901de36f858f0e5e2a7459f8ab300da01dc09987e509bd16fe2c78a85157a2b0455f8a9f092e18d409985bf0e5a1cbc3378ac88b7f12dc27f80a787f61f9c053452183d600541bc86411e3616fc29085c30efe55b22e1d4a720e916fe47785c903d626b4320802106f21f8c00a953b0b7a41d41bd931b0c52063c15a9539057516f631c952e8a431e9c305863f004214842868355056620bc05491d28b731c7c35984ee8b673d247ae82bd1ee9049e09384af8b660b5416484af0fe24402093c12717d20afc519911c8b6716cc7ae82bd1e9116ce2a987f10afb0af47b3457b949e1fc411ac2351efa0b6c8574575949e4f8c3f88c3e8adf15bc7a482cb1ef915be2a982cb0fe23e7a2a9c7f11ea514e63f88f3105863d4a298cf4905863ca2290c63f002a16e495e88e906711016575915f0fd6459211fc54f0aae10141574039847e00e217ec2fd1ea5124eae1857501b10ace38f82b285db0bb44f1432d859e422a120c24105960b0c8614241a1160b74892423f865a08fc12042ff8c9a0bfc41c420b906e082c33743dda5d21d8c1ee4323878a0c8a23bc1cf028111c60c587cc810b2d143128769179a02142a942f5968a18943b4857725ee2f34042c08505e90cde2c3833688af13fc2b08441018216d40da85390b7e15ba226c471000509ce20b827288732d3c309442d8c120b8a1e7c85517ed07e69f982ba805f00bc0fc43c9869a193a00ec13700390ef6226801485670acc00a43a98ac21b7c24b85e7273d0e563dd866f0b660e52053c651014d021e178808681a71154069430983c2022217ac493090d0a8656e93cc8417203c2164177838a2a4c24b8a9082172cf455880c115dd018e30d8a488023004446888ab00c62e3206dc57b079d015604b80d918e21a747314021a6fa074c15080211aee496c2fe857d260e18f4938931f14b61f6c2de820b02160c9c02a8aef16962cf4558811908522c44090817716010156085857d263e496c2e48d770bfa00842de863d24e24c1c10582a10b8a1f6c02a80db108a1d843b985b705e5036e193846310321a4c06d885108722bc206dc3c908ee241c06d8bbf279a214448f40558216496c2fe85bd0b92171c2be93070c7a49c4906826704fe015431288150612115c3b986d880ab15f431e9271260e496c2fe80210b7a082c2e485c5241a267c2f6810b04f60a841e488450ee60152085c57d24b617242fe85bd0c7a49c4983820b0b8a148442287610b6e14c48f3863d24b615f4983802108c617f42de9271041614842e285c9108a1d842db8531241a267c08585c30779042e2e485c506e60bd410883792b22042c1d445c3879a170a298c57d260e18f4938925b0bfa16f43d2820a8a43189429887450d210a860108d7724b617f452d87db005900866bb857d0042293452a8aa480434df40f581ad24b617f42e4857d260e18f493885bd0042082c15086b5126e1484421804503524be40c895908a43189429080c310891ad6150857d0c7a49c4983925b0bfa16f410585c90a5e14b431288450ee6153c62e42a18afa18f49389307035a496c2fe85bd041600842e4920d05411a4621983a710821e2a150c52d0c4a189c2a7959128921082105cb5d16c62d3c90682a08043496c2fe8d770b7a1f6c31e9271164215f498381210d2200845b18b4f241a082a348c1ad263e15c409080d918e21a447e78ae505362c122fcc9ff241a15222ded25b0bf217c42e48a4d14b615f435a85bd16ba) (ReplayFast.packedGroup 6 0x34ba0d2c5cf0ba20ec42e288031c8a389c70d8def1c8220ac1c687ef1a2d06362e785c5100638c471e8e251c6a36fc6f685190fde093462140fd860e0dc41be83770b9a171407e81a509ee327407e85c50b9a0c1c1bb837d06e2069427b827d0b9e200c058818d038e0b841668e311c7a389471a80010a321fbc9198c43049a37b20e3c30706ee0df41b880fd034a38e40ec81c7246600020d2c6ad0349076618383771c560dc470f8df3071a173c2e883b106fa17342e284f7100615a4724827d0b8630720c6c30706fa188430b883b01fa0dc41bb80b10b9e17446e48dbf1b7636f46e08dc7038e20ac0009233076236d41c68d0b2382144c68b8dc30fde1e046e240fd860e03f42ba811583b636fc6e382d71b7103f62e785c5060e0ddc1be81d90b9a13c427b80fd0002010c2cb953f04d60c0408a81db031a12aa0edc1db0b2638420edc2d505c238520ecc0fd0002165435680790d45071e16582c91b8d067601a851903da22ca0c6c7710db106060ba85191c8a20ac71841759b7e20ac6e4413b8c46187c2cb807d01c602b40124105813e0412093c0fd000104566e48dc11b7a36e46da8dc51b621a843f781d881fb03f46df82bd1b7103f616482bf1c2102c62bc861f0c2e14b2055c27f1009028e17e80d9014602c40858be90fe23162051c0d901021fc408584050592071a040c5310592137a018c081002a00c429f87732a45020601880150146193404082b30032004c1a1837d16ae14fa049c6c90a6d0206018808101460acc009954b002a000c38f85f30d8e078c260881f08c603f41fc842f11fa314c04994010fe2128411d89792581024e07e80a3002a193401882b301561c7c2f98093033a1d0c1c586f10941028e04080310e3e005431c84ef0d661abc24083bd0d6902061f280a30102193407e837b134503f6018853f0029036e33280f8810303f400a808100621c7c27786af143e1a9c08a81eb03c6079c04880da822b0054040828c81fb0acc01840a3802a0204018871f034250540f581e70006024c31c84ef0d4e1abc50f882501460cec06dd3fb0c1a224456440a3802a16ac00f82a481274be432684a50352188c2d6408180621c7c00a86b3012613ba018c0db0d4a04ec1bc80db0d4a04ec00a837d06e6082c162818d00623c0c7a281a103d62ab4a0a86b308c616cc04085f7094612f4051825d16be2d3443481b111e60f42040c0db0d4a005435980810e320eec277408181b61a9409d801506fa0dcc10582c5031a00c4108823b0b663d140d081e7282a1acc16180810686193432382370c721f2c36e87e30e0a15f435f86970dc605d44b284bd2472058c17786d6810300c406d86a5027600541be837304160b140c681a103ce07ac16186a506fa3c0c2d980ff1e8a4be435980fd00ca18e42778081094612f4051888b10d2060447986d703b609b42be40818a7a014c0408059081214242c540fd809208ec7a286a50d661ce421d80fd0de208b436e857d0aa61b5c34b83032c7100c600a80db0d4a04ec1be92f906e6082c16a82c5031a1acc1bc86df006219342508739087603f40d4823b04221af437886e1068244240938049045a1a5c86684e50dc500c609d80db0d4a00541be92f90d6613bc38c9303002a082c06d813b0d4a0de436f837d06e60b140c682d5201603fc01881a103ce07ac55694150d66118c2de8599254e04544458869113a23cc1198427153a12f429e85f702c6049c11d8221219908ce80580ff05ca0d5c25e838d0bee09ac866420b81b61a9409d837d034207ac001418d81b61a9409d801506fa06840f5818d057a000a0c6c20b01b61a9409d83731eb6005406d86a502760df41058f5f034207ac556941525f21acc1ff823309de063438c9302846704ec06d86a506f23d7c00a837d25f21acc231881f0e72024c21d80fd085e08ec35e86f1146e23f4257857d0d2e270a0c6c6a506f216cc1ff835306fa068497c86b309de16f438e87190c8e4a9c4ed82c305ca063c0c684bd007e17dc13583430dae02041c6830f078e32da105c01501b61a9409d837d034207ac16480028277005406d86a5027615d411d837706e2129c3598233053a53140f5819d033e000c16a86df0592000491784ef04161af4378830522110a76158912d057e443a119c01501b6129c09d86a506ee16cc3f683710d2a1e4cad791c508c608cc0f58003104a1b74350924d131a26ac42b423381b6131209dc0db002a1a94ad791c5054e06840f381c481b7005406d813b0d660d2c2fe41c785b63ee209dc0af01b7005423181eb08fe11f400181c7053a01943b9834b0efa121c29886cd06320bf41b082330d7e036c1fe87130626112c09d898481b70aac791869901b5121e3598432838f121c23f81eb0006005423e87730efa1dfc21982c905b61acc35881c7211a0c6417e908f006a19c2243c47d0d5e1dcc24346e1946e0afc16a91188dbf0b5416491008d2b0b147b743058d2a0c14412879312c2259a36bc6d71e711b7651b82bd1e9d0b0e1618f568afb3d4c2be8f888daf3cec15e8f3e85873dac15e8f8c84670e241c782331e423cfc1618f388d9b27c47a682c31e590a9615283868d9336e41678db2838f071c3f687f121951b1e3638c0105b60b5484b46c79eba3dd41678f288d8b450416d909c8d6b0e0420593fc8d23)) (q (ReplayFast.packedGroup 6 0x1fc43f69194813f07ac2414097913600542998600812709ec055407f812614dc16a82db1bb900ee0fc87250e320aea01bc03b0bf639bc62b9057006e0f8cb1987bf08c210ca02bc09701b231c434e8e6a80771f4c94a87650ec20dbc34583672c6500de1ec839280172acc4288ab0801300240058a97151d002e0058009006e4ad454c40378776214c54e400b80120eec54e8a9b00162a3c0ef884f153100b6096940a8013002400a8a8f005a19045418a8900424c7c9388a93152a31cc54887b700d224b40c488a9151a176c01d402d8012005454783bb13a9002654483bb153a00241958329151e2a140168a99022600b41dd8a9d114e0ccc546402d80ee2a6c3e983f103e100260168037151e015c737800880af2a6401b8a8f15060eec54e8003084e2a34a678451114e2a6c0d88223090500de1dd8a9d0852000c1dd8a9d08522a0c98f802110a231cc06c8a9315361cbc62b877f1fe100b65418a8907762a740168a8d088e0a6c2138037151e214c89e91031c222a6432080dc806f0eec54e8a8d084e000c1dd8a9d151a109c544829b00ee440c0b28a9a805b00b401b8a8e807704845454037914e002654d83bb153a213c004402d90322a0c1dd8a9d0852002c3f180032606315c5fd865b1fa9002e1dd802c801301dc54c40058c46185c0d34001806e0004002850b0b2200248e24005800216448e285cd0b8a001413f827d0a010016005803b000216448e2800509ce0a52002c61f0c2e0012005c03b016e000435c85950b9a173c093800b09562f6c36c403b8b2200048e2826d0b9a17141358500806f00042c891c50c46041a005c5cd0b22171400081dd0a16049c37b84aa8013187c30b86148003131c058830706ee0df407e8015016e04140008037001600247099397006a14646dc40359a8631141e2812317390026263830706ee0df40828001006e002c39686230c2e00d4004825f04ba0914274867f0d9e0e440e58dae801300d4000803701fa02dc00a830706fa02c400481811859002601a84c7060e0ddc1be8105000200dc005846f1c6200240ba4035898e02c4183837701fa02dc0828001006e002c00a84c7006a11bc71880091b7d00d63968d43186e097c12e80351b8239046d284ed02fd00d628985191b8637142768d968017383c71380091b79000608280fd060e0dc41be8377098e18842ca858d0c2e207c41d833d0ace1af400081fb007638947078e271c5e365470c8dbd091a1a843c983ff013e00d421888fd11f2237c8ff898d12ba484c005835d09361e8c38b8715053e0404081859b0f9e250c17c82f7253100ee310830706e203f41be86171076165419e80b706ee00ec2e785d10762005402b86f30349015e00a85cf0b8a200c0d2403b8c420c1c07e837d0c2e20ec2b38595067a010c2e685c50d9e067201bc10501fa02dc00a830706e20df41bb85910b9e17440c683b1006e00042b38e391c9a3854715846f2382521412f825d1c92514c6d640378b9e1744183837706e206341d88389020a03f405b837d00860a6401d80371c4a38bc7158e190f260ffc02b835913b248ac71688cb022100ee70b8e111c1a0ffc005944c806f0c1c1b882990b9e17441bb818d076203f405b837d0086131c2e685c5038e38e401d84f709e204ec01b816280770a642e785d10762188c30f859713b21b3c92580ad00fe00ea0e3c5cf0712005402185910b8a11bc0ec8e231c3e071c4018e1d04be52120e3c2990b9e17441d886230c3e165c4ec86cf1c42492c38980ad00fe071a0ecc46f07fe002c91f418d83b2063400041d9820a03f405b8015060e0dc41bb85671c7238547158e1f08de07641018df283b317342e2946d28aa13da02bc5cd0b8a13dc278813b00ae4fbc6eb418d81620c1c1bb837d06e203f405b8105031a188414c8a750b9a173c2e2946d13f613c20e3cd9f1b9a0974198403b9c6236fc6d18e3b1b9e00d404f825d007651a4215419d89ee13c409d812302c5063600a85cf0b8a0634401819d034b048c008419d8b9e171440186210c460a6421085911c4a383c7178e291c3237ac1ff8249184630a43d08c26831b0a6453a801513b20674276818d1b7a383c7138e2f1c3237ac716809f091a1a843c9871312c6233401d418d834a06340e381d91b6906363108623053210847068de707fe06320ecc6210c460a64210846f038e37a46f78df107fe145468d41c788de0bdc1228c0a834b38447128dbf1bda38ec1229416833b071c0ce8e111b7e37b46d181a51c75071e6de8e0f1bd6368471681a5813e091c151419d802a06743108623053210841ff81a508de379c0c641a5984233a46f3838d04ba366a0cece0d1b3e37a4710846f06e9063660a8ce9078a048c5bb410581fa085405b830706e20df41bb80b1098e188c31085cf0ba2185c17182e90002108441d818d033a0ec40828e391c56387c6e38df307fe0e346758c1502fe092c2768dac833b1b3c19a4105833a38c40828dbe833b173c2e883b1034a071c41581db033a36ec0ec8db483b7386c6f781d987fe0e3467841c79c8a06746e441a59b7a0674713418d860e0df4310861701fa0ba441d862306e20b8c2108001016e0ddc05884c7034a06340ec41a58b9a171427b85cf0c4224d4422418d8b9e1714401818d034a06746e48dbb1b7a37140ba83ff0fde) (q (ReplayFast.packedGroup 6 0x13fc25b858f0c6a125c053420d93b654ea0b1c9db0f95015e04b931f05f64f7c3209271053e058c9fa8b2100422c5c39782a31046058c06c8c7100ae3fd4106851f1fd6146477e42a3969e015a14fc29f10a2190493893f527be0bec98f8021050f193c143429f8c8249c49ef82fb263e00dc0108273821600245958b3515622cf41398aee850f00245788b3715662cfc596827388820a820b1c2870006190417d8273006e4c7c47a80d902c509ce143800305f609cc98f80d918e23fc20b1c1631fe10a262ef82e2809f013c18d84c2850f419c0f4800284fb4bac0014273812e000a020c04127b109be40c821684db36342148d4c848b0df4352871f0d5e0914277864b00fe151c2b984328083010416782d51e5d09161be86a5106201fc19c41f3a1360af419641b78226108c2148d2e830710cc35982c082df0d3c56340b1836e007c143835506a20bcc32080b10faa0a2432f8273070102c6179801f05f607cc176864102de06dc05884cd030507ce2a780a50a56124a058c26f050e19bc0b780b103e6209c1708469048a355a0f9c01f05f605bc0db82f304de07cc122931f021507ce32082df1bc2060e26d818282df06dc00f802105e60d542a7828706a2102c2088413070a0e0414481f3149e276c9118641024a49c406e82ed1412133413e8e311b7e05bc6d14245949e4f2c3f5868f09b906de00f82f3050e14cc2ab819705f614d20cbc0b905e5007e1798287003e02c40cb8533055e15442ab80a9269a06da0cbc01f048a0bcc2a7937b082e105442385cf04da18aa0b4cc7102c7193c428810a803f09141798287003e0abc20581690701007e1228287003e048c22f8162803f007c179829d053e0bcc2a38287070209140b4c19702d20baa14fc2f3048a0a1c3938725055a118417980a90d46052c0cf8540853b102c43c8546848b0bcc1c28387048a102c1cd829b855e151c00f8878848b0a1c179835504f64be42a789db061a0e1c0f983510512211c2e485d30866180c35d851b09f20912143c355050e14841c3428785e60a1c15780a9053607ac911429b85e60a1c001827d04da08fa143c35505e6153c13d82eb08fe07ac0cf80030702105c315827d899a0b741708db284f718743118191047d09be1aa826f04d709ac3ff426f87d20fb41a8426d833e0baa135c3e70df21c143bb82c106aa1c942ef42618cf209845ce407987de01e412fc53b058101e613f82c100f21a242a3407984fe0b0435680790dea11d212dcd4d1a8a158423541f984b607e2126c23d050619aa0a3c147233909262e48c8684831b2c2bd82e105963d42119c4351d5e10da10fd62d0466087c3b290d50e420dbc86a861b0fa610cc354962d26f2090401d87770ef222fc35d82f314a64694122c0130959090610a8432843f08cc86a821f0b120e7211bc23321aa205400a843306ce087c35b8236847753fc0644237a1aa18a430d944b0ffd08ce11990d5102a0884b164233a6f24354310861b047e58b43b984330d661a92116c745086508863b28406843f58b49bc853305e5084627e82408417082c833904905aa3c7a105c20b05c20b42105d04505b23c5a0c6c18d1aa9081e1c8924b01e5080e75882cd1cb507360f081cc83f33b2ca138e8c83e70a1c1a841f18eca11620f6c1cf0316066c30c81a683cb1d2401841df8616087a0eed133226e135475a41d993a621545f740838c8207a49de81a70c4618a437380bf0b7e19040f493bd05f6069c31186e706820764079805d0c5202fcabe837106ee020a0ecc1e90dce19040d393bd0c4618a405f957d06ee0dc42c293df0c760bec04141b7886a574c21b40bf8ce631b41aa408381061724a88959080831b147b2402d8006207c58e802d08da2c5c57a85af02e607140048137017e010458a88bf0f5e1efc97c8bdb260501060b9800915ea09c4020879d23ca2aea05fc17300121f4c319810d13ee209458a8a3f116d00b640f802d036e32c2016c81f017e00b40ef40bf963a2a940fa81b104dd00b600184270aaa2c645ae83f9163a18cc40f8af5031602fca05802d001204340ec81c5163e077455d8207169e02dc34181f883bb4b1c0be879d03c906de57a81ed160a0bc40db929501ce07720f6c7d307f25364314818b2b21079645f8b1483bf2c149bb846c83bb2b9463880d91576516c7d441db8b6a176a0e6cb1f039a079455281b1163907663f1846c83971b8436e40fd8aea03f20e3c67d05690696211819d8cc234b20c6c1b117c506061fb8011010105fe234800282eb4be4914416383ea0baa09dc36f0ffd044e33d842717c6355c0d88d5482230b9c68b41078c4a1d9c1a241059cae0b2475541038bfe1ff4a8e836e820317fc92a85d311c20dec3fe40fd8a16192c0d4869f0efe2602058c66301620b8416e8f2c816324cc85a40818102318a051c0a301620b34170911081633d24165863e814744547be82c922c1025e03b809706ee2b4a04bc0a306aa028c03b847908fe140c17980970b921de433340a3804200c203bc86d00ee028c0f9857f006202c2051c09f2a9611f40518077016319f4309889b0a8e0052051c89b002a14fc03b86a70d6600c40ef8015006e07ac78d856b014501de03b834f065d01de0ef931f01b200dc03b810b004200c400a82ed03d6530c2fe40ad9df23bf415e8ef68157) (ReplayFast.packedGroup 6 0x18404080b92bfe020400f80d990a62df200fc637015a0f1409985e3034204345a0801e81731b045ea408183d2068405c801903d2190491193bd000a18a404180d901fa02042d683fa8107005404140fd86fa15d40a780a281b30054aff8187002102e60f480b929fe0d0205cc1e92445018617d8003002a018475095ff0916421417d83bb017233fc67d884f25fa33f205cc061091600f475083bb017221544298d17284a0e4a05cc1cf1d4257fc17d83bb1a2a10a43328687018a1442030c1cf015a02e407a80f300c21b9c3ea877f04b1018605c81cf01e616fc0f682e300c214ea05cc48b004f3a8401340af802a0602056c0ad0776307a056c015015a306c60b803710a23072056c015129102a60e7823a812f0e743e9847280ef04ac22691308073005423040319e820b8487e4027818a1a1a00fc1590525005600a81e7015e00540f38097050a007a00ac027002a00c423d847f01720d52018c097003e0a1400ac01500ee007c2289542802b02b424181e3004e00c403b801f06aa02a400a834b2356048419d8a190eee4fec01c827702dd00c604b801f299e005400f80310c9603642058417042d036600f8031004e1a9440c8191021e11f4a6c409f8a160ddc1bc8170812336440aa8bf2804f02b406c801f2a86005406c801f015a009c04f826f003e067c048817508f60e0a013c0d9003e0dcc1be8379004e0364a8a801e81b307ac04fc09f002a03643048f1081b30364305801481b3007caeb9516815f02b4241409f813e02b604b8451003d02ae93d826f0831027e055809f0122533a055c01f013f0f9404f4091803e0dcc048866f134619240184091803e0d941af836b015602bc001809101520dcc1b883f9002a118c0c892a7164e06a4a0a81a103ce10bc32588fd238a263405680d901fa3df47c08f770d36167c3d48bed0362363207ec2e122d2071206cd01305c23c1a056c0ad053d02be00a8481053a0b02056c1e7037606c45a540ab803e02ac018836b06e20d7c1b2801509020a74206840f024e12e4294819881570dc4056801f022a03f406c409186e60dac00f835f06ca024405780ab022a064406c40ab8006209441380af003e0d941af836b06e60244054801522d63e94164912b069e0d2c21991ab057210b435687691ffe02ac08541158d661c7c1a5828881fb064400f40d980624eec00a841f0c4a0d2c3bf850b0a5902be00f836506be0dac1b9809106e202b623e81a081230054240829d0122129a054c8a7003d009e0d0847d02e9007e00f80af004e0d2c01880fd0029009e01381e5003d009e00f80af0d6600c42878015000602a424083e506d60de41bb86910a161a0401385ab03960b1425382a70f26209448840a9803e02bc0188015015215d428592f903321cec28b89fa8153007c057811508f6000c3598031002a14fc39d83a5047a0d1c25780a923ca045c1229366815307440f380d908f6000c00a84c9021602a436f80ac822f1cec38281f10f15045600a8c8f0c1102be08a80af0d49045600a853f003d02be00f80150a7e02bc23e801f017308b401840a9800607440f1801508aa02a44278427162102a60888b4b03620f0c5aa401f802a007c1f2817b003e005423f84f305d5007e00a80a9003e079c17582871e2101e60b282f3076a01e200fc0a90006542c9fa801f002a045424181d1017208dc179819727e205dc21381bb0362045a0ddcbf316aa0d2c1e58bb282ef02e400184330d5a1adc0bb8b10822b02a423e80150c260bac1a5853a81534fd400a82c1022a122427e81bb0aae151c29982af0d1202a43c2870511da08fc4ed829b033e0eba0ddc01502f70b0429d8354826b33bc0d88bce81a71a0c23a407980f21ffa00fc00302f6005409a801f01a60d2c29d8d05041a13641e08197802a13cc051417b803e04d400a834b0a7634140698003041a132426c83e90146542c1df8324826b034c00f8015077604d4a6e848903c6065c109825f168e06ec299829b0aae09ec0bd86a30a82067c1c141bb80060c9410683c30375097e8f287af17b6282a0ddc27305960af489c419784be005209ac0d3003e04d41bb8cb2826b12140e881bb002a000c09a82e105aa452a09acf831ec20b5c7c9401f826a0fa41798015062a0bfc0bd834f003d04d6069801529ba065c1ca813506aa0d2c92082af2a164fec001803909b104d609a8316841b34542138cec832f0054069819715ae04d615d801508fa07440dd8134832f0054a6e80b105fe05ee27e85570a8e09ec10640d388aa0f4c0bd834b032e4824069837125f1065e0cb8014853f34545d483c31b210a1e1a4801484e7440416b911483bf141cab14169873e0e8c1bf40b5886a106421b409987fa0e3c0ef4057985630b46188099185d002e04b83e127be015c00540a7902a2ef202bc037263e190493882fb004209cc4288286801700dc98f800b0e5a0f84320927127be002417d8021162e2c7c58c8aa5162a17bc09980a7038a17c494d8433086a0a8a005c3e10c8249c49ef800905f6008498f803700162c5c58c8aa5162a05a457282a1088e1124582812115e9002e01b83e1004202d401b83e105f6002c01b931f07c2190493893df05f6008414f8b3f27be0024320927107c2008417d931f006e015c14f8b2d08d20a8e0b482a0853f214413940a78abe)))) (q (q (ReplayFast.packedGroup 6 0x1874022873b0ec21cac11f80450e761d8400086290c4e1cac311861d082a254c0554045800218a4311861d008a1d1435c85b7057501160008629068e00844228bdb008a005400086290c461874352804703be062c1a0959104520f5408f8362808b064400040218c52188c30e85b68003024c0108045000214a2022c0930042053c03f4021802a024c29286b102c205540588045069a1d2401088190d26000a0aac77d02a9058604986b10a4a01140b0920d0e0e02c438382670b4e1dcc1a28a430e69058609692f88163055c3c540938162024c2bc920d008a148c000851d0c561ae40b0877904fe099c0b2848f240d059605880930a46000428e84bb0c5505861d3878502af21042194093808a024c1a682c10162000435c89130f124834321854f0a9a10ca049ca53016201140108c5502021c1432b91e507da1e3404987c10c0e09249064101802a11b2058c2f30a9e26c40228355016215e429194110351011600a850b008a1604292835106a90116285804500fe04040a7c7730d4614a2080c2f30a9e26c203fc35500fe14a2022c01514a6053c28581570e920d440b08a530efa1ac4a6c92f90b5e03ac02281010961058600a802100062064aff94d908e2060408981b702b3108c1e7415794a6053c3b986b102d905563528a530c42186c91786251032084440a8681025a0f7c0fb414f8a161a9452988190a7d00062c88001241902c61a680b0828300541a882e282632814a534117876601ba08ac03b0ede0a0a06ccb4f016e101c15d40d588be087a037c06f022e021e975800a80df01bc0a7814101b101be00a80d9029e062c09880870c8e1934325816b1a7634c40aa8115004619644a689511246225c06a8b87109e34e43e981570eaa4e6405d81c30b962c540378761076e114a0abc0150262021c3268d3b109e4aac69c40d5802a192c6988131010e191c0b58155022a19644a6892309fe008c3268d3b0c3603640af80bb0a861d5498180d482ab00543268d3b0262021c30d884f168a34e20a7c01501b2073c58a413597b6043443740d9802a2c5400a8bdd0262021c00181351a72480c17a85af1a7604544128821029e346413c8121252a03646988cc50eaa008c4dd85da829f005469a8131010e062421385dd0bf234c209ac0150262021c42783bb1a7504c600a92eb1629049e10a86ba822f021c001844d022e04c49bb81268263215442981311a4e35bc21181351abe07bc596413582e62e5c09a811505ea2cb209ac5e90cb2254444b806f1659045e0438855089a05fc4298003022e04c46938d6f17ce108c0b981890b5e2e5c6b4924902664dcc086855d058e02146af8561022904c62d284232406349208bc08710a6277c5f3808710aa214c40c89df1ade334c5a2811508ae2cb408b8d5e824f277c20d4087802a021c69b83bb0835021e00a81271a46206469b8cd10242340421e8b2909c22f9494a8b45010e1d5408a93711879049e00a8d37077602e46b6411784f20644a6c81e1172a192c2c083dd022a334409981910c9606a408685a31146225c9358d6b024234042d793830bc6359a08ac0151a660eec6b2811510a2358a08ac115006e358208ac0151a66214c9018d648223149c63d410f83c203ea085cb9307662e7a07ec015010d020600a83bb2bfe007c1fb808101fa005467f92eb1a2a087c17a8d0d021609e465f84571a15042e00a88fe81fb0054aff801f07ee02040d681870006087c412846101b316bc06680d908521b9c03040d9802a33ec67c8cf304f209c467a40cda52a02f645f80978eca1d841b74081abfe020404b8b508103020404b92eb17a5025e00a95ff003e0fdc0e78ea103420db41bd86871d26172c1fa4081802a57fc00f83f7077600542d7821f01022f544298bd08103005432a8003076e073c23880cd08ba02044298821104a33e46748cf519ee17741388561080233cc1118587209d020623885e91a16343432c8951112e01be0e794ff1d42122c086811d02ae00940988e9280c320643e9847321a9007e00a83bb00c2020400f8bd50d822f4200fc0152bfe007c5bc808116fa0eec05e401f802a01bc00f808100c20eec05680970362042c06c810f19f233f497e80fd0bf233d2087c8530266044421f8cf128ce228c44b832325fa340a085c09701020eec05680d9021605845b7410b802a33fc1998ce881b3005400f8097036201bc0408061077609e406c8cf919fa33d407ec01519fe000c41292fd04e233ca06cc853103204446858cbf168a115c6864097802a02041dd8d1519f6138c00a808119f60eec68a80b919da214437380971a2501be00a801f010201840378bd119f606c43a78cfc817b214c5c0406f87760184040801f0b5e01bc0888d1480df16bc05c92a700dd02e6212800280df04d4676401f8356005405683bb0102007c0308bd12bfe2de405c8cff19f6213c67e813319f2000c41292fd043e0bd4679843519ee09c42b1806f26e60614a6c40b9802a33fc67d884f19fa04cc67c863725fa0bd46798cf700da158c259401f81020184aff83bb015a007c05c80bd170234540368d0310aa4bf468b40bd817a036431b83c5026641440d0810d104a22da00fc0810776007c05ec75b1a1d007e05683bb2bfe020400f8b811a2a0f1473d88550256345c82186e707de181c05e401f8776) (q (ReplayFast.packedGroup 6 0x1aac2ec8605262e0022024c6a5006e01848ed401b803600dc0d080830d4a0dc4038804d028e0eac024942b0d0e53f430d95d280e301c4042c0fb0011003613b800c810706840948037014a19d404e804906e20d5414684eb086501c616086a50ef6270200dc07129fe0d040d3861b0012032407d8037034219d416086a50036081c3b886d51099006e0d086a50036414a038c00901f600dc0d08ea100920dc41aa86a50ee229b2024c04900110136a168010809300dc02e83ab0166020412490530ab640c2015d253005604c201bc0f3001100b6911802b01060022015c191031e06840eb85bf0aea08640e382c080370dc41bb83ab0169003e00782230036397c0758f1c803700b47cf800f0446142c0158eff1f2e006c1b8836b1e163dec0a980711f3603c40d0401b805a3e7c00d8f5324663d0c007850b1f2e088c7b980371ef6092c1c680ad02ce14ea01bcf8906ee0de47858fa310564e542898036805b006c2a58f5280373e24007850b053215bc64e8e5f005a3e6c27a801a805b003c0168222806f3e6c016c0f11e3900ae07480e11f3613d472f801b89a601ba007c009001e3bfc0728f1c801f00b47a182e31ea607ec1748f9f1f12028400d8f7307fe412c46488cb11be2394218882b1f460df478580ff03fa0d741c4867728aa08c472f80490056003a00dc02d1e860ba47cf8f8905c63d4c1b98fa31056006c7c883fd12e602e200dcf891d8a0e8c34286d304623e8400d866d06d2232c1fc961a805b0b8c7a982e91f3e1c447c4802d07fe3dcc1b98fa310561a6c01b8eff12fa026446640379f120b8c7a9802d07fe3dcc04280e1009a397a016c2e31ea60ba47cf8711005a25f48ac80371dfd021610082e31ea60ba47cf8711012e397c042802d12fa45648258eff1f22026c09280532a7a554c43180250236064c0bc408585c63d4c1748f9f0e223e241ff8f7306e63e8c415869b234225c4909897d010a3bfa05cd56f28823e84a158efe813321ac8d0409784463e240a08f5305d23e7c04b88cd005a21ac1ff8f7306e63e8c415869b2341025e11181411ea60ba47cf87111f1225f477f804d1ee60ffc8ac8036809b01347c482e91f3e0dc41b58f7b049602647c88125034100b646588e51192237c7c4843110563e8c1b9837906fa3dcc7bd8f0b01fe00b2042cf8907fa00de7c881251e3900b61c68356801702dc05540098776002c09a82030012002c09a80370172214c587400984fe1f4c0c8957f012e00240a680d5005a53c49c081f480130a14004402d8016035409a814d10a621440b287d3006e07d405c8b0f000606442ac80cd2afe0f3421494d906ce541c11081268017002c0808037010a03540f68135005a04840b980fd02c207dc00481f508ca015408c8554810b04d40f781330aba05f4108803703e2158404281e482fb213c0ca4133826605f40cac00b03e105f60b2884f026904ce0be820d06b603540f6812103ee06242d781c5006e07c4004813326e610d40e9417d806e065206ac17d05f603540cac389005a04d20bec00b026a05f412d845d05f6074a08bd3030eaa02f408b40d5832a4ad409a80d5041a214c57f419581aa0834101813482fb214c09ac1eb00162d240ca8b03089a04040b980090b5e04dc0e2862f02fa06e48f2879d0f5e04d445b417d80162d2408085af038a18bc0b98009032a2c0c56480c300de20740be855d010a2cfa0e9c21f0201065606a81eb0016074c564828302ca0a1400481f5078a0f64232819516610a16141817302c9074e06a800b01fa040206acc0703a6035408042838fc609fe005810084b702e45874241896e01ba101c85102cb002c0b285a50201059608080030422108c4ef8b108207011453d816481a70b4c16040c38e0622fc3e985ff0b7602f43df80d30205004e03780c3149e0c4400984d709a212b476a8e9105b6396a025c04b048215bc26884d704063b9a00ac01504b5015e00a8056814f005405341b7802a06da05ac015016909b600a826c8467005411941cd802a07320c6c015031900d600a8034805b00540164113802a044a13dc0150cf5015600a8054802300540084277802a1a72134c01504d1089600a8224837f00540df41d5802a0752139c015135d08be00a822e804700540114271802a50ba137c015132d099e00a85b084570054115425f802a322a12cc0150a89092600a8436848b005429a423f802a4a8a11dc015182508de00a8ccc845b00544c54229802a30ca111c01506a107d600a81f4842f005467f4213802a30b2108c015163d083600a8af483ef005458241f1802a2c720f7c015162d07b600a8aa483d7005459041e9802a35220f3c015185d079600a8b1883c700546a341df802a35320e8c0151a95070e00a8d54837700546a84197802a355a0c3c015175d061600a8c308303005461b417f802a2e220bdc015171905de00a8b8e82eb00545c54171802a2d6a0b7c0151a3d05b600a8c2082d7005468e4165802a333a0b0c01515c9055600a8b74829f00545f0411f802a2f7a058c01517c502ae00a83f68127005467e407f802a354a022c0151a41008600a8cfa800300840008629008a1ac439d83471321011601080010c52188c30e85830ef2212406e82f30d721242010c0450a160d54022850b00021cec01086a4808b000431486270c46) (ReplayFast.packedGroup 6 0x1082016c00d043e003c1f683d9004e073c01c4011801e02f419b400d801a05cc1c985cb00221ffc01787bf0eca290c981861b005a00c4115402d805e1d941c98a430ffe113409587d31cea01bc4378129282201cc0ee8029801e0022008c393001a113409580290fa639d410f80030df20f9c38286ed0fee0fbc1f1802d068a1d843b4876f093a0824227803b2276410c868913503160dc441281cf0222502c5b5400d82e600a43e98e750726171400886f907ce1c143fb83ef07c61dbc0168769089e00ec135818b06e20804a05848b027a089400640118726172c01787652606186c008803183460022008c0fd005e1d9498183930ffe1ebc0b980290fa639d4037874f006200d400781bd00321e2c97c80ed06fa00440f381810426061c0b6808d030900d60fa8054806318942e392f703ea2bf2017c7ff0f7e04ec3b08474805b1fdc1b3849d014d00a694a87650fa61d8434583670275009621184291a590006007800700021a941aa8549133e178200ec1c3084e05aa008c1f904c627741288e94801f009400793f513be1dcc0df400f80224bac3738025001e048400180130ae21f7c57e89911e21004e0898159036d00460078121004a1b9c2d7849d07b211943d787bf073a2f6c12284750c36189497c8afd00f204a4078931100c9003e1a6801107de00943e9803f0ec21d9409d86e700260ddc00381ff076e0dbca2d87730ef21d54061823305ea16bc04092eb064e068497c80eb001e00b40378173003a08740148b6b0cd2045c66f4029805a10a40a2806d02a900760378031003a19e41308565085205fa00ec01d00da22644618264801f142c1f78035053200b403783270476003c018831f04e2234c2148955189e312c6608c44801f00b4285806f07de003c170805708522dac6248117189d003e00780291cba00bc7ca402989a6134472d4013804a1f4c01f87610eca0dbc3b98779069a030c1f785af0dce087c01c83cd0d7600040d7801280230d3401e95ff002200a201fd57f0072212a014d2eb0dce0d34aff80ab015e000c11a80290bea17843b9877d0efe16a416d85ed01363dec7bc8efb1efe090c027403d869a020497586e707e600fcaff8011007a000c2a5823704ce087479e82e121c500f6373834d0a164bac001803d0efa1dfc64e853909ea041431e806e807f0d34aff80aa807b028c3734025839e009201ac4f5009601ba012c025018a06847508686804b00948e185d715fa5744373834d238603d40af8ea10342249c04a82eb0baa172c285853d09e100963bf80f50efe1df41a680e108ee3a8423881a12386057c32390850b961754513400180021522003c581000e192c01281990a5a14bc4cf80430a0a19141a683770d0e08f412b80f6804b000432580250b0606a41b8837d0d72113c0ae402580022d72003c03f000e0f6c322800707b6160c07780ed0031001e01a864b034e03b40d4803f023a00f403e808b004a267c2838007136100f632581a9025a047401a81a701da24dc906841d0a5e15d42b340358c9606a40d380df01d600fc1609327023a1074322402d84fa0022015c3cf1a5d00660d08005007a00ac0c581a7024600b40cd801901b64fea016c123023a00f4029868d2a7a15b4343402b800a00ac02981a115fa19d416086a500920df41b886b30866113c122402b8342001401e8afd0056002407c8587024619940398059005a13ec3bd877109d61262016c35506fa0dc410a802d0eea4c0c9678844805b113c3c2402b83420a342ba820a804f06841bb828d000a06841bb86a5004e00641aa871f192a00b415b4027800a068401e811d06ee1a943468c95011e02542c380f8800b001401b81a1004e0022002c0370342001408e8129018e0022002c02b000a06840918377051a00b60308121015500ae002803703420ddc00dc35523b61a92002c02d006e00ac0d0801b025a00d4024959d00ba00141aa837d238a416c73d905d20a23c54816904320aa20ac1238519188900d60d08129006e002407d801b15fa00d411f89fb058100b6016807103420edc094811d003600dc02f80c700b600e411f804d07422744a2f860e80bf00b403881a1076e04a400d8037006a0136160956d076e013201ac0a523b6170402f837106a900b6038806303420edc0948123023a04b400d8037005600b49de80490c9600141aa91c50012031c1aa837d006e02147428a151cfe393c28c8034810b10d41db80bb04ba02142378a72810b08a40b8821303ce061c0a885b50369001601b85a90ace0012038c1a1006e01c4042804880e300dc0d08071010b19d4041cea1001101c601b81a1076e016c03840639cf20edc00d803700c60174815824b0092102c820838d08b602b2024c1a10d4a0dc4024405d83420174118867507460122031c1a1076e00dc02d806300ba19d40384063834200dc02d860f06e241041db8e790252006c815838d049602b40318071809a0b02031c0a5248e081402fc039047e04ba02dc551058215d4352404d95fa2d740d0800506e2159c024801b006e00b40268085025204743b882450382033c2c58ea11d261a1a026c1a1025a04a45ae95c9000a0dc41be804d0f36101c4fd859c809b17242e995568093018c9de400583420014091812d003600dc015802d0d4a19d402f805b23b6102c1c086af0092))) (q (ReplayFast.packedGroup 6 0x7c134800d046e05ac00881890006070c41088290012073401380010016078c0259467018213fc00d402380520034007801f038605ac0088009004e00040f18019079206ac02584ff00de077c0118a62803f00a4226812b000a410c00f81e10011007e002812b089a410c00681d9003e00ac133800f002a06240168d91000611a45d481f52b7e100c265806f00ce043497c85872af2034c07b87650ede492c0a1402b801a003c0168d910006009400a844d025611a40028b4f016e44c41aa84fb047a4dac147806702d2100c0918ba8803f0034007802d1b22000c01281d9002a113423480051a2a4b2c09c87cf1146239c1cc80390cd210cc21c8266801f0034007801f03b2047a00fc45d01520022007c00d046e048440c8005035a00ac01784490272007c004800f009201fc02087cf0062176c01e87550eca034403780010e0e022c489899d12824d1c14a80472b924e4c25f823880930024007801f005604840028003085202dc19f843909f6093201fc06f004601ac0ef403d801a08dc06081ad024200fc4a0806f0bd60134000804a803f007c004402f8d86008200fc02b035a0484002800d001e007c0178041006300c40f1402f801a08dc06082670242001410e85db1146239caea807f025611347e9945921a100ae0d6800d046e04840e18d911a2a04e401582672baa00244758041100e168c6c3402b80560004004402b801a070c0018469035a08dc090800500960024020849f1b0e2ea406082a100de4a9c41a4005800a0022008c00d002202c200ac00d005a0672009c84f02dd0046008814e801700340bb8175109e05ea002c015001a000c007800b0242472c015801307aa0012015c00d00160004025800f0242009c11b91cb002a00bc01681d9019600ac0c48433073600d46c3806900de161c02480f7089e0de4307403590aa014a017c00d00160004025802f0c62472c0078121004e010c2b08237002a0f541eb800504f600d4427818c806b053c4c3817a805f003400580010096000c0078121004e08dc8e581c302d6078c08f82691052208427f818901820f5c0ba951f00370a8432e806f0eaa161c024400b80060054006802f003600d40e1816b084e002a01ac02f002a0034005801b000600bc0068037109e085c022802f0006003c0068237088600d401c81d5030607ca01ac1cf029600d4160403782de109c0cb401b805e000c00a800d005a0694005c00f2bfe002c055807506aa13ec275823d068e0a4400d8467006e073c01f402f801a08dc2708041007a076402a802f1b0e00c64288d84805f0034000804b046e000c00784e1008200f40ec805508d2064440c8015076e030401788511a2a1f3c09c85db1146229447389292baa0e5c1cc87b704ce0d4c10d806f08421c1c48982910b721792000c581000100be00684e1007a076411b80c10006003c0208055025611a40c888191a2636442ed8429114a57fc4af802f01560a64154833f06421d54018405590aa214c13c8d7f00a7115c6c4403d801a13840208237007a010c0278093029e176c13c80c10b6a012a027c00d09c2003c0208043046e064442785e7031a085c05894d90f9e04e422480c100960134037830902ee16d49e6404d896e1842021c1d1109e07a201ec00d09c2010403f803d03c50106007820f0ed24f0c2bb83ad01ce00fc3c4831d0ba631dc11e403d8042003411b811f08920304b05800d046e03040108449027219443e7800303862094414819110320edc45088a3114a1bac4ad88e712520e5c1cc83530436097c210803d0a9e276c1f584cf03be16842c7849510c22674120403d8006070c412800f002a003401e81e1021e194c044855d00964a84037403d8042179444a8174802b01040908009004e0f5c00a4027801e1da49e1822d0aee1e243538106802b002402091cb0006003c090800d046e010c2c3808b0002099c0138013019610cc21a803d073601243aa8bdb02ae113c2ca81c906f20d5435280bf0ede0a6431681b3002a04ac01681d90056062425a80c11b0e06c46c44015801a012c13d80150b1e013403f856103d10136001818d1042213c0ba81e304a6047a024d5790f16205440b83de80870024020800f024200341ea8a170086000402491a5009a1e34352837906d61acc227404d8ede0ee2024c3d5001e55e4ae387890f160c742c4867280874b940134041801a08dc004800f076e0124021828b050209d4045807b07d60f6c020878b01c603b47db4041801e4f0c352871f00de019c00687710da20004b1b850d009601342b2804109d60884219834702ae16544ed860504b2176424b822723263ff48a691fd21ed01363b8875500de0034026802300fe078c02080d709d6077c0ab89da809b00340268d151752361c6c885ef026e2e640ad404d90a200b46c292a70952362a025c26f009635f44288d7a809721545dd4043801a010a024c009001e00341aa828100873254055403d84ea266201ac53f2bae1a92018c71f056e1784275866a805b000c4288853084a34aa008c84f023d003600485af001a0fb41ec8173043e1f4c001800f01020bd4008806f005a4a5440c81910eaa1d843b2868b06de0d9c3fe85c500c2009c017851b0a5603742058a1726c618b40cf80f7070a15743b8809f04da11ac08b810b103a311a017c6a506d6) (q (ReplayFast.packedGroup 4 0x8dc0038011001200040258631002a010c2b0801b006e213c02289870016005c24f83090376099c1d4806e803700440608007001a048402781db0125005601381210081003e0068237000e0014001846902561134429885500ee410c0078423002a048422e81d90122012c01a80410011003e006800710a608dc00781d9001200040258035041e009a007c0050035001e00280070052003c00dc12b089a410c0e78008801f001c001800f003600a412a801d003e020c118401f801a01fc0038003001e006c01481c304aa008400e82670782097c413800521c62d74004804b039e008a00ec00f0006006c00680290196001c12a818b000a02dc08a801d051e1bc41d388450fb20d1c9fe80d90e52058a00ec003001e006c00681c3016e05ac003802904aa008411b844300fe1f3c4128005043600740af822f001617bc09b803311d6238c02889950fea1b6c90a8296803b003c001801b005202dc307401b804a0072003c029001e007c00681c30006209c003804b00360024011c0270342078c00c83c90356043427f803e8037003c00f816b0022006c0108445001a070c0018825084e01fc96588a312b6225c47381cd0016525c48780330db6019c127821b0bca099a003c01f001e070c001816b084e2d741aa80070011006e0118029001e) (ReplayFast.packedGroup 3 0x21c1dd8029001e000c008800d046e001c0048001002a010c025801b018216d49a480130205000e00180050016005c839801d102a1f64422802100310076002801720e6000c005800d003210e405b8a1106fd006600481cf0031005e001800b002e117c00f81090039007e00280030016005c22f88150fb2211400f945b004302dc08a401f902a1f6442280050006002c00b845f001a007c08a803b027e099a00fc371003b122c0044017819610ca005c45d086613ac10a8354800700240038003001a003c00582b9006e213c0a481cf08e200640d083c90296012c50482730395002e001800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38498 : (runProg 6 (evenMask 217) (s38498,get4 s38498 0) p38498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h78 h81 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3101 u128 128),(R (R Z7179 u16 16) u94 94),(R u1 Z3 1)⟩,⟨(R Z904 u26 26),Z4288,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1472,Z5320,Z1472,Z1472⟩,⟨(R u107 Z2277 107),Z6422,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z177,Z3376,Z7407,Z177⟩,⟨Z1029,Z4724,Z1029,Z1029⟩,⟨(R (R Z1673 u94 94) u128 128),Z5465,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6773 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3604,Z7568,(R u1 Z420 1)⟩,⟨Z1154,(R Z4846 u8 8),Z1154,Z1154⟩,⟨(R u45 Z1905 45),Z5675,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2669,(R Z6897 u70 70),Z2669,Z2669⟩⟩,⟨⟨Z616,Z3823,(R Z7782 u94 94),Z616⟩,⟨(R (R u90 Z1355 90) u94 94),Z5000,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u120 Z2091 120),Z5838,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2885 120),(R Z6999 u70 70),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3162 64),(R Z7297 u16 16),(R u65 Z30 65)⟩,⟨Z958,(R Z4388 u87 87),Z958,Z958⟩,⟨(R Z1517 u94 94),Z5363,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),Z6522,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3462,Z7430,(R u1 Z206 1)⟩,⟨Z1064,(R Z4769 u8 8),Z1064,Z1064⟩,⟨Z1769,Z5486,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6798,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3675,(R Z7602 u94 94),(R u78 Z496 78)⟩,⟨Z1172,(R Z4866 u8 8),Z1172,Z1172⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6932 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z3868,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1392,Z5037,Z1392,Z1392⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨Z2958,(R Z7028 u70 70),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3252 127),(R Z7332 u16 16),(R u65 Z65 65)⟩,⟨Z992,Z4536,Z992,Z992⟩,⟨Z1580,Z5392,Z1580,Z1580⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6634,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z320,Z3506,(R Z7459 u94 94),Z320⟩,⟨Z1099,(R Z4792 u8 8),Z1099,Z1099⟩,⟨(R u107 Z1827 107),(R Z5532 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),Z6827,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3724,(R Z7654 u94 94),(R u107 Z551 107)⟩,⟨(R u120 Z1240 120),(R Z4889 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2018,Z5765,Z2018,Z2018⟩,⟨Z2770,(R Z6953 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z767,(R Z4020 u8 8),Z767,Z767⟩,⟨Z1422,Z5217,Z1422,Z1422⟩,⟨(R u43 Z2224 43),(R Z6074 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2988 90),Z7083,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,(R (R Z7363 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z1008,Z4612,Z1008,Z1008⟩,⟨(R Z1619 u87 87),(R Z5426 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2483 u111 111),(R Z6727 u70 70),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z385,Z3559,Z7526,Z385⟩,⟨Z1115,(R (R Z4814 u8 8) u87 87),Z1115,Z1115⟩,⟨Z1863,(R Z5572 u87 87),Z1863,Z1863⟩,⟨(R Z2649 u56 56),Z6857,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z596,Z3773,(R Z7737 u94 94),Z596⟩,⟨(R u90 Z1283 90),Z4949,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2051,Z5797,Z2051,Z2051⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z6974 u70 70),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u78 Z814 78),Z4116,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1448,Z5274,Z1448,Z1448⟩,⟨(R u43 Z2245 43),(R Z6314 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),(R Z7128 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3105,(R Z7206 u94 94),(R u1 Z11 1)⟩,⟨(R Z908 u26 26),Z4324,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1490,Z5325,Z1490,Z1490⟩,⟨(R u45 Z2298 45),Z6438,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z185,Z3390,(R Z7414 u94 94),Z185⟩,⟨Z1033,(R (R Z4737 u8 8) u87 87),Z1033,Z1033⟩,⟨(R (R Z1677 u94 94) u128 128),Z5470,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2515 113),Z6779,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3616,Z7573,(R u65 Z440 65)⟩,⟨Z1158,(R Z4851 u8 8),Z1158,Z1158⟩,⟨(R u109 Z1930 109),Z5684,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R (R Z6908 u70 70) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u45 Z634 45),Z3842,(R Z7789 u94 94),(R u45 Z634 45)⟩,⟨Z1360,Z5013,Z1360,Z1360⟩,⟨(R u120 Z2095 120),Z5850,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7004 u70 70) u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3174 64),(R Z7303 u16 16),(R u1 Z36 1)⟩,⟨Z970,(R Z4412 u87 87),Z970,Z970⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨(R u109 Z2327 109),Z6550,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3467,Z7445,(R u65 Z237 65)⟩,⟨Z1076,(R Z4776 u8 8),Z1076,Z1076⟩,⟨Z1775,Z5492,Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3684,Z7623,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1202,(R Z4871 u8 8),Z1202,Z1202⟩,⟨Z1986,Z5726,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z6936 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3881,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1404,Z5049,Z1404,Z1404⟩,⟨Z2201,Z6006,Z2201,Z2201⟩,⟨(R Z2972 u26 26),(R Z7054 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨Z88,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7339 u16 16),Z88⟩,⟨Z996,Z4560,Z996,Z996⟩,⟨Z1589,Z5401,Z1589,Z1589⟩,⟨(R u109 Z2363 109),Z6674,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z331,Z3521,Z7479,Z331⟩,⟨Z1103,(R Z4797 u8 8),Z1103,Z1103⟩,⟨Z1840,(R Z5544 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3741,(R Z7658 u94 94),(R u107 Z558 107)⟩,⟨Z1244,(R Z4896 u8 8),Z1244,Z1244⟩,⟨Z2026,Z5771,Z2026,Z2026⟩,⟨(R u120 Z2774 120),(R Z6961 u70 70),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4040 u8 8),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1432,(R Z5224 u87 87),Z1432,Z1432⟩,⟨(R u107 Z2229 107),(R Z6094 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2992 90),Z7092,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨Z150,Z3326,(R (R Z7367 u16 16) u94 94),Z150⟩,⟨Z1017,Z4632,Z1017,Z1017⟩,⟨(R u64 Z1629 64),Z5445,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2490 49),Z6738,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z389,Z3577,(R Z7532 u94 94),Z389⟩,⟨Z1134,(R (R Z4818 u8 8) u87 87),Z1134,Z1134⟩,⟨Z1879,Z5653,Z1879,Z1879⟩,⟨(R Z2653 u56 56),Z6869,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z603,Z3795,Z7750,Z603⟩,⟨(R Z1306 u81 81),Z4957,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2075 u8 8) u56 56),Z5805,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z6978 u70 70),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u78 Z818 78),Z4208,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u90 Z1452 90),Z5286,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2249 43),Z6358,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3059 64),(R Z7137 u94 94),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3139 109),Z7234,(R u65 Z19 65)⟩,⟨(R u90 Z923 90),Z4332,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1506,(R Z5337 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2308 45),(R Z6458 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z189,Z3418,Z7418,Z189⟩,⟨Z1038,(R Z4742 u8 8),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5475,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6786,Z2522,Z2522⟩⟩,⟨⟨Z474,Z3637,(R Z7588 u94 94),Z474⟩,⟨Z1162,(R Z4856 u8 8),Z1162,Z1162⟩,⟨Z1944,Z5696,Z1944,Z1944⟩,⟨(R u49 Z2688 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3848,Z7813,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1371,Z5022,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5866,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2895 49),(R Z7011 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3201,(R Z7312 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z983 u81 81) u87 87),Z4488,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5376,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),(R Z6574 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3493,Z7450,(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z4781 u8 8),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1781,Z5500,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3694,Z7644,Z512⟩,⟨(R Z1222 u8 8),(R Z4877 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z1993 u70 70),Z5753,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2756 u56 56),(R Z6941 u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z3976 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1410,Z5203,Z1410,Z1410⟩,⟨Z2206,(R Z6030 u70 70),Z2206,Z2206⟩,⟨Z2978,(R Z7060 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3277 64),(R (R Z7353 u16 16) u94 94),(R u1 Z102 1)⟩,⟨Z1000,Z4580,Z1000,Z1000⟩,⟨(R u127 Z1602 127),Z5415,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6716 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z344,Z3540,Z7502,Z344⟩,⟨Z1107,(R Z4803 u8 8),Z1107,Z1107⟩,⟨Z1849,(R Z5554 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z3760,Z7673,Z573⟩,⟨(R Z1248 u87 87),Z4925,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2041,Z5777,Z2041,Z2041⟩,⟨Z2779,(R Z6965 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z806 78),Z4080,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1439 u26 26),Z5248,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2234 107),Z6182,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7104,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3351,(R Z7377 u16 16),(R Z163 u8 8)⟩,⟨Z1021,Z4656,Z1021,Z1021⟩,⟨(R u64 Z1638 64),Z5449,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2495 49),Z6743,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z399,Z3585,(R Z7536 u94 94),Z399⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z4824 u8 8) u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1884,Z5661,Z1884,Z1884⟩,⟨(R u120 Z2661 120),Z6876,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z608,Z3810,(R Z7772 u94 94),Z608⟩,⟨(R u90 Z1341 90),Z4963,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2081 120),Z5817,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2869 120),(R Z6986 u70 70),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z822,Z4224,Z822,Z822⟩,⟨Z1457,Z5305,Z1457,Z1457⟩,⟨(R u107 Z2269 107),Z6378,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3070 64),(R Z7141 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u109 Z3147 109) 127),(R Z7261 u94 94),(R u65 Z24 65)⟩,⟨(R Z932 u81 81),Z4360,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1513 u94 94),Z5357,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2315 109),Z6494,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z193,Z3436,(R Z7425 u94 94),Z193⟩,⟨Z1042,(R Z4746 u8 8),Z1042,Z1042⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3654,(R Z7598 u94 94),(R u78 Z486 78)⟩,⟨Z1166,(R Z4861 u8 8),Z1166,Z1166⟩,⟨Z1962,Z5708,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z6924 u16 16) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3860,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨Z2155,(R Z5965 u16 16),Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z7018 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3208 u94 94) u128 128),(R Z7320 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z4516,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1574,Z5382,Z1574,Z1574⟩,⟨(R u45 Z2337 45),(R Z6586 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3500,(R Z7455 u94 94),(R (R Z273 u8 8) u14 14)⟩,⟨Z1095,(R Z4788 u8 8),Z1095,Z1095⟩,⟨(R u43 Z1793 43),(R Z5522 u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),Z6821,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3715,Z7648,(R u43 Z531 43)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4883 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1997,Z5758,Z1997,Z1997⟩,⟨(R u120 Z2762 120),(R Z6946 u70 70),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z752,(R (R Z3996 u8 8) u87 87),Z752,Z752⟩,⟨Z1418,Z5213,Z1418,Z1418⟩,⟨(R u43 Z2216 43),(R Z6054 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2984,Z7069,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,(R Z7357 u16 16),(R u65 Z118 65)⟩,⟨Z1004,Z4592,Z1004,Z1004⟩,⟨Z1610,(R Z5422 u87 87),Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R (R Z6722 u70 70) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z350 u87 87),Z3547,Z7507,(R Z350 u87 87)⟩,⟨Z1111,(R Z4807 u8 8),Z1111,Z1111⟩,⟨Z1858,(R Z5563 u87 87),Z1858,Z1858⟩,⟨Z2626,(R Z6851 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z589,Z3765,Z7719,Z589⟩,⟨(R Z1276 u26 26),Z4940,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2047 u111 111),Z5790,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6969 u70 70),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z810,Z4096,Z810,Z810⟩,⟨(R u90 Z1443 90),Z5263,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6258 u16 16) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7115,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3359,Z7401,Z172⟩,⟨Z1025,Z4684,Z1025,Z1025⟩,⟨Z1656,Z5459,Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R Z6767 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z403 u70 70),Z3598,Z7547,(R Z403 u70 70)⟩,⟨Z1150,(R Z4841 u8 8),Z1150,Z1150⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨(R u120 Z2665 120),(R Z6889 u70 70),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z612,Z3816,(R Z7777 u94 94),Z612⟩,⟨(R u90 Z1348 90),Z4992,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u120 Z2087 120),Z5826,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2876 120),(R Z6995 u70 70),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4248,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1466,Z5316,Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,Z7149,Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3102,(R Z7181 u16 16),(R u1 Z4 1)⟩,⟨(R Z905 u26 26),Z4296,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1474,Z5321,Z1474,Z1474⟩,⟨(R u107 Z2278 107),Z6426,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z178,Z3378,Z7411,Z178⟩,⟨Z1030,(R Z4734 u8 8),Z1030,Z1030⟩,⟨(R (R Z1674 u94 94) u128 128),Z5466,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6774 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3612,(R Z7569 u94 94),(R u1 Z423 1)⟩,⟨Z1155,(R Z4847 u8 8),Z1155,Z1155⟩,⟨(R u109 Z1918 109),Z5678,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2671 120),(R Z6904 u70 70),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z617,Z3824,(R Z7783 u94 94),Z617⟩,⟨(R (R u90 Z1356 90) u94 94),Z5007,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u120 Z2092 120),Z5841,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7001 u70 70) u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3169 64),(R (R Z7298 u16 16) u94 94),(R u65 Z32 65)⟩,⟨Z959,(R Z4392 u87 87),Z959,Z959⟩,⟨Z1521,Z5367,Z1521,Z1521⟩,⟨(R u109 Z2324 109),Z6526,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,Z7432,(R u65 Z231 65)⟩,⟨Z1065,(R Z4772 u8 8),Z1065,Z1065⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3680,(R Z7603 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1173,(R Z4868 u8 8),Z1173,Z1173⟩,⟨Z1980,Z5720,Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R Z6933 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z3874,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1397,Z5042,Z1397,Z1397⟩,⟨Z2177,(R Z5994 u94 94),Z2177,Z2177⟩,⟨(R Z2968 u26 26),(R Z7029 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3255 127),(R Z7333 u16 16),(R u65 Z69 65)⟩,⟨Z993,Z4544,Z993,Z993⟩,⟨Z1583,Z5394,Z1583,Z1583⟩,⟨(R u109 Z2360 109),Z6638,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3512,Z7464,(R Z323 u8 8)⟩,⟨Z1100,(R Z4793 u8 8),Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R Z5537 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),(R Z6830 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3733,(R Z7655 u94 94),(R u107 Z554 107)⟩,⟨Z1241,(R Z4891 u8 8),Z1241,Z1241⟩,⟨Z2020,Z5766,Z2020,Z2020⟩,⟨(R u120 Z2771 120),(R Z6954 u70 70),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4024 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1423,Z5219,Z1423,Z1423⟩,⟨(R u43 Z2225 43),(R Z6078 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,Z7085,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R (R Z7364 u16 16) u94 94),(R u65 Z130 65)⟩,⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1625,(R Z5428 u87 87),Z1625,Z1625⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z6732 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z386,Z3572,Z7527,Z386⟩,⟨Z1122,(R (R Z4815 u8 8) u87 87),Z1122,Z1122⟩,⟨Z1870,(R Z5578 u87 87),Z1870,Z1870⟩,⟨(R Z2650 u56 56),Z6858,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z597,Z3774,(R Z7738 u94 94),Z597⟩,⟨(R u90 Z1284 90),Z4954,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,Z5799,Z2054,Z2054⟩,⟨(R u120 Z2816 120),(R Z6975 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u78 Z815 78),Z4192,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1449,Z5275,Z1449,Z1449⟩,⟨(R u43 Z2246 43),Z6334,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3052,Z7129,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3115 45),Z7215,(R u1 Z12 1)⟩,⟨(R u90 Z920 90),Z4328,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1503,(R Z5330 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z186,Z3412,Z7415,Z186⟩,⟨Z1035,(R Z4739 u8 8),Z1035,Z1035⟩,⟨Z1678,Z5471,Z1678,Z1678⟩,⟨(R u113 Z2516 113),Z6781,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,Z3620,Z7574,Z455⟩,⟨Z1159,(R Z4852 u8 8),Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z5685,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,(R Z6912 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3843,(R Z7791 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1361,Z5016,Z1361,Z1361⟩,⟨Z2097,Z5854,Z2097,Z2097⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7005 u70 70) u94 94),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3176,(R Z7308 u16 16),(R u1 Z37 1)⟩,⟨Z971,(R Z4416 u87 87),Z971,Z971⟩,⟨(R (R Z1540 u14 14) u26 26),Z5373,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6554,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,Z7447,(R u65 Z239 65)⟩,⟨Z1077,(R Z4777 u8 8),Z1077,Z1077⟩,⟨Z1778,Z5494,Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3686,Z7628,(R u78 Z503 78)⟩,⟨Z1203,(R Z4873 u8 8),Z1203,Z1203⟩,⟨Z1990,Z5744,Z1990,Z1990⟩,⟨Z2731,(R (R Z6937 u70 70) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z3889,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1407,Z5054,Z1407,Z1407⟩,⟨Z2202,Z6007,Z2202,Z2202⟩,⟨Z2973,(R Z7055 u16 16),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7340 u16 16),(R u1 Z89 1)⟩,⟨Z997,Z4564,Z997,Z997⟩,⟨(R Z1594 u63 63),Z5406,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6682,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z333,Z3522,Z7481,Z333⟩,⟨Z1104,(R (R Z4799 u8 8) u87 87),Z1104,Z1104⟩,⟨Z1841,(R Z5546 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z6843,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z559,Z3756,Z7663,Z559⟩,⟨(R u120 Z1245 120),(R Z4901 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2029,Z5772,Z2029,Z2029⟩,⟨(R u120 Z2775 120),(R (R Z6962 u70 70) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4044 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1433,(R Z5225 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z6118,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2993,Z7095,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z156,Z3328,(R (R Z7368 u16 16) u94 94),Z156⟩,⟨Z1018,Z4640,Z1018,Z1018⟩,⟨Z1630,Z5446,Z1630,Z1630⟩,⟨(R u49 Z2491 49),(R Z6739 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z396,Z3578,(R Z7533 u94 94),Z396⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4820 u8 8) u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1881,Z5655,Z1881,Z1881⟩,⟨(R Z2654 u56 56),Z6870,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z604,Z3797,Z7764,Z604⟩,⟨(R u90 Z1335 90),Z4959,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2077,Z5808,Z2077,Z2077⟩,⟨(R u127 Z2827 127),(R Z6979 u70 70),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u78 Z819 78),Z4212,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u90 Z1453 90),Z5298,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2250 43),Z6362,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3063 64),(R Z7138 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3141 109),Z7253,(R u65 Z20 65)⟩,⟨(R u90 Z924 90),Z4337,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1507,(R Z5338 u87 87),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z6466,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z190,Z3432,Z7419,Z190⟩,⟨Z1039,(R Z4743 u8 8),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5476,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6787,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3639,Z7592,(R (R Z480 u14 14) u26 26)⟩,⟨Z1163,(R Z4857 u8 8),Z1163,Z1163⟩,⟨Z1955,Z5699,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z6920 u16 16) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3854,Z7818,(R u109 Z657 109)⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5903,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7012 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3205 u128 128),(R Z7313 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u87 87),Z4496,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5377,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2332 45),(R Z6581 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3495,Z7451,(R Z270 u8 8)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z4782 u8 8),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1782,Z5501,Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3707,Z7645,(R u43 Z519 43)⟩,⟨(R Z1223 u56 56),(R Z4878 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1994 u70 70),Z5754,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2757 u56 56),(R Z6942 u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),(R Z3984 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1411,Z5206,Z1411,Z1411⟩,⟨(R u43 Z2211 43),(R Z6042 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2979 90),(R Z7061 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3280 64),(R Z7354 u16 16),(R u65 Z115 65)⟩,⟨Z1001,Z4581,Z1001,Z1001⟩,⟨Z1604,(R Z5419 u87 87),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6718 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3542,(R Z7503 u94 94),(R Z347 u87 87)⟩,⟨Z1108,(R Z4804 u8 8),Z1108,Z1108⟩,⟨Z1850,(R Z5557 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6848 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z579,Z3761,Z7683,Z579⟩,⟨Z1254,Z4926,Z1254,Z1254⟩,⟨(R Z2043 u111 111),Z5780,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2785,(R Z6966 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z807 78),Z4084,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1440 90),Z5253,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),(R Z6198 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7108,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3352,(R Z7383 u16 16),(R Z164 u8 8)⟩,⟨Z1022,Z4664,Z1022,Z1022⟩,⟨(R u64 Z1640 64),Z5451,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2496 49),(R Z6755 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z400 u70 70),Z3586,(R Z7537 u94 94),(R Z400 u70 70)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4838 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1885,Z5663,Z1885,Z1885⟩,⟨Z2662,Z6879,Z2662,Z2662⟩⟩,⟨⟨Z609,Z3811,(R Z7773 u94 94),Z609⟩,⟨(R u90 Z1342 90),Z4964,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2082,Z5820,Z2082,Z2082⟩,⟨(R u120 Z2870 120),(R Z6987 u70 70),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z823,Z4228,Z823,Z823⟩,⟨Z1458,Z5310,Z1458,Z1458⟩,⟨(R u107 Z2270 107),Z6386,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3071 64),(R Z7142 u94 94),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3150 109),(R Z7293 u16 16),(R u65 Z25 65)⟩,⟨Z936,Z4364,Z936,Z936⟩,⟨(R Z1514 u94 94),Z5358,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2316 109),Z6506,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3437,Z7426,Z194⟩,⟨Z1044,(R Z4748 u8 8),Z1044,Z1044⟩,⟨Z1755,Z5482,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6794,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3656,(R Z7599 u94 94),(R u90 Z488 90)⟩,⟨Z1167,(R Z4862 u8 8),Z1167,Z1167⟩,⟨Z1964,Z5709,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3861,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1387,Z5031,Z1387,Z1387⟩,⟨Z2172,Z5974,Z2172,Z2172⟩,⟨Z2942,(R Z7022 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3209 u94 94),(R (R Z7323 u16 16) u94 94),(R u1 Z45 1)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨Z1575,Z5383,Z1575,Z1575⟩,⟨(R u109 Z2356 109),(R Z6590 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3501,(R Z7456 u94 94),Z300⟩,⟨Z1096,(R Z4789 u8 8),Z1096,Z1096⟩,⟨(R u107 Z1815 107),(R Z5527 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z6823,Z2574,Z2574⟩⟩,⟨⟨(R u107 Z545 107),Z3716,Z7650,(R u107 Z545 107)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4884 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2006,Z5759,Z2006,Z2006⟩,⟨(R u120 Z2763 120),(R Z6947 u70 70),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z756,(R Z4008 u8 8),Z756,Z756⟩,⟨Z1419,Z5214,Z1419,Z1419⟩,⟨(R u43 Z2218 43),(R Z6058 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2985 90),Z7072,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,(R Z7358 u16 16),(R u65 Z125 65)⟩,⟨Z1005,Z4596,Z1005,Z1005⟩,⟨(R u127 Z1611 127),(R Z5423 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2476,(R Z6724 u70 70),Z2476,Z2476⟩⟩,⟨⟨(R Z351 u87 87),Z3553,(R Z7513 u94 94),(R Z351 u87 87)⟩,⟨Z1112,(R Z4808 u8 8),Z1112,Z1112⟩,⟨Z1859,(R Z5564 u87 87),Z1859,Z1859⟩,⟨Z2628,(R Z6852 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z590 u16 16),Z3767,(R Z7734 u94 94),(R Z590 u16 16)⟩,⟨(R Z1278 u26 26),Z4942,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2048 u111 111),Z5791,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u56 56),(R Z6971 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z811,Z4100,Z811,Z811⟩,⟨Z1444,Z5266,Z1444,Z1444⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z7119 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z173,Z3372,(R Z7402 u94 94),Z173⟩,⟨Z1026,Z4688,Z1026,Z1026⟩,⟨Z1657,Z5461,Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R Z6769 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3599,Z7552,(R Z405 u70 70)⟩,⟨Z1151,(R Z4842 u8 8),Z1151,Z1151⟩,⟨Z1889,Z5667,Z1889,Z1889⟩,⟨(R u120 Z2666 120),(R Z6891 u70 70),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z613,Z3817,(R Z7778 u94 94),Z613⟩,⟨(R u90 Z1349 90),Z4996,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2088,Z5829,Z2088,Z2088⟩,⟨(R u120 Z2878 120),(R Z6996 u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4256,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1467,Z5317,Z1467,Z1467⟩,⟨(R u107 Z2274 107),Z6410,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3094,Z7150,Z3094,Z3094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3103 u128 128),(R Z7182 u16 16),(R u1 Z8 1)⟩,⟨Z906,Z4308,Z906,Z906⟩,⟨Z1475,Z5322,Z1475,Z1475⟩,⟨Z2294,Z6430,Z2294,Z2294⟩⟩,⟨⟨Z179,Z3380,Z7412,Z179⟩,⟨Z1031,(R Z4735 u8 8),Z1031,Z1031⟩,⟨(R (R Z1675 u94 94) u128 128),Z5467,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6775 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7570,(R u65 Z434 65)⟩,⟨Z1156,(R Z4849 u8 8),Z1156,Z1156⟩,⟨(R u109 Z1924 109),Z5681,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2672 120),(R Z6905 u70 70),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z618,Z3825,(R Z7787 u94 94),Z618⟩,⟨(R (R u90 Z1358 90) u94 94),Z5009,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2093,Z5844,Z2093,Z2093⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7002 u70 70) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u64 Z3171 64),(R Z7301 u16 16),(R (R u65 Z34 65) u81 81)⟩,⟨Z960,(R Z4396 u87 87),Z960,Z960⟩,⟨Z1523,Z5368,Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z6534 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R Z7435 u94 94),(R u65 Z232 65)⟩,⟨Z1067,(R Z4774 u8 8),Z1067,Z1067⟩,⟨Z1772,Z5489,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3682,Z7608,(R u78 Z498 78)⟩,⟨Z1174,(R Z4869 u8 8),Z1174,Z1174⟩,⟨Z1981,Z5722,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6934 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z3875,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1400,Z5044,Z1400,Z1400⟩,⟨Z2178,Z6002,Z2178,Z2178⟩,⟨(R Z2970 u26 26),(R Z7032 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7334 u16 16) u94 94),(R u65 Z70 65)⟩,⟨Z994,Z4548,Z994,Z994⟩,⟨Z1584,Z5395,Z1584,Z1584⟩,⟨(R u109 Z2361 109),Z6646,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z328,Z3517,Z7474,Z328⟩,⟨Z1101,(R Z4794 u8 8),Z1101,Z1101⟩,⟨Z1833,(R Z5542 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3735,(R Z7656 u94 94),(R u107 Z556 107)⟩,⟨(R u120 Z1242 120),(R Z4892 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2021,Z5768,Z2021,Z2021⟩,⟨(R u120 Z2772 120),(R Z6959 u70 70),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4028 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1430,Z5220,Z1430,Z1430⟩,⟨(R u107 Z2226 107),(R Z6082 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2990 90),(R Z7086 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨Z139,Z3324,(R (R Z7365 u16 16) u94 94),Z139⟩,⟨Z1010,Z4624,Z1010,Z1010⟩,⟨Z1626,(R Z5429 u87 87),Z1626,Z1626⟩,⟨(R (R Z2485 u111 111) u128 128),Z6734,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z387,Z3574,Z7529,Z387⟩,⟨Z1125,(R (R Z4816 u8 8) u87 87),Z1125,Z1125⟩,⟨Z1875,(R Z5579 u87 87),Z1875,Z1875⟩,⟨(R Z2651 u56 56),Z6863,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z599,Z3793,(R Z7739 u94 94),Z599⟩,⟨(R u90 Z1286 90),Z4955,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,Z5800,Z2060,Z2060⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6976 u70 70),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u78 Z816 78),Z4196,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u90 Z1450 90),Z5280,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2247 43),Z6350,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3053 64),Z7130,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R u109 Z3134 109) 127),(R Z7218 u94 94),(R u1 Z14 1)⟩,⟨Z921,Z4329,Z921,Z921⟩,⟨Z1504,(R Z5332 u87 87),Z1504,Z1504⟩,⟨(R u45 Z2301 45),Z6450,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z187,Z3415,Z7416,Z187⟩,⟨Z1036,(R Z4740 u8 8),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5473,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6783,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3633,Z7576,Z459⟩,⟨Z1160,(R Z4853 u8 8),Z1160,Z1160⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨Z2681,(R Z6913 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3845,(R Z7792 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1362,Z5018,Z1362,Z1362⟩,⟨Z2102,Z5855,Z2102,Z2102⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7006 u70 70) u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3183,(R Z7310 u16 16),(R u1 Z38 1)⟩,⟨Z972,Z4472,Z972,Z972⟩,⟨(R Z1541 u26 26),Z5374,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩⟩,⟨⟨(R Z244 u70 70),Z3489,Z7448,(R Z244 u70 70)⟩,⟨Z1088,(R Z4778 u8 8),Z1088,Z1088⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R Z6809 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3688,(R Z7634 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1206,(R Z4874 u8 8),Z1206,Z1206⟩,⟨(R Z1991 u70 70),Z5745,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,(R Z6938 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z724,Z3892,Z724,Z724⟩,⟨Z1408,Z5193,Z1408,Z1408⟩,⟨Z2203,Z6014,Z2203,Z2203⟩,⟨Z2975,(R Z7056 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R Z3263 u111 111) 127),(R Z7345 u16 16),(R u1 Z91 1)⟩,⟨Z998,Z4568,Z998,Z998⟩,⟨Z1599,Z5409,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6694,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z335,Z3525,Z7489,Z335⟩,⟨Z1105,(R Z4801 u8 8),Z1105,Z1105⟩,⟨Z1844,(R Z5548 u87 87),Z1844,Z1844⟩,⟨(R u113 Z2604 113),Z6844,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z565,Z3758,Z7667,Z565⟩,⟨(R u120 Z1246 120),Z4921,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2032,Z5774,Z2032,Z2032⟩,⟨(R u120 Z2776 120),(R Z6963 u70 70),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z804 78),Z4056,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1434 u26 26),(R Z5230 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2232 107),Z6126,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,Z7097,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z161,Z3337,(R Z7372 u16 16),Z161⟩,⟨Z1019,Z4644,Z1019,Z1019⟩,⟨(R u64 Z1634 64),Z5447,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2492 49),Z6741,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z397,Z3581,(R Z7534 u94 94),Z397⟩,⟨(R Z1143 u94 94),(R (R Z4821 u8 8) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨(R u120 Z2659 120),Z6871,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z605,Z3799,(R Z7769 u94 94),Z605⟩,⟨(R u90 Z1336 90),Z4960,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u120 Z2078 120),Z5809,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u127 Z2830 127),(R Z6980 u70 70),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z820,Z4216,Z820,Z820⟩,⟨(R u90 Z1454 90),Z5301,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2251 43),(R Z6366 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3065 64),(R Z7139 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u109 Z3143 109) 127),(R Z7257 u94 94),(R u65 Z21 65)⟩,⟨(R u90 Z926 90),Z4348,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z6478,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3433,Z7420,Z191⟩,⟨Z1040,(R Z4744 u8 8),Z1040,Z1040⟩,⟨Z1731,Z5478,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6788,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3641,Z7593,(R (R Z484 u14 14) u26 26)⟩,⟨Z1164,(R Z4859 u8 8),Z1164,Z1164⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨(R u49 Z2699 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3858,Z7844,(R u109 Z659 109)⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5915,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7016 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3206 u94 94) u128 128),(R Z7315 u16 16),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u87 87),Z4504,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1572,Z5379,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R Z6582 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3496,(R Z7453 u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1093 u81 81),(R Z4784 u8 8),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1784,Z5506,Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6819,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3708,Z7646,(R u43 Z521 43)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4880 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z1995 u70 70),Z5755,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2759,(R Z6943 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R Z749 u16 16),(R Z3988 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1412,Z5210,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z6046 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),(R Z7062 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3283 64),(R Z7355 u16 16),(R u65 Z116 65)⟩,⟨Z1002,Z4583,Z1002,Z1002⟩,⟨(R u127 Z1605 127),(R Z5420 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2435,(R Z6719 u70 70),Z2435,Z2435⟩⟩,⟨⟨Z348,Z3545,Z7504,Z348⟩,⟨Z1109,(R Z4805 u8 8),Z1109,Z1109⟩,⟨Z1853,(R Z5560 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6849 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3762,(R Z7699 u94 94),(R Z587 u16 16)⟩,⟨Z1266,Z4935,Z1266,Z1266⟩,⟨(R Z2044 u111 111),Z5781,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,(R Z6967 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z808,Z4088,Z808,Z808⟩,⟨(R u90 Z1441 90),Z5256,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2239 107),(R Z6242 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R Z7109 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3353,(R Z7386 u16 16),(R Z166 u8 8)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨(R u64 Z1643 64),Z5452,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2499 49),Z6758,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3587,Z7544,(R Z401 u70 70)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4839 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1886,Z5664,Z1886,Z1886⟩,⟨Z2663,(R Z6886 u70 70),Z2663,Z2663⟩⟩,⟨⟨Z610,Z3813,(R Z7774 u94 94),Z610⟩,⟨(R u90 Z1343 90),(R Z4969 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u120 Z2083 120),Z5823,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2872 120),(R (R Z6992 u70 70) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z828,Z4236,Z828,Z828⟩,⟨Z1459,(R Z5313 u87 87),Z1459,Z1459⟩,⟨(R u107 Z2271 107),Z6394,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3076,(R Z7143 u94 94),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3151 109),(R Z7294 u16 16),(R u65 Z27 65)⟩,⟨Z941,(R Z4380 u87 87),Z941,Z941⟩,⟨(R Z1515 u94 94),Z5360,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2317 109),Z6514,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,Z7428,(R u1 Z195 1)⟩,⟨Z1057,(R Z4749 u8 8),Z1057,Z1057⟩,⟨Z1756,Z5483,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3671,(R Z7600 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1168,(R Z4863 u8 8),Z1168,Z1168⟩,⟨Z1970,Z5712,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z6927 u16 16) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z698 78),Z3864,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨Z2174,Z5978,Z2174,Z2174⟩,⟨Z2946,(R Z7023 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3210 u94 94) u128 128),(R Z7325 u16 16),(R u65 Z63 65)⟩,⟨Z990,Z4524,Z990,Z990⟩,⟨Z1577,Z5385,Z1577,Z1577⟩,⟨(R u109 Z2357 109),(R Z6594 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z315,Z3503,(R Z7457 u94 94),Z315⟩,⟨Z1097,(R Z4790 u8 8),Z1097,Z1097⟩,⟨(R u107 Z1818 107),(R Z5529 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6824,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z547 107),Z3719,(R Z7652 u94 94),(R u107 Z547 107)⟩,⟨Z1238,(R Z4886 u8 8),Z1238,Z1238⟩,⟨Z2012,Z5762,Z2012,Z2012⟩,⟨(R u120 Z2764 120),(R Z6949 u70 70),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z758,(R Z4012 u8 8),Z758,Z758⟩,⟨Z1420,Z5215,Z1420,Z1420⟩,⟨(R u43 Z2222 43),(R Z6062 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R Z7073 u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R Z7360 u16 16),(R u65 Z126 65)⟩,⟨Z1006,Z4600,Z1006,Z1006⟩,⟨(R u127 Z1614 127),(R Z5424 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2479,(R Z6725 u70 70),Z2479,Z2479⟩⟩,⟨⟨(R Z352 u87 87),Z3555,(R Z7522 u94 94),(R Z352 u87 87)⟩,⟨Z1113,(R Z4810 u8 8),Z1113,Z1113⟩,⟨Z1861,(R Z5567 u87 87),Z1861,Z1861⟩,⟨Z2642,(R Z6853 u94 94),Z2642,Z2642⟩⟩,⟨⟨Z593,Z3769,(R Z7735 u94 94),Z593⟩,⟨(R Z1279 u26 26),Z4946,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2049,Z5793,Z2049,Z2049⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z6972 u70 70),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z812,Z4104,Z812,Z812⟩,⟨Z1445,Z5268,Z1445,Z1445⟩,⟨(R u43 Z2243 43),Z6302,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7120,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z174,Z3373,Z7405,Z174⟩,⟨Z1027,Z4700,Z1027,Z1027⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3601,Z7553,Z406⟩,⟨Z1152,(R Z4843 u8 8),Z1152,Z1152⟩,⟨Z1890,Z5669,Z1890,Z1890⟩,⟨(R u120 Z2667 120),(R (R Z6892 u70 70) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z614,Z3818,(R Z7779 u94 94),Z614⟩,⟨(R u90 Z1353 90),Z4997,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u120 Z2089 120),Z5830,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2879 120),(R Z6997 u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4272,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1468,Z5318,Z1468,Z1468⟩,⟨(R u107 Z2275 107),(R Z6414 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3099 u128 128),Z7152,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u128 128),(R Z7193 u94 94),(R u1 Z9 1)⟩,⟨(R Z907 u26 26),(R Z4316 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1477,Z5324,Z1477,Z1477⟩,⟨(R u45 Z2297 45),Z6434,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z184,Z3388,Z7413,Z184⟩,⟨Z1032,(R Z4736 u8 8),Z1032,Z1032⟩,⟨(R Z1676 u128 128),Z5468,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2513 113),(R Z6777 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3614,Z7571,(R u65 Z437 65)⟩,⟨Z1157,(R Z4850 u8 8),Z1157,Z1157⟩,⟨(R u109 Z1925 109),Z5682,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2673 120),(R Z6907 u70 70),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u45 Z633 45),Z3830,(R Z7788 u94 94),(R u45 Z633 45)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5012,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u120 Z2094 120),Z5845,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2889 120),(R (R Z7003 u70 70) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3173 64),(R Z7302 u16 16),Z35⟩,⟨Z962,(R Z4404 u87 87),Z962,Z962⟩,⟨Z1528,Z5370,Z1528,Z1528⟩,⟨(R u109 Z2326 109),Z6542,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R Z7444 u94 94),(R u65 Z233 65)⟩,⟨Z1068,(R Z4775 u8 8),Z1068,Z1068⟩,⟨Z1774,Z5491,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3683,Z7619,(R u90 Z501 90)⟩,⟨Z1201,(R Z4870 u8 8),Z1201,Z1201⟩,⟨Z1983,Z5723,Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R Z6935 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z3878,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1403,Z5048,Z1403,Z1403⟩,⟨Z2179,Z6005,Z2179,Z2179⟩,⟨(R Z2971 u26 26),(R Z7044 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7337 u16 16),(R u65 Z71 65)⟩,⟨Z995,Z4556,Z995,Z995⟩,⟨Z1586,Z5397,Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6658,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z330,Z3519,Z7475,Z330⟩,⟨Z1102,(R Z4796 u8 8),Z1102,Z1102⟩,⟨Z1837,(R Z5543 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6839 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3737,(R Z7657 u94 94),(R u107 Z557 107)⟩,⟨(R u120 Z1243 120),(R Z4895 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2022,Z5769,Z2022,Z2022⟩,⟨(R u120 Z2773 120),(R Z6960 u70 70),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4032 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1431,(R Z5223 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2228 107),(R Z6086 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2991 90),Z7087,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨Z141,Z3325,(R (R Z7366 u16 16) u94 94),Z141⟩,⟨Z1016,Z4628,Z1016,Z1016⟩,⟨Z1627,Z5444,Z1627,Z1627⟩,⟨(R (R Z2486 u111 111) u128 128),Z6736,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z388,Z3575,(R Z7531 u94 94),Z388⟩,⟨Z1128,(R (R Z4817 u8 8) u87 87),Z1128,Z1128⟩,⟨Z1876,(R Z5584 u87 87),Z1876,Z1876⟩,⟨Z2652,Z6865,Z2652,Z2652⟩⟩,⟨⟨Z602,Z3794,Z7748,Z602⟩,⟨(R u90 Z1287 90),Z4956,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2074 u8 8) u56 56),Z5802,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u120 Z2819 120),(R Z6977 u70 70),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4200 u87 87),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u90 Z1451 90),Z5283,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2248 43),Z6354,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3057 64),Z7134,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3137 109),(R Z7229 u94 94),(R u1 Z18 1)⟩,⟨Z922,Z4331,Z922,Z922⟩,⟨Z1505,(R Z5335 u87 87),Z1505,Z1505⟩,⟨(R u45 Z2306 45),Z6454,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z188,Z3417,Z7417,Z188⟩,⟨Z1037,(R Z4741 u8 8),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5474,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6784 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z463,Z3635,(R Z7579 u94 94),Z463⟩,⟨Z1161,(R Z4854 u8 8),Z1161,Z1161⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3847,(R Z7794 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1365,Z5019,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5860,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,(R (R Z7007 u70 70) u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3189,(R (R Z7311 u16 16) u94 94),(R u1 Z39 1)⟩,⟨Z982,Z4476,Z982,Z982⟩,⟨(R (R Z1542 u14 14) u26 26),Z5375,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3491,Z7449,(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1089 u81 81) u87 87),(R Z4779 u8 8),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1780,Z5497,Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z6810,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3690,(R Z7643 u94 94),(R u90 Z505 90)⟩,⟨Z1212,(R Z4876 u8 8),Z1212,Z1212⟩,⟨(R Z1992 u70 70),Z5750,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2754,(R Z6940 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z746 u16 16),Z3962,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1409,Z5198,Z1409,Z1409⟩,⟨Z2204,Z6022,Z2204,Z2204⟩,⟨(R u90 Z2976 90),(R (R Z7059 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3276 64),(R Z7347 u16 16),(R u1 Z100 1)⟩,⟨Z999,Z4572,Z999,Z999⟩,⟨Z1601,Z5410,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6715 u16 16) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z341,Z3539,(R Z7492 u94 94),Z341⟩,⟨Z1106,(R Z4802 u8 8),Z1106,Z1106⟩,⟨Z1847,(R Z5549 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6845,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z567,Z3759,Z7669,Z567⟩,⟨(R u120 Z1247 120),Z4922,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2038,Z5776,Z2038,Z2038⟩,⟨Z2778,(R Z6964 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z805 78),(R Z4068 u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1435 u26 26),Z5247,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2233 107),(R Z6134 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R Z7098 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3339,(R Z7373 u16 16),(R Z162 u8 8)⟩,⟨Z1020,Z4652,Z1020,Z1020⟩,⟨Z1636,Z5448,Z1636,Z1636⟩,⟨(R u49 Z2494 49),Z6742,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z398,Z3582,(R Z7535 u94 94),Z398⟩,⟨(R Z1144 u70 70),(R (R Z4823 u8 8) u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1883,Z5660,Z1883,Z1883⟩,⟨(R u120 Z2660 120),Z6872,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z607,Z3800,(R Z7771 u94 94),Z607⟩,⟨(R u90 Z1337 90),Z4961,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2079,Z5814,Z2079,Z2079⟩,⟨(R u120 Z2867 120),(R (R Z6983 u70 70) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z821,Z4220,Z821,Z821⟩,⟨(R u90 Z1455 90),Z5304,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2252 43),Z6374,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3067,(R Z7140 u94 94),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u109 Z3145 109) 127),(R Z7258 u94 94),(R u65 Z23 65)⟩,⟨(R u90 Z927 90),Z4352,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1510,Z5353,Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z6486,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z192,Z3434,Z7424,Z192⟩,⟨Z1041,(R Z4745 u8 8),Z1041,Z1041⟩,⟨Z1742,Z5479,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6789,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3653,(R Z7597 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1165,(R Z4860 u8 8),Z1165,Z1165⟩,⟨Z1959,Z5705,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3859,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1383,Z5027,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5954 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7017 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3207 u94 94) u128 128),(R Z7317 u16 16),(R u1 Z43 1)⟩,⟨(R Z986 u81 81),Z4508,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1573,Z5380,Z1573,Z1573⟩,⟨(R u45 Z2335 45),(R Z6585 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3498,(R Z7454 u94 94),(R Z272 u14 14)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z4785 u8 8) u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),(R Z5521 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R Z6820 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3712,Z7647,(R u43 Z522 43)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4881 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨(R Z2760 u56 56),(R Z6944 u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z750,(R Z3992 u8 8),Z750,Z750⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z6050 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2983,(R Z7065 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z7356 u16 16),(R u65 Z117 65)⟩,⟨Z1003,Z4584,Z1003,Z1003⟩,⟨(R u127 Z1608 127),(R Z5421 u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u64 Z2449 64),(R Z6721 u70 70),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z349 u87 87),Z3546,Z7506,(R Z349 u87 87)⟩,⟨Z1110,(R Z4806 u8 8),Z1110,Z1110⟩,⟨Z1856,(R Z5561 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6850 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3763,(R Z7700 u94 94),(R Z588 u16 16)⟩,⟨(R Z1275 u26 26),Z4937,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2046 u111 111),Z5786,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6968 u70 70),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z809,Z4092,Z809,Z809⟩,⟨(R u90 Z1442 90),Z5258,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2240 107),(R Z6254 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),Z7110,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3357,Z7399,(R Z167 u8 8)⟩,⟨Z1024,Z4676,Z1024,Z1024⟩,⟨(R Z1646 u16 16),Z5454,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2502 49),(R Z6764 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3591,Z7546,(R Z402 u70 70)⟩,⟨Z1149,(R Z4840 u8 8),Z1149,Z1149⟩,⟨Z1887,Z5665,Z1887,Z1887⟩,⟨Z2664,(R Z6888 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z611,Z3814,(R Z7776 u94 94),Z611⟩,⟨(R u90 Z1347 90),Z4991,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u120 Z2085 120),Z5825,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2873 120),(R Z6994 u70 70),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4244,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1464,Z5315,Z1464,Z1464⟩,⟨(R u107 Z2272 107),Z6402,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3092,Z7147,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3158,(R Z7295 u16 16),(R u65 Z28 65)⟩,⟨Z957,(R Z4384 u87 87),Z957,Z957⟩,⟨(R Z1516 u94 94),Z5361,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,Z7429,(R u1 Z200 1)⟩,⟨Z1063,(R Z4768 u8 8),Z1063,Z1063⟩,⟨Z1768,Z5485,Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z6797 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3672,(R Z7601 u94 94),(R u78 Z492 78)⟩,⟨Z1170,(R Z4865 u8 8),Z1170,Z1170⟩,⟨Z1972,Z5714,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z710 78),Z3866,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1391,Z5036,Z1391,Z1391⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨Z2949,(R Z7027 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3250 127),(R Z7328 u16 16),(R u65 Z64 65)⟩,⟨Z991,Z4528,Z991,Z991⟩,⟨Z1578,Z5387,Z1578,Z1578⟩,⟨(R u109 Z2358 109),Z6630,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z318,Z3505,(R Z7458 u94 94),Z318⟩,⟨Z1098,(R Z4791 u8 8),Z1098,Z1098⟩,⟨(R u107 Z1819 107),(R Z5530 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6825,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3721,(R Z7653 u94 94),(R u107 Z548 107)⟩,⟨Z1239,(R Z4887 u8 8),Z1239,Z1239⟩,⟨Z2017,Z5763,Z2017,Z2017⟩,⟨Z2769,(R (R Z6950 u70 70) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z764,(R Z4016 u8 8),Z764,Z764⟩,⟨Z1421,Z5216,Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),Z7078,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,(R (R Z7362 u16 16) u94 94),(R u65 Z127 65)⟩,⟨Z1007,Z4604,Z1007,Z1007⟩,⟨(R u127 Z1617 127),(R Z5425 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6726 u70 70),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z384,Z3557,Z7525,Z384⟩,⟨Z1114,(R Z4811 u8 8),Z1114,Z1114⟩,⟨Z1862,(R Z5570 u87 87),Z1862,Z1862⟩,⟨Z2648,(R Z6854 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z594,Z3771,(R Z7736 u94 94),Z594⟩,⟨(R u90 Z1281 90),Z4947,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2050,Z5794,Z2050,Z2050⟩,⟨(R (R Z2812 u56 56) u63 63),(R (R Z6973 u70 70) u94 94),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z813,Z4112,Z813,Z813⟩,⟨Z1446,Z5272,Z1446,Z1446⟩,⟨(R u43 Z2244 43),Z6310,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7125,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨Z176,Z3375,Z7406,Z176⟩,⟨Z1028,Z4704,Z1028,Z1028⟩,⟨Z1668,Z5464,Z1668,Z1668⟩,⟨(R u113 Z2508 113),(R Z6772 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3602,Z7567,(R u1 Z414 1)⟩,⟨Z1153,(R Z4844 u8 8),Z1153,Z1153⟩,⟨(R u45 Z1892 45),Z5670,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z6896 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z615,Z3821,(R Z7780 u94 94),Z615⟩,⟨(R (R u90 Z1354 90) u94 94),Z4999,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2090,Z5835,Z2090,Z2090⟩,⟨(R u120 Z2882 120),(R Z6998 u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z883,Z4276,Z883,Z883⟩,⟨Z1471,Z5319,Z1471,Z1471⟩,⟨(R u107 Z2276 107),Z6418,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3100 u128 128),Z7168,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38498 ok38498)
