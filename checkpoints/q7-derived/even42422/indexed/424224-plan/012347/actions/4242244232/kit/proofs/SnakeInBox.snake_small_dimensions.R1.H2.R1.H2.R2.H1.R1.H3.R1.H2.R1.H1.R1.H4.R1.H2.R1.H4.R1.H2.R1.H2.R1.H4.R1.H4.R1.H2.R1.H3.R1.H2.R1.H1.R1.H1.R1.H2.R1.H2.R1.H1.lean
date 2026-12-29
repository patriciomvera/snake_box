import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31788 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33355323) (lf 3589) (lf 3589)) (node (lf 49100427) (lf 66684542) (lf 49100427) (lf 49100427)) (node (lf 14438937) (lf 30110433326) (lf 14438937) (lf 14438937)) (node (lf 114327) (lf 7330462833860620) (lf 114327) (lf 114327))) (node (node (lf 9808650761) (lf 208149) (lf 9808650761) (lf 9808650761)) (node (lf 8104385361822854) (lf 23393754136) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 66942623) (lf 8741142436823098) (lf 66942623) (lf 66942623)) (node (lf 65119) (lf 15964972306468) (lf 65119) (lf 65119))) (node (node (lf 21378702987) (lf 206151) (lf 21378702987) (lf 21378702987)) (node (lf 14641550861) (lf 14180660309020) (lf 14641550861) (lf 14641550861)) (node (lf 31329718921) (lf 14527762571272) (lf 31329718921) (lf 31329718921)) (node (lf 64869095) (lf 8315628480913444) (lf 64869095) (lf 64869095))) (node (node (lf 76309) (lf 211325) (lf 76309) (lf 76309)) (node (lf 91699) (lf 22565378088) (lf 91699) (lf 91699)) (node (lf 8389164252630158) (lf 16239307053064) (lf 8389164252630158) (lf 8389164252630158)) (lf 34288279215))) (node (node (node (lf 83591) (lf 33353327) (lf 83591) (lf 83591)) (node (lf 42286747) (lf 14038120552464) (lf 42286747) (lf 42286747)) (node (lf 95803) (lf 17066620911668) (lf 95803) (lf 95803)) (node (lf 56994505) (lf 12940773718030) (lf 56994505) (lf 56994505))) (node (node (lf 27022140041) (lf 220447) (lf 27022140041) (lf 27022140041)) (node (lf 14105727525) (lf 15413589082136) (lf 14105727525) (lf 14105727525)) (node (lf 36419) (lf 54041664) (lf 36419) (lf 36419)) (node (lf 51779) (lf 12942120613930) (lf 51779) (lf 51779))) (node (node (lf 7259959083209862) (lf 211285) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14911036967) (lf 32538652) (lf 14911036967) (lf 14911036967)) (node (lf 14649955909) (lf 14525085546532) (lf 14649955909) (lf 14649955909)) (node (lf 33481412297) (lf 8315628749348902) (lf 33481412297) (lf 33481412297))) (node (node (lf 14588969297028) (lf 42810398) (lf 14588969297028) (lf 14588969297028)) (node (lf 16017971) (lf 44073000) (lf 16017971) (lf 16017971)) (node (lf 28105874065) (lf 6626912288924680) (lf 28105874065) (lf 28105874065)) (lf 16808995413))) (node (node (node (lf 18098693) (lf 199555) (lf 18098693) (lf 18098693)) (node (lf 22051) (lf 17061789073424) (lf 22051) (lf 22051)) (node (lf 8809037429298330) (lf 17478939375668) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 38427) (lf 8316450161850382) (lf 38427) (lf 38427))) (node (node (lf 44898955) (lf 204075) (lf 44898955) (lf 44898955)) (node (lf 31317117577) (lf 39909400) (lf 31317117577) (lf 31317117577)) (node (lf 8036632260609156) (lf 30117249096) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120515) (lf 13492950173746) (lf 120515) (lf 120515))) (node (node (lf 19499129481) (lf 211297) (lf 19499129481) (lf 19499129481)) (node (lf 45962919) (lf 66649116) (lf 45962919) (lf 45962919)) (node (lf 31864494789) (lf 14525088692272) (lf 31864494789) (lf 31864494789)) (node (lf 62773995) (lf 8316453919946794) (lf 62773995) (lf 62773995))) (node (node (lf 48049811) (lf 47737891) (lf 48049811) (lf 48049811)) (node (lf 8201194005) (lf 23386414124) (lf 8201194005) (lf 8201194005)) (node (lf 109267) (lf 6202226456402956) (lf 109267) (lf 109267)) (lf 8742593090398388))) (node (node (node (lf 18616839) (lf 206089) (lf 18616839) (lf 18616839)) (node (lf 15692244011682) (lf 12802238986264) (lf 15692244011682) (lf 15692244011682)) (node (lf 16793229853) (lf 47773750) (lf 16793229853) (lf 16793229853)) (node (lf 113245) (lf 6626089265810452) (lf 113245) (lf 113245))) (node (node (lf 4830535840238408708) (lf 208185) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 5372024290913567754) (lf 23370685468) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 11964549641) (lf 34145369166) (lf 11964549641) (lf 11964549641)) (node (lf 64344805) (lf 16245755795536) (lf 64344805) (lf 64344805))) (node (node (lf 23798817417) (lf 207213) (lf 23798817417) (lf 23798817417)) (node (lf 8737021457) (lf 41451550) (lf 8737021457) (lf 8737021457)) (node (lf 14919441935) (lf 11014210853896) (lf 14919441935) (lf 14919441935)) (node (lf 31871060172) (lf 8317006091683900) (lf 31871060172) (lf 31871060172))) (node (node (lf 29167530633) (lf 52512328) (lf 29167530633) (lf 29167530633)) (node (lf 93751) (lf 55617580) (lf 93751) (lf 93751)) (node (lf 8599858840176788) (lf 5992632050796556) (lf 8599858840176788) (lf 8599858840176788)) (lf 127609)))) (node (node (node (node (lf 5639) (lf 66975419) (lf 5639) (lf 5639)) (node (lf 9996488740972556) (lf 10877012555792) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17066521) (lf 34136980526) (lf 17066521) (lf 17066521)) (node (lf 8670640303869078) (lf 8315762698642444) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 4758337232222555140) (lf 220441) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6587436581) (lf 24199063576) (lf 6587436581) (lf 6587436581)) (node (lf 66936479) (lf 34140126266) (lf 66936479) (lf 66936479)) (node (lf 130783) (lf 11704633152550) (lf 130783) (lf 130783))) (node (node (lf 27824824975) (lf 216393) (lf 27824824975) (lf 27824824975)) (node (lf 8200149517) (lf 24460160028) (lf 8200149517) (lf 8200149517)) (node (lf 8177644761352328) (lf 12938342332430) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62770887) (lf 8597240898675748) (lf 62770887) (lf 62770887))) (node (node (lf 11422413333) (lf 221565) (lf 11422413333) (lf 11422413333)) (node (lf 5516420955310679586) (lf 17065010288680) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040393805) (lf 6625950216243208) (lf 13040393805) (lf 13040393805)) (lf 17486886575278))) (node (node (node (lf 83603) (lf 66973423) (lf 83603) (lf 83603)) (node (lf 41758351) (lf 11976548834320) (lf 41758351) (lf 41758351)) (node (lf 49641139) (lf 27427641396) (lf 49641139) (lf 49641139)) (node (lf 65389273) (lf 6203738553337870) (lf 65389273) (lf 65389273))) (node (node (lf 7048438653193348) (lf 204069) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 12866057) (lf 17475181248536) (lf 12866057) (lf 12866057)) (node (lf 100933) (lf 55617600) (lf 100933) (lf 100933)) (node (lf 58947) (lf 16240655521834) (lf 58947) (lf 58947))) (node (node (lf 10876100109) (lf 221525) (lf 10876100109) (lf 10876100109)) (node (lf 14910510607) (lf 26876088348) (lf 14910510607) (lf 14910510607)) (node (lf 14651005453) (lf 14522670142502) (lf 14651005453) (lf 14651005453)) (node (lf 31332864681) (lf 8175715893671974) (lf 31332864681) (lf 31332864681))) (node (node (lf 14592728181380) (lf 44123688) (lf 14592728181380) (lf 14592728181380)) (node (lf 8201201189) (lf 13766476468264) (lf 8201201189) (lf 8201201189)) (node (lf 30253882057) (lf 8175711867140104) (lf 30253882057) (lf 30253882057)) (lf 6705727369736931380))) (node (node (node (lf 43324037) (lf 203659) (lf 43324037) (lf 43324037)) (node (lf 87715) (lf 27686640656) (lf 87715) (lf 87715)) (node (lf 8740173341) (lf 12806282834998) (lf 8740173341) (lf 8740173341)) (node (lf 113355) (lf 11703824700436) (lf 113355) (lf 113355))) (node (node (lf 53302923) (lf 220463) (lf 53302923) (lf 53302923)) (node (lf 8174891678910600) (lf 12528165338140) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5876288089845695494) (lf 17481623730248) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 117349) (lf 16791485081650) (lf 117349) (lf 117349))) (node (node (lf 21647138441) (lf 220075) (lf 21647138441) (lf 21647138441)) (node (lf 62742187) (lf 41441310) (lf 62742187) (lf 62742187)) (node (lf 31867640517) (lf 16247773255728) (lf 31867640517) (lf 31867640517)) (node (lf 65920747) (lf 7331292299425840) (lf 65920747) (lf 65920747))) (node (node (lf 78361) (lf 24470419510) (lf 78361) (lf 78361)) (node (lf 25414690469) (lf 47212588) (lf 25414690469) (lf 25414690469)) (node (lf 109141) (lf 6624851241478156) (lf 109141) (lf 109141)) (lf 31780407))) (node (node (node (lf 39654023) (lf 206093) (lf 39654023) (lf 39654023)) (node (lf 85543) (lf 17062862796824) (lf 85543) (lf 85543)) (node (lf 5696917197382768668) (lf 13768878751802) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 25475613) (lf 6626913899537428) (lf 25475613) (lf 25475613))) (node (node (lf 14038137640068) (lf 220475) (lf 14038137640068) (lf 14038137640068)) (node (lf 16103756350602) (lf 14591904996380) (lf 16103756350602) (lf 16103756350602)) (node (lf 5911824443228325896) (lf 33341632596) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245573) (lf 16799269709932) (lf 62245573) (lf 62245573))) (node (node (lf 7330463521249416) (lf 209263) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5478632320136138768) (lf 26885001246) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 6020685853485732878) (lf 11015016163336) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31871060172) (lf 8388199470112828) (lf 31871060172) (lf 31871060172))) (node (node (lf 14863981684872) (lf 54085198) (lf 14863981684872) (lf 14863981684872)) (node (lf 48064167) (lf 63532) (lf 48064167) (lf 48064167)) (node (lf 42519) (lf 7329638200133644) (lf 42519) (lf 42519)) (lf 62057)))) (node (node (node (node (lf 4650039322884967428) (lf 32831085) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5119330265992800268) (lf 14175560022032) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17060377) (lf 24474840116) (lf 17060377) (lf 17060377)) (node (lf 31765077) (lf 8316449893414924) (lf 31765077) (lf 31765077))) (node (node (lf 20573393543) (lf 217373) (lf 20573393543) (lf 20573393543)) (node (lf 12866087) (lf 8738251655375896) (lf 12866087) (lf 12866087)) (node (lf 34140150942) (lf 14595394670656) (lf 34140150942) (lf 34140150942)) (node (lf 30257029793) (lf 13491339560998) (lf 30257029793) (lf 30257029793))) (node (node (lf 23529856647) (lf 215373) (lf 23529856647) (lf 23529856647)) (node (lf 14645746213) (lf 24997032988) (lf 14645746213) (lf 14645746213)) (node (lf 20748875) (lf 22053699108) (lf 20748875) (lf 20748875)) (node (lf 8671741968485542) (lf 8316453114640420) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4974933053048890372) (lf 42803216) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25146254995) (lf 24203257896) (lf 25146254995) (lf 25146254995)) (node (lf 13040393745) (lf 6626087655197704) (lf 13040393745) (lf 13040393745)) (lf 64875251))) (node (node (node (lf 3412485) (lf 33356353) (lf 3412485) (lf 3412485)) (node (lf 30241275537) (lf 8738250581634064) (lf 30241275537) (lf 30241275537)) (node (lf 25416263339) (lf 8740316997789748) (lf 25416263339) (lf 25416263339)) (node (lf 65385113) (lf 6626363338413070) (lf 65385113) (lf 65385113))) (node (node (lf 71179) (lf 200999) (lf 71179) (lf 71179)) (node (lf 23800925861) (lf 14039206893592) (lf 23800925861) (lf 23800925861)) (node (lf 5840189336398889988) (lf 30097326144) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124645) (lf 12942925920304) (lf 124645) (lf 124645))) (node (node (lf 6581131785) (lf 218455) (lf 6581131785) (lf 6581131785)) (node (lf 46489259) (lf 54041628) (lf 46489259) (lf 46489259)) (node (lf 5984585725245949964) (lf 14523744937002) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16042568028328) (lf 8317827772620838) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6565383) (lf 83500) (lf 6565383) (lf 6565383)) (node (lf 15717393957) (lf 44103720) (lf 15717393957) (lf 15717393957)) (node (lf 15421268400328) (lf 7331836686534664) (lf 15421268400328) (lf 15421268400328)) (lf 33484564181))) (node (node (node (lf 51714693) (lf 208131) (lf 51714693) (lf 51714693)) (node (lf 5262036981152760836) (lf 33323806736) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8202770973) (lf 24460165174) (lf 8202770973) (lf 8202770973)) (node (lf 114331) (lf 13490531108884) (lf 114331) (lf 114331))) (node (node (lf 10342373899) (lf 197939) (lf 10342373899) (lf 10342373899)) (node (lf 87595) (lf 14589757504540) (lf 87595) (lf 87595)) (node (lf 54365831) (lf 33339535436) (lf 54365831) (lf 54365831)) (node (lf 27576869) (lf 16243071440956) (lf 27576869) (lf 27576869))) (node (node (lf 28093784719) (lf 199017) (lf 28093784719) (lf 28093784719)) (node (lf 32123997839) (lf 12528167971870) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976836) (lf 16247776401468) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 61707947) (lf 8597929704060976) (lf 61707947) (lf 61707947))) (node (node (lf 23343637) (lf 28505319488) (lf 23343637) (lf 23343637)) (node (lf 32930883237) (lf 47737900) (lf 32930883237) (lf 32930883237)) (node (lf 6128983214411523140) (lf 12116139466764) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65400563))) (node (node (node (lf 43851399) (lf 213265) (lf 43851399) (lf 43851399)) (node (lf 5299825134215644166) (lf 6344752262828056) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 96954) (lf 48791610) (lf 96954) (lf 96954)) (node (lf 32815693) (lf 8597925945964564) (lf 32815693) (lf 32815693))) (node (node (lf 27418237572) (lf 209815) (lf 27418237572) (lf 27418237572)) (node (lf 8200149547) (lf 12531118139420) (lf 8200149547) (lf 8200149547)) (node (lf 31327621831) (lf 58783840) (lf 31327621831) (lf 31327621831)) (node (lf 60132005) (lf 8174203796737060) (lf 60132005) (lf 60132005))) (node (node (lf 4938833749578622995) (lf 202101) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 10700453749739536) (lf 8740314044999710) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32132931271) (lf 11428943645704) (lf 32132931271) (lf 32132931271)) (node (lf 17074789935) (lf 8390123615475772) (lf 17074789935) (lf 17074789935))) (node (node (lf 8141339) (lf 28505339988) (lf 8141339) (lf 8141339)) (node (lf 64843431) (lf 14179586572334) (lf 64843431) (lf 64843431)) (node (lf 6165082517612825622) (lf 6626088192068620) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33484826856)))) (node (node (node (node (lf 83589) (lf 32823869) (lf 83589) (lf 83589)) (node (lf 19666394952726) (lf 21244165136) (lf 19666394952726) (lf 19666394952726)) (node (lf 10981929399635992) (lf 25011713076) (lf 10981929399635992) (lf 10981929399635992)) (node (lf 31765065) (lf 11291506264078) (lf 31765065) (lf 31765065))) (node (node (lf 22722974341) (lf 213279) (lf 22722974341) (lf 22722974341)) (node (lf 27546151) (lf 8738526533284888) (lf 27546151) (lf 27546151)) (node (lf 33341) (lf 53516352) (lf 33341) (lf 33341)) (node (lf 15491736379552) (lf 16377557605414) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 7258857692533894) (lf 215375) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6589011495) (lf 28476211228) (lf 6589011495) (lf 6589011495)) (node (lf 53843595) (lf 28369305660) (lf 53843595) (lf 53843595)) (node (lf 12673603213496360) (lf 6204154091426854) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 24333593221) (lf 83484) (lf 24333593221) (lf 24333593221)) (node (lf 8527149196461202) (lf 8738253802859560) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040390673) (lf 7330049980126216) (lf 13040390673) (lf 13040390673)) (lf 8813030826419378))) (node (node (node (lf 5511685) (lf 32830017) (lf 5511685) (lf 5511685)) (node (lf 30107057296) (lf 13763241607184) (lf 30107057296) (lf 30107057296)) (node (lf 49112731) (lf 33333243956) (lf 49112731) (lf 49112731)) (node (lf 48667) (lf 8315625528123406) (lf 48667) (lf 48667))) (node (node (lf 19667467) (lf 208167) (lf 19667467) (lf 19667467)) (node (lf 31319216807) (lf 14588962711576) (lf 31319216807) (lf 31319216807)) (node (lf 28642216581) (lf 33318563904) (lf 28642216581) (lf 28642216581)) (node (lf 124647) (lf 16241460828208) (lf 124647) (lf 124647))) (node (node (lf 9575649051678728) (lf 215387) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 23802498703) (lf 58769436) (lf 23802498703) (lf 23802498703)) (node (lf 28105348749) (lf 15971283161130) (lf 28105348749) (lf 28105348749)) (node (lf 29153899) (lf 8315766725174314) (lf 29153899) (lf 29153899))) (node (node (lf 40185491) (lf 47269428) (lf 40185491) (lf 40185491)) (node (lf 30702133) (lf 12392873352236) (lf 30702133) (lf 30702133)) (node (lf 108115) (lf 8388192490790920) (lf 108115) (lf 108115)) (lf 33484548789))) (node (node (node (lf 69127) (lf 216327) (lf 69127) (lf 69127)) (node (lf 24337795717) (lf 17474107537424) (lf 24337795717) (lf 24337795717)) (node (lf 16794286645) (lf 28501911606) (lf 16794286645) (lf 16794286645)) (node (lf 128715) (lf 16789066016788) (lf 128715) (lf 128715))) (node (node (lf 10346570253) (lf 207155) (lf 10346570253) (lf 10346570253)) (node (lf 14376787499) (lf 44060700) (lf 14376787499) (lf 14376787499)) (node (lf 9816541705) (lf 28508203086) (lf 9816541705) (lf 9816541705)) (node (lf 30722629) (lf 15969267273796) (lf 30722629) (lf 30722629))) (node (node (lf 28089588361) (lf 209257) (lf 28089588361) (lf 28089588361)) (node (lf 6589012521) (lf 8738527338591262) (lf 6589012521) (lf 6589012521)) (node (lf 8318657665534092) (lf 11013942417416) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 12815647313021004) (lf 8316454993688626) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 21649239689) (lf 34368) (lf 21649239689) (lf 21649239689)) (node (lf 32932981397) (lf 52465708) (lf 32932981397) (lf 32932981397)) (node (lf 32939281045) (lf 14315162738700) (lf 32939281045) (lf 32939281045)) (lf 66973427))) (node (node (node (lf 6977933276680327) (lf 198933) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 24606232199) (lf 11565305712664) (lf 24606232199) (lf 24606232199)) (node (lf 49114783) (lf 27697650746) (lf 49114783) (lf 49114783)) (node (lf 59095757) (lf 12254120535076) (lf 59095757) (lf 59095757))) (node (node (lf 10615529999) (lf 202053) (lf 10615529999) (lf 10615529999)) (node (lf 6051088909) (lf 24191723548) (lf 6051088909) (lf 6051088909)) (node (lf 29178038921) (lf 66649212) (lf 29178038921) (lf 29178038921)) (node (lf 29150759) (lf 7330053738222628) (lf 29150759) (lf 29150759))) (node (node (lf 40709779) (lf 203659) (lf 40709779) (lf 40709779)) (node (lf 23802237072) (lf 41482270) (lf 23802237072) (lf 23802237072)) (node (lf 32132402831) (lf 12940772145160) (lf 32132402831) (lf 32132402831)) (lf 34288293583)) (node (node (lf 41760403) (lf 65111672) (lf 41760403) (lf 41760403)) (node (lf 31747637) (lf 27694505006) (lf 31747637) (lf 31747637)) (node (lf 111255) (lf 6626363069977612) (lf 111255) (lf 111255)) (lf 33484296408))))) (node (node (node (node (node (lf 5637) (lf 32302651) (lf 5637) (lf 5637)) (node (lf 12803069781130) (lf 34134097020) (lf 12803069781130) (lf 12803069781130)) (node (lf 31747625) (lf 8741140826210350) (lf 31747625) (lf 31747625)) (node (lf 126663) (lf 8315625259687948) (lf 126663) (lf 126663))) (node (node (lf 9808654857) (lf 211225) (lf 9808654857) (lf 9808654857)) (node (lf 8104935117636742) (lf 12389923711000) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 48062111) (lf 15418159841338) (lf 48062111) (lf 48062111)) (node (lf 48671) (lf 16239850215460) (lf 48671) (lf 48671))) (node (node (lf 27821153931) (lf 211273) (lf 27821153931) (lf 27821153931)) (node (lf 8200149541) (lf 14592978742300) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701663940) (lf 15352396292104) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198023) (lf 6626916047021092) (lf 61198023) (lf 61198023))) (node (node (lf 11415071251) (lf 212349) (lf 11415071251) (lf 11415071251)) (node (lf 7933291059) (lf 14041341777960) (lf 7933291059) (lf 7933291059)) (node (lf 8389164117101710) (lf 16789062871048) (lf 8389164117101710) (lf 8389164117101710)) (lf 17486886587598))) (node (node (node (lf 99975) (lf 13449173917031518) (lf 99975) (lf 99975)) (node (lf 21650812559) (lf 37771280) (lf 21650812559) (lf 21650812559)) (node (lf 8202774059) (lf 24191729716) (lf 8202774059) (lf 8202774059)) (node (lf 65385173) (lf 13490529536014) (lf 65385173) (lf 65385173))) (node (node (lf 27022144137) (lf 198949) (lf 27022144137) (lf 27022144137)) (node (lf 10766857) (lf 39878680) (lf 10766857) (lf 10766857)) (node (lf 101059) (lf 17070110579776) (lf 101059) (lf 101059)) (node (lf 54887) (lf 13491876431914) (lf 54887) (lf 54887))) (node (node (lf 74257) (lf 212309) (lf 74257) (lf 74257)) (node (lf 14911036943) (lf 34124365852) (lf 14911036943) (lf 14911036943)) (node (lf 10354461197) (lf 15349719267364) (lf 10354461197) (lf 10354461197)) (node (lf 33481412265) (lf 6626916315456550) (lf 33481412265) (lf 33481412265))) (node (node (lf 14592728181394) (lf 51199006) (lf 14592728181394) (lf 14592728181394)) (node (lf 13919781) (lf 17065010298920) (lf 13919781) (lf 13919781)) (node (lf 30253883081) (lf 7330599735944200) (lf 30253883081) (lf 30253883081)) (lf 16808995381))) (node (node (node (lf 18106885) (lf 199939) (lf 18106885) (lf 18106885)) (node (lf 26147) (lf 19359891472) (lf 26147) (lf 26147)) (node (lf 96829) (lf 7894105623393334) (lf 96829) (lf 96829)) (node (lf 63003) (lf 8386818906552334) (lf 63003) (lf 63003))) (node (node (lf 53287563) (lf 207147) (lf 53287563) (lf 53287563)) (node (lf 31319216777) (lf 34131213336) (lf 31319216777) (lf 31319216777)) (node (lf 8036632797480068) (lf 33338486856) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120483) (lf 14317583900722) (lf 120483) (lf 120483))) (node (node (lf 21647138445) (lf 213345) (lf 21647138445) (lf 21647138445)) (node (lf 23533014671) (lf 33318563868) (lf 23533014671) (lf 23533014671)) (node (lf 28105345677) (lf 15349722413104) (lf 28105345677) (lf 28105345677)) (node (lf 65919723) (lf 8386822664648746) (lf 65919723) (lf 65919723))) (node (node (lf 48053911) (lf 47793718) (lf 48053911) (lf 48053911)) (node (lf 15719492133) (lf 24175994924) (lf 15719492133) (lf 15719492133)) (node (lf 108227) (lf 6624438924614668) (lf 108227) (lf 108227)) (lf 16868812368052))) (node (node (node (lf 10231303) (lf 208137) (lf 10231303) (lf 10231303)) (node (lf 15690632610948) (lf 20417886232) (lf 15690632610948) (lf 15690632610948)) (node (lf 5694805928496355356) (lf 34139077686) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 25475669) (lf 6626364143719444) (lf 25475669) (lf 25475669))) (node (node (lf 4830535840239196676) (lf 210235) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 5372024291182003210) (lf 13767268129820) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112033289) (lf 17070111649870) (lf 14112033289) (lf 14112033289)) (node (lf 61196997) (lf 16795511613520) (lf 61196997) (lf 61196997))) (node (node (lf 28093784713) (lf 209261) (lf 28093784713) (lf 28093784713)) (node (lf 8737020457) (lf 17063668121630) (lf 8737020457) (lf 8737020457)) (node (lf 14918915599) (lf 6202225919532040) (lf 14918915599) (lf 14918915599)) (node (lf 62248164) (lf 8598481070491708) (lf 62248164) (lf 62248164))) (node (node (lf 11015690987656) (lf 53560908) (lf 11015690987656) (lf 11015690987656)) (node (lf 14444071) (lf 17070915889196) (lf 14444071) (lf 14444071)) (node (lf 8600133718083732) (lf 6203738284902412) (lf 8600133718083732) (lf 8600133718083732)) (lf 31780457)))) (node (node (node (node (lf 9735) (lf 65922747) (lf 9735) (lf 9735)) (node (lf 9998687764228108) (lf 11976528377872) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 31752757) (lf 7049405540625460) (lf 31752757) (lf 31752757)) (node (lf 111193) (lf 6909074999375884) (lf 111193) (lf 111193))) (node (node (lf 4758337233296296964) (lf 211229) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10767909) (lf 8738114216421400) (lf 10767909) (lf 10767909)) (node (lf 25012296862) (lf 17067427295290) (lf 25012296862) (lf 25012296862)) (node (lf 114335) (lf 12116950016038) (lf 114335) (lf 114335))) (node (node (lf 27829019279) (lf 221513) (lf 27829019279) (lf 27829019279)) (node (lf 14645748269) (lf 24981304348) (lf 14645748269) (lf 14645748269)) (node (lf 8177645701663880) (lf 14522665423892) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770855) (lf 6909078220601380) (lf 62770855) (lf 62770855))) (node (node (lf 11422415381) (lf 210303) (lf 11422415381) (lf 11422415381)) (node (lf 5516420680164066322) (lf 11979754331176) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10892384785) (lf 7329637663262728) (lf 10892384785) (lf 10892384785)) (lf 17486885526702))) (node (node (node (lf 99987) (lf 17557085609182) (lf 99987) (lf 99987)) (node (lf 7821947101064334) (lf 24196966416) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 49641131) (lf 8739767241971764) (lf 49641131) (lf 49641131)) (node (lf 59093657) (lf 6625951021549582) (lf 59093657) (lf 59093657))) (node (node (lf 7048439726935172) (lf 207141) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 27550249) (lf 26883428376) (lf 27550249) (lf 27550249)) (node (lf 11428729413) (lf 28486707264) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 16378094476330) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6581132809) (lf 210263) (lf 6581132809) (lf 6581132809)) (node (lf 14910508559) (lf 14183613110300) (lf 14910508559) (lf 14910508559)) (node (lf 14649952781) (lf 14525086070822) (lf 14649952781) (lf 14649952781)) (node (lf 33481396905) (lf 8316453383075878) (lf 33481396905) (lf 33481396905))) (node (node (lf 77335) (lf 22591371304) (lf 77335) (lf 77335)) (node (lf 8201201173) (lf 28498241576) (lf 8201201173) (lf 8201201173)) (node (lf 28105347729) (lf 8316449356544008) (lf 28105347729) (lf 28105347729)) (lf 6705586425683814452))) (node (node (node (lf 51712645) (lf 205711) (lf 51712645) (lf 51712645)) (node (lf 91811) (lf 14175572106256) (lf 91811) (lf 91811)) (node (lf 16794286651) (lf 15417615614006) (lf 16794286651) (lf 16794286651)) (node (lf 128733) (lf 12116141563924) (lf 128733) (lf 128733))) (node (node (lf 7118946179815563) (lf 198961) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 15965644998792) (lf 21223193628) (lf 15965644998792) (lf 15965644998792)) (node (lf 54366919) (lf 27702369356) (lf 54366919) (lf 54366919)) (node (lf 28627557) (lf 13494292351036) (lf 28627557) (lf 28627557))) (node (node (lf 23794622089) (lf 221537) (lf 23794622089) (lf 23794622089)) (node (lf 32123999887) (lf 11978412153886) (lf 32123999887) (lf 32123999887)) (node (lf 29715958413) (lf 15971287879740) (lf 29715958413) (lf 29715958413)) (node (lf 62772939) (lf 8175717235849264) (lf 62772939) (lf 62772939))) (node (node (lf 6565397) (lf 26220230710) (lf 6565397) (lf 6565397)) (node (lf 25414690453) (lf 24191723564) (lf 25414690453) (lf 25414690453)) (node (lf 11967695381) (lf 11291505739788) (lf 11967695381) (lf 11967695381)) (lf 33353331))) (node (node (node (lf 43848327) (lf 197903) (lf 43848327) (lf 43848327)) (node (lf 7394316839) (lf 20433614872) (lf 7394316839) (lf 7394316839)) (node (lf 49640628) (lf 14043757707322) (lf 49640628) (lf 49640628)) (node (lf 24422989) (lf 8597238751192084) (lf 24422989) (lf 24422989))) (node (node (lf 14038137640068) (lf 198973) (lf 14038137640068) (lf 14038137640068)) (node (lf 16105366963338) (lf 45636636) (lf 16105366963338) (lf 16105366963338)) (node (lf 5912387943877872648) (lf 55638100) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62245541) (lf 6203878945082404) (lf 62245541) (lf 62245541))) (node (node (lf 75283) (lf 218023) (lf 75283) (lf 75283)) (node (lf 10700453750265896) (lf 27421874206) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485730830) (lf 6624850704607240) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62245068) (lf 8599305704218684) (lf 62245068) (lf 62245068))) (node (node (lf 14864921996424) (lf 54101582) (lf 14864921996424) (lf 14864921996424)) (node (lf 48064151) (lf 66649132) (lf 48064151) (lf 48064151)) (node (lf 48663) (lf 8174063136557068) (lf 48663) (lf 48663)) (lf 33485089513)))) (node (node (node (node (lf 69253) (lf 16809519677) (lf 69253) (lf 69253)) (node (lf 9998691925764108) (lf 37763088) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 31752745) (lf 8738255413472308) (lf 31752745) (lf 31752745)) (node (lf 23374361) (lf 8386818638116876) (lf 23374361) (lf 23374361))) (node (node (lf 22722974343) (lf 218397) (lf 22722974343) (lf 22722974343)) (node (lf 6587436553) (lf 12527378394136) (lf 6587436553) (lf 6587436553)) (node (lf 34139102366) (lf 52465728) (lf 34139102366) (lf 34139102366)) (node (lf 15491736383696) (lf 14315973287974) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27824823943) (lf 216397) (lf 27824823943) (lf 27824823943)) (node (lf 14641547789) (lf 26862452764) (lf 14641547789) (lf 14641547789)) (node (lf 20747787) (lf 29973626916) (lf 20747787) (lf 20747787)) (node (lf 119401) (lf 8386821859342372) (lf 119401) (lf 119401))) (node (node (lf 4974933053049678340) (lf 51191824) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32662447763) (lf 8738116363905064) (lf 32662447763) (lf 32662447763)) (node (lf 13040392777) (lf 7329775102217224) (lf 13040392777) (lf 13040392777)) (lf 64349875))) (node (node (node (lf 5509637) (lf 33354305) (lf 5509637) (lf 5509637)) (node (lf 30241272465) (lf 12526304652304) (lf 30241272465) (lf 30241272465)) (node (lf 25416259227) (lf 30112006196) (lf 25416259227) (lf 25416259227)) (node (lf 47691) (lf 6274931931766798) (lf 47691) (lf 47691))) (node (node (lf 3938827) (lf 202023) (lf 3938827) (lf 3938827)) (node (lf 22726658697) (lf 27688737816) (lf 22726658697) (lf 22726658697)) (node (lf 5840189336935760900) (lf 65073216) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117443) (lf 13492681738288) (lf 117443) (lf 117443))) (node (node (lf 10876099081) (lf 221527) (lf 10876099081) (lf 10876099081)) (node (lf 23802500751) (lf 27681397788) (lf 23802500751) (lf 23802500751)) (node (lf 5984586550283113484) (lf 14525087119402) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17073763356840) (lf 6626779413372970) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 14430743) (lf 99884) (lf 14430743) (lf 14430743)) (node (lf 15717393941) (lf 34135407656) (lf 15717393941) (lf 15717393941)) (node (lf 14390073069712) (lf 8387367857063944) (lf 14390073069712) (lf 14390073069712)) (lf 33484564149))) (node (node (node (lf 43330181) (lf 209815) (lf 43330181) (lf 43330181)) (node (lf 5263726381306497570) (lf 37812240) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 16793237037) (lf 26891292726) (lf 16793237037) (lf 16793237037)) (node (lf 108235) (lf 14315164835860) (lf 108235) (lf 108235))) (node (node (lf 3896777221) (lf 199987) (lf 3896777221) (lf 3896777221)) (node (lf 7931189803) (lf 15414394371100) (lf 7931189803) (lf 7931189803)) (node (lf 8106588688450694) (lf 53540940) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30726757) (lf 16380510395452) (lf 30726757) (lf 30726757))) (node (node (lf 28097979023) (lf 201065) (lf 28097979023) (lf 28097979023)) (node (lf 62742159) (lf 24469072926) (lf 62742159) (lf 62742159)) (node (lf 7754883078391948) (lf 16792815707708) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 8812479994762410) (lf 8387373225773104) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9857674860046344) (lf 30115938368) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32930883221) (lf 24981304364) (lf 32930883221) (lf 32930883221)) (node (lf 6128138514200037396) (lf 12253578421260) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66974455))) (node (node (node (lf 52240007) (lf 216337) (lf 52240007) (lf 52240007)) (node (lf 5299825683971458054) (lf 7048439709847576) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 49640628) (lf 24997036090) (lf 49640628) (lf 49640628)) (node (lf 24418845) (lf 11429486808100) (lf 24418845) (lf 24418845))) (node (node (lf 73231) (lf 222127) (lf 73231) (lf 73231)) (node (lf 6588487181) (lf 12805997094940) (lf 6588487181) (lf 6588487181)) (node (lf 31325523593) (lf 34150087776) (lf 31325523593) (lf 31325523593)) (node (lf 118375) (lf 6204153822991396) (lf 118375) (lf 118375))) (node (node (lf 39660179) (lf 205173) (lf 39660179) (lf 39660179)) (node (lf 23802499729) (lf 30106239006) (lf 23802499729) (lf 23802499729)) (node (lf 28105870991) (lf 11703821554696) (lf 28105870991) (lf 28105870991)) (node (lf 12886153764588622) (lf 8601367288536124) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 15481371) (lf 58803808) (lf 15481371) (lf 15481371)) (node (lf 16929599868054) (lf 45645870) (lf 16929599868054) (lf 16929599868054)) (node (lf 111315) (lf 7329775639088140) (lf 111315) (lf 111315)) (lf 33484826840)))) (node (node (node (node (lf 99973) (lf 16807942717) (lf 99973) (lf 99973)) (node (lf 19666394952718) (lf 7048438636105744) (lf 19666394952718) (lf 19666394952718)) (node (lf 10985779033040936) (lf 12806014399540) (lf 10985779033040936) (lf 10985779033040936)) (node (lf 23368217) (lf 11428945218574) (lf 23368217) (lf 23368217))) (node (node (lf 27017941637) (lf 215327) (lf 27017941637) (lf 27017941637)) (node (lf 14103629321) (lf 12802256303128) (lf 14103629321) (lf 14103629321)) (node (lf 17070641) (lf 17069842143296) (lf 17070641) (lf 17070641)) (node (lf 15491735330976) (lf 16789874468902) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 7259957204161670) (lf 216399) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6589011471) (lf 30089969692) (lf 6589011471) (lf 6589011471)) (node (lf 54367883) (lf 31730778220) (lf 54367883) (lf 54367883)) (node (lf 6489412817325690920) (lf 6626366559638566) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 28635902613) (lf 99868) (lf 28635902613) (lf 28635902613)) (node (lf 8527424074368146) (lf 12529525877800) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 11828556983736392) (lf 6626774849970184) (lf 11828556983736392) (lf 11828556983736392)) (lf 125557))) (node (node (node (lf 9705989) (lf 32817729) (lf 9705989) (lf 9705989)) (node (lf 30107054224) (lf 14038120562704) (lf 30107054224) (lf 30107054224)) (node (lf 65894067) (lf 47249460) (lf 65894067) (lf 65894067)) (node (lf 42571) (lf 6626913094231054) (lf 42571) (lf 42571))) (node (node (lf 11279883) (lf 197931) (lf 11279883) (lf 11279883)) (node (lf 31317118601) (lf 30104666136) (lf 31317118601) (lf 31317118601)) (node (lf 8036632798268098) (lf 27432884296) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118467) (lf 16378899782704) (lf 118467) (lf 118467))) (node (node (lf 9575653213215756) (lf 218459) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32124526247) (lf 30097326108) (lf 32124526247) (lf 32124526247)) (node (lf 31863445189) (lf 16246161070122) (lf 31863445189) (lf 31863445189)) (node (lf 28628523) (lf 6909079025907754) (lf 28628523) (lf 28628523))) (node (node (lf 41759383) (lf 51210292) (lf 41759383) (lf 41759383)) (node (lf 13912597) (lf 23370685484) (lf 13912597) (lf 13912597)) (node (lf 43603) (lf 8599298724896776) (lf 43603) (lf 43603)) (lf 32943483573))) (node (node (node (lf 3936775) (lf 198921) (lf 3936775) (lf 3936775)) (node (lf 30783394469) (lf 20412643352) (lf 30783394469) (lf 30783394469)) (node (lf 8740166173) (lf 30112530486) (lf 8740166173) (lf 8740166173)) (node (lf 104091) (lf 6274108103346196) (lf 104091) (lf 104091))) (node (node (lf 10346576397) (lf 208179) (lf 10346576397) (lf 10346576397)) (node (lf 5370334616419582986) (lf 22581104668) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14114132549) (lf 30118821966) (lf 14114132549) (lf 14114132549)) (node (lf 30722597) (lf 16244145182788) (lf 30722597) (lf 30722597))) (node (node (lf 23798817421) (lf 199021) (lf 23798817421) (lf 23798817421)) (node (lf 8737021485) (lf 13765120655390) (lf 8737021485) (lf 8737021485)) (node (lf 8318658068973708) (lf 6202088480577544) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12815647313020972) (lf 8386823738390578) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 21649238665) (lf 99904) (lf 21649238665) (lf 21649238665)) (node (lf 32930876053) (lf 53516332) (lf 32930876053) (lf 32930876053)) (node (lf 8600134121530564) (lf 15964430192652) (lf 8600134121530564) (lf 8600134121530564)) (lf 66973415))) (node (node (node (lf 70153) (lf 202005) (lf 70153) (lf 70153)) (node (lf 31052357287) (lf 12527360038936) (lf 31052357287) (lf 31052357287)) (node (lf 66942647) (lf 28502960186) (lf 66942647) (lf 66942647)) (node (lf 58043085) (lf 12941315307556) (lf 58043085) (lf 58043085))) (node (node (lf 10611334663) (lf 204101) (lf 10611334663) (lf 10611334663)) (node (lf 14641550885) (lf 24444431388) (lf 14641550885) (lf 14641550885)) (node (lf 31325522569) (lf 28364553770) (lf 31325522569) (lf 31325522569)) (node (lf 31247911) (lf 8315216164049956) (lf 31247911) (lf 31247911))) (node (node (lf 47001235) (lf 215971) (lf 47001235) (lf 47001235)) (node (lf 46488720) (lf 34132786206) (lf 46488720) (lf 46488720)) (node (lf 8389164252632262) (lf 13490527963144) (lf 8389164252632262) (lf 8389164252632262)) (lf 34288293551)) (node (node (lf 41760395) (lf 83580) (lf 41760395) (lf 41760395)) (node (lf 17067561) (lf 8739903875619886) (lf 17067561) (lf 17067561)) (node (lf 108231) (lf 7330050516997132) (lf 108231) (lf 108231)) (lf 128635))))) (node (node (node (node (node (lf 9733) (lf 66975475) (lf 9733) (lf 9733)) (node (lf 3899402765) (lf 10464699363344) (lf 3899402765) (lf 3899402765)) (node (lf 31747609) (lf 33331671086) (lf 31747609) (lf 31747609)) (node (lf 102039) (lf 8385994004389900) (lf 102039) (lf 102039))) (node (node (lf 4757210232804084740) (lf 213273) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8104935922943110) (lf 7049264343574552) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 66940591) (lf 33334816826) (lf 66940591) (lf 66940591)) (node (lf 115423) (lf 16377289169956) (lf 115423) (lf 115423))) (node (node (lf 21378702983) (lf 213321) (lf 21378702983) (lf 21378702983)) (node (lf 6588484109) (lf 15417615608860) (lf 6588484109) (lf 6588484109)) (node (lf 7614145052117128) (lf 14522663326732) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61197991) (lf 8315765919867940) (lf 61197991) (lf 61197991))) (node (node (lf 7121154581) (lf 213919) (lf 7121154581) (lf 7121154581)) (node (lf 15449482771) (lf 14591099689000) (lf 15449482771) (lf 15449482771)) (node (lf 107089) (lf 5851894024521736) (lf 107089) (lf 107089)) (lf 17486886587566))) (node (node (node (lf 75403) (lf 66975479) (lf 75403) (lf 75403)) (node (lf 42286743) (lf 11976533105680) (lf 42286743) (lf 42286743)) (node (lf 11056284680610842) (lf 26890768436) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 56994457) (lf 14315163262990) (lf 56994457) (lf 56994457))) (node (node (lf 5921439234722948) (lf 199973) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 27546149) (lf 17062862815256) (lf 27546149) (lf 27546149)) (node (lf 102083) (lf 27681397824) (lf 102083) (lf 102083)) (node (lf 58983) (lf 14316510158890) (lf 58983) (lf 58983))) (node (node (lf 2285640201) (lf 214357) (lf 2285640201) (lf 2285640201)) (node (lf 6319525391) (lf 14183076237340) (lf 6319525391) (lf 6319525391)) (node (lf 14651005509) (lf 15972892200996) (lf 14651005509) (lf 14651005509)) (node (lf 33481411273) (lf 6909078489036838) (lf 33481411273) (lf 33481411273))) (node (node (lf 7471476828873860) (lf 26213939230) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 13919765) (lf 7191378370007080) (lf 13919765) (lf 13919765)) (node (lf 28105872017) (lf 6909074462504968) (lf 28105872017) (lf 28105872017)) (lf 16271059509))) (node (node (node (lf 37032581) (lf 201607) (lf 37032581) (lf 37032581)) (node (lf 84643) (lf 26881331216) (lf 84643) (lf 84643)) (node (lf 8740173365) (lf 25012237366) (lf 8740173365) (lf 8740173365)) (node (lf 6237280849675981850) (lf 11291507836948) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 44899979) (lf 208171) (lf 44899979) (lf 44899979)) (node (lf 12117354301576) (lf 17475181279256) (lf 12117354301576) (lf 12117354301576)) (node (lf 101959) (lf 52492360) (lf 101959) (lf 101959)) (node (lf 124611) (lf 15966851354674) (lf 124611) (lf 124611))) (node (node (lf 23794622093) (lf 215393) (lf 23794622093) (lf 23794622093)) (node (lf 32123999911) (lf 22590017566) (lf 32123999911) (lf 32123999911)) (node (lf 29717011085) (lf 15972895346736) (lf 29717011085) (lf 29717011085)) (node (lf 62248651) (lf 6626917657633840) (lf 62248651) (lf 62248651))) (node (node (lf 48049799) (lf 47744566) (lf 48049799) (lf 48049799)) (node (lf 15719492117) (lf 13768073439276) (lf 15719492117) (lf 15719492117)) (node (lf 124627) (lf 7328126371634188) (lf 124627) (lf 124627)) (lf 17075373451444))) (node (node (node (lf 4722237929827078151) (lf 198925) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 8034428933981316) (lf 15413589063704) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5696917197384345644) (lf 17066890424374) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 25475661) (lf 6274932737073172) (lf 25475661) (lf 25475661))) (node (node (lf 27552717451) (lf 212283) (lf 27552717451) (lf 27552717451)) (node (lf 12805221467274) (lf 14042147085340) (lf 12805221467274) (lf 12805221467274)) (node (lf 14114132489) (lf 30120394836) (lf 14114132489) (lf 14114132489)) (node (lf 61196965) (lf 16248977021032) (lf 61196965) (lf 61196965))) (node (node (lf 28097979017) (lf 197999) (lf 28097979017) (lf 28097979017)) (node (lf 8737020433) (lf 21238939678) (lf 8737020433) (lf 8737020433)) (node (lf 6020685853485732934) (lf 6624438387743752) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31871060172) (lf 8177093236006972) (lf 31871060172) (lf 31871060172))) (node (node (lf 7610840062175368) (lf 53577292) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 31223347) (lf 58769452) (lf 31223347) (lf 31223347)) (node (lf 45591) (lf 6274107029604364) (lf 45591) (lf 45591)) (lf 62069)))) (node (node (node (node (lf 9739) (lf 65918651) (lf 9739) (lf 9739)) (node (lf 9998691925767188) (lf 12801165244432) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 13914649) (lf 7190143030029364) (lf 13914649) (lf 13914649)) (node (lf 25473621) (lf 7331287467587596) (lf 25473621) (lf 25473621))) (node (node (lf 4758337233298133510) (lf 212253) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5513169417) (lf 12389939439640) (lf 5513169417) (lf 5513169417)) (node (lf 34140155054) (lf 17479744682042) (lf 34140155054) (lf 34140155054)) (node (lf 115297) (lf 12254388970534) (lf 115297) (lf 115297))) (node (node (lf 23529856651) (lf 211277) (lf 23529856651) (lf 23529856651)) (node (lf 14642600461) (lf 15418152481820) (lf 14642600461) (lf 14642600461)) (node (lf 8177645701662856) (lf 22053692964) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64868007) (lf 7331290688813092) (lf 64868007) (lf 64868007))) (node (node (lf 4973805503337735172) (lf 211867) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5516420955041973266) (lf 23397948456) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040393801) (lf 8174062599686152) (lf 13040393801) (lf 13040393801)) (lf 124531))) (node (node (node (lf 6836920372497540) (lf 33356409) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 21650813585) (lf 8738113142679568) (lf 21650813585) (lf 21650813585)) (node (lf 49641115) (lf 27696077876) (lf 49641115) (lf 49641115)) (node (lf 65385161) (lf 6203875992292366) (lf 65385161) (lf 65385161))) (node (node (lf 7048439728771718) (lf 208165) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14105727497) (lf 8739488605966360) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336936548930) (lf 58769472) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 118501) (lf 16790411339818) (lf 118501) (lf 118501))) (node (node (lf 10876100105) (lf 214359) (lf 10876100105) (lf 10876100105)) (node (lf 10633245968059406) (lf 53516316) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 5984586550283113540) (lf 15349719791654) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17073763371208) (lf 8386822127777830) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6565395) (lf 26216560680) (lf 6565395) (lf 6565395)) (node (lf 15719492147) (lf 8740315387177000) (lf 15719492147) (lf 15719492147)) (node (lf 30253882001) (lf 8386818101245960) (lf 30253882001) (lf 30253882001)) (lf 6705727163172169780))) (node (node (node (lf 39131781) (lf 206083) (lf 39131781) (lf 39131781)) (node (lf 84517) (lf 28491950096) (lf 84517) (lf 84517)) (node (lf 8202775069) (lf 47743030) (lf 8202775069) (lf 8202775069)) (node (lf 113307) (lf 12253580518420) (lf 113307) (lf 113307))) (node (node (lf 72205) (lf 201009) (lf 72205) (lf 72205)) (node (lf 15966585310344) (lf 13765120637980) (lf 15966585310344) (lf 15966585310344)) (node (lf 60658375) (lf 28507678796) (lf 60658375) (lf 60658375)) (node (lf 30724709) (lf 14318926078012) (lf 30724709) (lf 30724709))) (node (node (lf 28089589385) (lf 197987) (lf 28089589385) (lf 28089589385)) (node (lf 45960847) (lf 23395327006) (lf 45960847) (lf 45960847)) (node (lf 31863442061) (lf 15972898492476) (lf 31863442061) (lf 31863442061)) (node (lf 62772907) (lf 8316454725253168) (lf 62772907) (lf 62772907))) (node (node (lf 6565385) (lf 51213370) (lf 6565385) (lf 6565385)) (node (lf 32932981427) (lf 24444431404) (lf 32932981427) (lf 32932981427)) (node (lf 15727897157) (lf 11428944694284) (lf 15727897157) (lf 15727897157)) (lf 31254071))) (node (node (node (lf 52236935) (lf 206095) (lf 52236935) (lf 52236935)) (node (lf 5298136284355380230) (lf 21246262296) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 49640628) (lf 14593515618362) (lf 49640628) (lf 49640628)) (node (lf 32815701) (lf 6909076073117716) (lf 32815701) (lf 32815701))) (node (node (lf 27418237578) (lf 199997) (lf 27418237578) (lf 27418237578)) (node (lf 8245948290253962) (lf 17065815596060) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877871624) (lf 34146942036) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342725) (lf 6626091413294116) (lf 64342725) (lf 64342725))) (node (node (lf 6040083) (lf 199029) (lf 6040083) (lf 6040083)) (node (lf 10699422554935312) (lf 27690310686) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 6020685853350202382) (lf 7328538151626760) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 8319479992864828) (lf 122479) (lf 122479))) (node (node (lf 14864921995400) (lf 55658068) (lf 14864921995400) (lf 14864921995400)) (node (lf 24608853655) (lf 24204830766) (lf 24608853655) (lf 24608853655)) (node (lf 36375) (lf 8314800625960972) (lf 36375) (lf 36375)) (lf 33484559065)))) (node (node (node (node (lf 71301) (lf 32828013) (lf 71301) (lf 71301)) (node (lf 81439) (lf 19359873040) (lf 81439) (lf 81439)) (node (lf 31752729) (lf 12531136490548) (lf 31752729) (lf 31752729)) (node (lf 25473609) (lf 8319473550413836) (lf 25473609) (lf 25473609))) (node (node (lf 27017941639) (lf 220445) (lf 27017941639) (lf 27017941639)) (node (lf 14105727527) (lf 12802240574488) (lf 14105727527) (lf 14105727527)) (node (lf 17479759387806) (lf 17069305270336) (lf 17479759387806) (lf 17479759387806)) (node (lf 7931769028452512) (lf 15965240741926) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 27829026447) (lf 210255) (lf 27829026447) (lf 27829026447)) (node (lf 14645746189) (lf 27400372252) (lf 14645746189) (lf 14645746189)) (node (lf 54368971) (lf 28364587050) (lf 54368971) (lf 54368971)) (node (lf 12674634408839240) (lf 8597928093448228) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 24333593235) (lf 42807320) (lf 24333593235) (lf 24333593235)) (node (lf 6556824359486610) (lf 12392086923304) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10891858449) (lf 8174200038640648) (lf 10891858449) (lf 10891858449)) (lf 64874163))) (node (node (node (lf 9703941) (lf 33342017) (lf 9703941) (lf 9703941)) (node (lf 21650550928) (lf 12801166832656) (lf 21650550928) (lf 21650550928)) (node (lf 33738290859) (lf 8741141631516724) (lf 33738290859) (lf 33738290859)) (node (lf 63069) (lf 6626775655276558) (lf 63069) (lf 63069))) (node (node (lf 7084555) (lf 204071) (lf 7084555) (lf 7084555)) (node (lf 31317118629) (lf 28494047256) (lf 31317118629) (lf 31317118629)) (node (lf 28642218693) (lf 63552) (lf 28642218693) (lf 28642218693)) (node (lf 117411) (lf 14317315465264) (lf 117411) (lf 117411))) (node (node (lf 10884489741) (lf 210267) (lf 10884489741) (lf 10884489741)) (node (lf 32124526251) (lf 55617564) (lf 32124526251) (lf 32124526251)) (node (lf 5984586550283110412) (lf 14526160865322) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17073762832552) (lf 8315629286219818) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 8138247) (lf 45696558) (lf 8138247) (lf 8138247)) (node (lf 16017957) (lf 17065011376168) (lf 16017957) (lf 16017957)) (node (lf 15421268400272) (lf 8177086256685064) (lf 15421268400272) (lf 15421268400272)) (lf 33484557013))) (node (node (node (lf 51718789) (lf 222127) (lf 51718789) (lf 51718789)) (node (lf 5263725831013024772) (lf 34129116176) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16793237021) (lf 27428165686) (lf 16793237021) (lf 16793237021)) (node (lf 128723) (lf 15964432289812) (lf 128723) (lf 128723))) (node (node (lf 6047408653) (lf 202035) (lf 6047408653) (lf 6047408653)) (node (lf 6320051723) (lf 41434140) (lf 6320051723) (lf 6320051723)) (node (lf 102985) (lf 34144844876) (lf 102985) (lf 102985)) (node (lf 28625477) (lf 16792827258940) (lf 28625477) (lf 28625477))) (node (node (lf 21647137417) (lf 202089) (lf 21647137417) (lf 21647137417)) (node (lf 8385998717799566) (lf 8738252460682270) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8317833031813260) (lf 16792815713852) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 121453) (lf 6909080099649586) (lf 121453) (lf 121453))) (node (node (lf 21649239701) (lf 32803) (lf 21649239701) (lf 21649239701)) (node (lf 25414683285) (lf 48788524) (lf 25414683285) (lf 25414683285)) (node (lf 6128983214411523092) (lf 12940773193740) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400551))) (node (node (node (lf 43855495) (lf 220433) (lf 43855495) (lf 43855495)) (node (lf 5299825684776764422) (lf 7470652178059288) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 96948) (lf 26892341306) (lf 96948) (lf 96948)) (node (lf 32815645) (lf 11704364717092) (lf 32815645) (lf 32815645))) (node (node (lf 6316368399) (lf 198981) (lf 6316368399) (lf 6316368399)) (node (lf 14642600491) (lf 24175994908) (lf 14642600491) (lf 14642600491)) (node (lf 31327621829) (lf 65075320) (lf 31327621829) (lf 31327621829)) (node (lf 29151847) (lf 6274522567693348) (lf 29151847) (lf 29151847))) (node (node (lf 40708755) (lf 207221) (lf 40708755) (lf 40708755)) (node (lf 23802237072) (lf 8741138678726686) (lf 23802237072) (lf 23802237072)) (node (lf 32132931215) (lf 12116138418184) (lf 32132931215) (lf 32132931215)) (lf 12886153764588590)) (node (node (lf 15482395) (lf 58820192) (lf 15482395) (lf 15482395)) (node (lf 17067573) (lf 17065815605294) (lf 17067573) (lf 17067573)) (node (lf 111303) (lf 6204150601765900) (lf 111303) (lf 111303)) (lf 17144231350488)))) (node (node (node (node (lf 71303) (lf 6849877879488034876) (lf 71303) (lf 71303)) (node (lf 19666394950670) (lf 22586347536) (lf 19666394950670) (lf 19666394950670)) (node (lf 10985777690333208) (lf 14592710311988) (lf 10985777690333208) (lf 10985777690333208)) (node (lf 31765017) (lf 11703823127566) (lf 31765017) (lf 31765017))) (node (node (lf 22722978441) (lf 217375) (lf 22722978441) (lf 22722978441)) (node (lf 12866085) (lf 13764315349016) (lf 12866085) (lf 12866085)) (node (lf 33329) (lf 27412961344) (lf 33329) (lf 33329)) (node (lf 52837) (lf 12117486886954) (lf 52837) (lf 52837))) (node (node (lf 7259959083474570) (lf 221519) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14911036971) (lf 32796) (lf 14911036971) (lf 14911036971)) (node (lf 8247326714725514) (lf 14522669618212) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12674634408824872) (lf 6626778876502054) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 28635900549) (lf 42792988) (lf 28635900549) (lf 28635900549)) (node (lf 8527424342803602) (lf 8738528680768552) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 7330462296989704) (lf 28105874121) (lf 28105874121)) (lf 16807945781))) (node (node (node (lf 18094597) (lf 31769153) (lf 18094597) (lf 18094597)) (node (lf 18979) (lf 14175560040464) (lf 18979) (lf 18979)) (node (lf 49108635) (lf 34138553396) (lf 49108635) (lf 49108635)) (node (lf 42523) (lf 7331287736023054) (lf 42523) (lf 42523))) (node (node (lf 37558923) (lf 199979) (lf 37558923) (lf 37558923)) (node (lf 23800924809) (lf 8741137873420312) (lf 23800924809) (lf 23800924809)) (node (lf 7473132551373956) (lf 27701320776) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118435) (lf 16791216646192) (lf 118435) (lf 118435))) (node (node (lf 9575653213215752) (lf 221531) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 46489231) (lf 65073180) (lf 46489231) (lf 46489231)) (node (lf 27567950477) (lf 16383600024618) (lf 27567950477) (lf 27567950477)) (node (lf 29152843) (lf 7331291494119466) (lf 29152843) (lf 29152843))) (node (node (lf 40185479) (lf 26219706420) (lf 40185479) (lf 40185479)) (node (lf 30698021) (lf 45636652) (lf 30698021) (lf 30698021)) (node (lf 58963) (lf 8601360309214216) (lf 58963) (lf 58963)) (lf 17075377129652))) (node (node (node (lf 6033927) (lf 200969) (lf 6033927) (lf 6033927)) (node (lf 30783392389) (lf 12389920552984) (lf 30783392389) (lf 30783392389)) (node (lf 16794286621) (lf 8741141899952182) (lf 16794286621) (lf 16794286621)) (node (lf 128667) (lf 6625951826855956) (lf 128667) (lf 128667))) (node (node (lf 4829408839209325572) (lf 198969) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 5372024291182269986) (lf 28476200988) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 10890807817) (lf 33340059726) (lf 10890807817) (lf 10890807817)) (node (lf 26511909) (lf 16793901000772) (lf 26511909) (lf 26511909))) (node (node (lf 28093784717) (lf 200045) (lf 28093784717) (lf 28093784717)) (node (lf 8737021481) (lf 14177439088670) (lf 8737021481) (lf 8737021481)) (node (lf 106063) (lf 6624300948789256) (lf 106063) (lf 106063)) (node (lf 12814616116631596) (lf 8597929972496434) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 29167530645) (lf 33328787520) (lf 29167530645) (lf 29167530645)) (node (lf 12943601780884) (lf 17069842143276) (lf 12943601780884) (lf 12943601780884)) (node (lf 7755433910044820) (lf 16239308101644) (lf 7755433910044820) (lf 7755433910044820)) (lf 66973367))) (node (node (node (lf 9802355207) (lf 205077) (lf 9802355207) (lf 9802355207)) (node (lf 6415535501558918) (lf 39868440) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 49110687) (lf 14593526114362) (lf 49110687) (lf 49110687)) (node (lf 49759) (lf 13491071125540) (lf 49759) (lf 49759))) (node (node (lf 10615537167) (lf 206149) (lf 10615537167) (lf 10615537167)) (node (lf 8199099917) (lf 13768341875740) (lf 8199099917) (lf 8199099917)) (node (lf 31329723081) (lf 14522662278152) (lf 31329723081) (lf 31329723081)) (node (lf 27037223) (lf 6626778608066596) (lf 27037223) (lf 27037223))) (node (node (lf 47003283) (lf 199555) (lf 47003283) (lf 47003283)) (node (lf 23802237072) (lf 17063669198878) (lf 23802237072) (lf 23802237072)) (node (lf 7825252091006094) (lf 14315161690120) (lf 7825252091006094) (lf 7825252091006094)) (lf 34288291535)) (node (node (lf 49102491) (lf 99964) (lf 49102491) (lf 49102491)) (node (lf 17067545) (lf 14179598638126) (lf 17067545) (lf 17067545)) (node (lf 126675) (lf 8315212942824460) (lf 126675) (lf 126675)) (lf 33356411))))) (node (node (node (node (node (lf 34309) (lf 66975467) (lf 34309) (lf 34309)) (node (lf 8194894349) (lf 20438855696) (lf 8194894349) (lf 8194894349)) (node (lf 17066537) (lf 45676590) (lf 17066537) (lf 17066537)) (node (lf 126615) (lf 6626912825795596) (lf 126615) (lf 126615))) (node (node (lf 4758336132710927364) (lf 214297) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 86569) (lf 7471476811786264) (lf 86569) (lf 86569)) (node (lf 66940575) (lf 48822330) (lf 66940575) (lf 66940575)) (node (lf 114383) (lf 16789606033444) (lf 114383) (lf 114383))) (node (node (lf 23529857679) (lf 214345) (lf 23529857679) (lf 23529857679)) (node (lf 14642600485) (lf 47737884) (lf 14642600485) (lf 14642600485)) (node (lf 8177095005538440) (lf 14522663851022) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64872167) (lf 8386134664569892) (lf 64872167) (lf 64872167))) (node (node (lf 11416121877) (lf 215421) (lf 11416121877) (lf 11416121877)) (node (lf 5514450355327091730) (lf 44062760) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892384841) (lf 6203737748031496) (lf 10892384841) (lf 10892384841)) (lf 16455422287022))) (node (node (node (lf 99979) (lf 66975471) (lf 99979) (lf 99979)) (node (lf 42286735) (lf 23391656976) (lf 42286735) (lf 42286735)) (node (lf 11056284680606746) (lf 8739492364062772) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 59093705) (lf 16789064443918) (lf 59093705) (lf 59093705))) (node (node (lf 7047339141565572) (lf 202021) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14103628297) (lf 20433633304) (lf 14103628297) (lf 14103628297)) (node (lf 104131) (lf 15421642156096) (lf 104131) (lf 104131)) (node (lf 58987) (lf 15965777612842) (lf 58987) (lf 58987))) (node (node (lf 6581132813) (lf 217429) (lf 6581132813) (lf 6581132813)) (node (lf 14910510631) (lf 52465692) (lf 14910510631) (lf 14910510631)) (node (lf 10891856397) (lf 16247770109988) (lf 10891856397) (lf 10891856397)) (node (lf 33481411241) (lf 7331290957248550) (lf 33481411241) (lf 33481411241))) (node (node (lf 14592727393412) (lf 12529536101416) (lf 14592727393412) (lf 14592727393412)) (node (lf 30698035) (lf 8739490753450024) (lf 30698035) (lf 30698035)) (node (lf 30253883025) (lf 7331286930716680) (lf 30253883025) (lf 30253883025)) (lf 16807930421))) (node (node (node (lf 39129733) (lf 201987) (lf 39129733) (lf 39129733)) (node (lf 85667) (lf 27418204176) (lf 85667) (lf 85667)) (node (lf 8740173357) (lf 8738530559816758) (lf 8740173357) (lf 8740173357)) (node (lf 113363) (lf 11428946791444) (lf 113363) (lf 113363))) (node (node (lf 44906123) (lf 216367) (lf 44906123) (lf 44906123)) (node (lf 15966585310372) (lf 11978407427100) (lf 15966585310372) (lf 15966585310372)) (node (lf 20746823) (lf 34143796296) (lf 20746823) (lf 20746823)) (node (lf 8530729332999330) (lf 16241729263666) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28089589389) (lf 217441) (lf 28089589389) (lf 28089589389)) (node (lf 45962895) (lf 8737290388000798) (lf 45962895) (lf 45962895)) (node (lf 31864494733) (lf 16246162642992) (lf 31864494733) (lf 31864494733)) (node (lf 62248619) (lf 6909079831214128) (lf 62248619) (lf 62248619))) (node (node (lf 6414433838244998) (lf 51211318) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15717386773) (lf 14042952394796) (lf 15717386773) (lf 15717386773)) (node (lf 108179) (lf 11015017211916) (lf 108179) (lf 108179)) (lf 126583))) (node (node (node (lf 37556871) (lf 203021) (lf 37556871) (lf 37556871)) (node (lf 15692243223684) (lf 39860248) (lf 15692243223684) (lf 15692243223684)) (node (lf 5696917197384345628) (lf 17479207811126) (lf 5696917197384345628) (lf 5696917197384345628)) (node (lf 32817757) (lf 6626776460582932) (lf 32817757) (lf 32817757))) (node (node (lf 19364385924) (lf 219451) (lf 19364385924) (lf 19364385924)) (node (lf 16105367754402) (lf 14179586563100) (lf 16105367754402) (lf 16105367754402)) (node (lf 5912387943877872708) (lf 8741145926484052) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64346853) (lf 16798732839016) (lf 64346853) (lf 64346853))) (node (node (lf 28097987217) (lf 205711) (lf 28097987217) (lf 28097987217)) (node (lf 8737018385) (lf 17475986554910) (lf 8737018385) (lf 8737018385)) (node (lf 6020121941324106766) (lf 7328125834763272) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248140) (lf 8317830725410876) (lf 62248140) (lf 62248140))) (node (node (lf 14864921996436) (lf 27431598156) (lf 14864921996436) (lf 14864921996436)) (node (lf 31223335) (lf 65073196) (lf 31223335) (lf 31223335)) (node (lf 42567) (lf 6625950753114124) (lf 42567) (lf 42567)) (lf 31779433)))) (node (node (node (node (lf 34315) (lf 17488499299514) (lf 34315) (lf 34315)) (node (lf 9998691925767180) (lf 19344144400) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 31746585) (lf 7471618008837172) (lf 31746585) (lf 31746585)) (node (lf 23374409) (lf 8175712404011020) (lf 23374409) (lf 23374409))) (node (node (lf 4758337233298133508) (lf 215325) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14103629349) (lf 24467500056) (lf 14103629349) (lf 14103629349)) (node (lf 34140155038) (lf 14183076237376) (lf 34140155038) (lf 34140155038)) (node (lf 12391577405141072) (lf 12941583743014) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27824823947) (lf 212301) (lf 27824823947) (lf 27824823947)) (node (lf 8199096845) (lf 48788508) (lf 8199096845) (lf 8199096845)) (node (lf 104011) (lf 28363014180) (lf 104011) (lf 104011)) (node (lf 60657319) (lf 8175715625236516) (lf 60657319) (lf 60657319))) (node (node (lf 4974933052512019460) (lf 26210220048) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25146780339) (lf 7049266491058216) (lf 25146780339) (lf 25146780339)) (node (lf 10892382737) (lf 6203875186985992) (lf 10892382737) (lf 10892382737)) (lf 30729779))) (node (node (node (lf 68101) (lf 33356385) (lf 68101) (lf 68101)) (node (lf 30241275545) (lf 24465402896) (lf 30241275545) (lf 30241275545)) (node (lf 65895099) (lf 28501387316) (lf 65895099) (lf 65895099)) (node (lf 56988313) (lf 6626088460504078) (lf 56988313) (lf 56988313))) (node (node (lf 7048439728771716) (lf 197927) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 27546121) (lf 27420301336) (lf 27546121) (lf 27546121)) (node (lf 5840188786643076100) (lf 17072526508096) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120549) (lf 12255731147824) (lf 120549) (lf 120549))) (node (node (lf 10884489743) (lf 217431) (lf 10884489743) (lf 10884489743)) (node (lf 23802500775) (lf 14596199980060) (lf 23802500775) (lf 23802500775)) (node (lf 5984022775292528652) (lf 14523476500522) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17073763371176) (lf 8597928361883686) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 8139287) (lf 51150892) (lf 8139287) (lf 8139287)) (node (lf 7126927893) (lf 30108860456) (lf 7126927893) (lf 7126927893)) (node (lf 30253879953) (lf 8597924335351816) (lf 30253879953) (lf 30253879953)) (lf 6705727369733253172))) (node (node (node (lf 43326085) (lf 207763) (lf 43326085) (lf 43326085)) (node (lf 6050564613) (lf 30102568976) (lf 6050564613) (lf 6050564613)) (node (lf 16793237045) (lf 17066889347126) (lf 16793237045) (lf 16793237045)) (node (lf 128735) (lf 12940775290900) (lf 128735) (lf 128735))) (node (node (lf 3896777227) (lf 203057) (lf 3896777227) (lf 3896777227)) (node (lf 15966585309320) (lf 14039999593500) (lf 15966585309320) (lf 15966585309320)) (node (lf 60661447) (lf 30118297676) (lf 60661447) (lf 60661447)) (node (lf 27576901) (lf 15968193531964) (lf 27576901) (lf 27576901))) (node (node (lf 23798817423) (lf 200035) (lf 23798817423) (lf 23798817423)) (node (lf 62742183) (lf 24200636446) (lf 62742183) (lf 62742183)) (node (lf 31867640461) (lf 16246165788732) (lf 31867640461) (lf 31867640461)) (node (lf 65918635) (lf 8386823469955120) (lf 65918635) (lf 65918635))) (node (node (lf 6564361) (lf 28496930880) (lf 6564361) (lf 6564361)) (node (lf 24340417173) (lf 14043220831276) (lf 24340417173) (lf 24340417173)) (node (lf 15725791765) (lf 11703822603276) (lf 15725791765) (lf 15725791765)) (lf 33353271))) (node (node (node (lf 39657095) (lf 211217) (lf 39657095) (lf 39657095)) (node (lf 5299825684777029154) (lf 8736602387921944) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 49640628) (lf 15418152484922) (lf 49640628) (lf 49640628)) (node (lf 24422941) (lf 8316450967156756) (lf 24422941) (lf 24422941))) (node (node (lf 27417449604) (lf 203069) (lf 27417449604) (lf 27417449604)) (node (lf 6588487205) (lf 23386414108) (lf 6588487205) (lf 6588487205)) (node (lf 27030030985) (lf 33344778336) (lf 27030030985) (lf 27030030985)) (node (lf 64342693) (lf 7329778860313636) (lf 64342693) (lf 64342693))) (node (node (lf 13380115) (lf 200053) (lf 13380115) (lf 13380115)) (node (lf 10700453750263824) (lf 28495620126) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 32132931275) (lf 11291504691208) (lf 32132931275) (lf 32132931275)) (node (lf 17074804303) (lf 8389848737566780) (lf 17074804303) (lf 17074804303))) (node (node (lf 79387) (lf 55674452) (lf 79387) (lf 79387)) (node (lf 48058007) (lf 24473267246) (lf 48058007) (lf 48058007)) (node (lf 60951) (lf 6203875723856908) (lf 60951) (lf 60951)) (lf 17144231350488)))) (node (node (node (node (lf 75397) (lf 32827965) (lf 75397) (lf 75397)) (node (lf 10069194215795726) (lf 10877021469712) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 31740441) (lf 12805998670900) (lf 31740441) (lf 31740441)) (node (lf 25473561) (lf 11015017736206) (lf 25473561) (lf 25473561))) (node (node (lf 20573393541) (lf 210207) (lf 20573393541) (lf 20573393541)) (node (lf 10767881) (lf 25004373016) (lf 10767881) (lf 10767881)) (node (lf 17070641) (lf 26876088384) (lf 17070641) (lf 17070641)) (node (lf 15491736383648) (lf 16240118650918) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 6132957785691270) (lf 213327) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 89647) (lf 27669331996) (lf 89647) (lf 89647)) (node (lf 61709003) (lf 29975199786) (lf 61709003) (lf 61709003)) (node (lf 12674634408839208) (lf 8319476771639332) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 28635900563) (lf 51195928) (lf 28635900563) (lf 28635900563)) (node (lf 8527424343074466) (lf 24471694376) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 13040392721) (lf 6626362533106696) (lf 13040392721) (lf 13040392721)) (lf 65922739))) (node (node (node (lf 18092549) (lf 32830049) (lf 18092549) (lf 18092549)) (node (lf 30107057304) (lf 25002275856) (lf 30107057304) (lf 30107057304)) (node (lf 49112747) (lf 15417354534964) (lf 49112747) (lf 49112747)) (node (lf 47643) (lf 7330463102296078) (lf 47643) (lf 47643))) (node (node (lf 11278859) (lf 207143) (lf 11278859) (lf 11278859)) (node (lf 23800925833) (lf 8740313239693336) (lf 23800925833) (lf 23800925833)) (node (lf 30791801541) (lf 66649152) (lf 30791801541) (lf 30791801541)) (node (lf 120551) (lf 15966582919216) (lf 120551) (lf 120551))) (node (node (lf 10884489737) (lf 212315) (lf 10884489737) (lf 10884489737)) (node (lf 46489255) (lf 28486707228) (lf 46489255) (lf 46489255)) (node (lf 28105348805) (lf 14527771484202) (lf 28105348805) (lf 28105348805)) (node (lf 120427) (lf 6626916852327466) (lf 120427) (lf 120427))) (node (node (lf 14433815) (lf 51207214) (lf 14433815) (lf 14433815)) (node (lf 16017941) (lf 8953895522463784) (lf 16017941) (lf 16017941)) (node (lf 15421268398224) (lf 8317823746088968) (lf 15421268398224) (lf 15421268398224)) (lf 33484556981))) (node (node (node (lf 51726981) (lf 214279) (lf 51726981) (lf 51726981)) (node (lf 5263726380768838660) (lf 17061790150672) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740170269) (lf 27696602166) (lf 8740170269) (lf 8740170269)) (node (lf 108187) (lf 16239310198804) (lf 108187) (lf 108187))) (node (node (lf 10342375949) (lf 205107) (lf 10342375949) (lf 10342375949)) (node (lf 7930664459) (lf 21238922268) (lf 7930664459) (lf 7930664459)) (node (lf 14112034373) (lf 17482160601164) (lf 14112034373) (lf 14112034373)) (node (lf 28625445) (lf 14319999819844) (lf 28625445) (lf 28625445))) (node (node (lf 23794621065) (lf 207209) (lf 23794621065) (lf 23794621065)) (node (lf 90673) (lf 25005945886) (lf 90673) (lf 90673)) (node (lf 8318658068976780) (lf 5005819820644360) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16805829165) (lf 8175717504284722) (lf 16805829165) (lf 16805829165))) (node (node (lf 20574972553) (lf 83520) (lf 20574972553) (lf 20574972553)) (node (lf 32932981413) (lf 32812) (lf 32932981413) (lf 32932981413)) (node (lf 32941386389) (lf 13490529011724) (lf 32941386389) (lf 32941386389)) (lf 65400503))) (node (node (node (lf 52252295) (lf 210195) (lf 52252295) (lf 52252295)) (node (lf 24607806119) (lf 22588444696) (lf 24607806119) (lf 24607806119)) (node (lf 49114799) (lf 27429214266) (lf 49114799) (lf 49114799)) (node (lf 59095765) (lf 12116681580580) (lf 59095765) (lf 59095765))) (node (node (lf 10611335695) (lf 200005) (lf 10611335695) (lf 10611335695)) (node (lf 8199099941) (lf 47212572) (lf 8199099941) (lf 8199099941)) (node (lf 28104297097) (lf 34156379256) (lf 28104297097) (lf 28104297097)) (node (lf 27577895) (lf 6626366291203108) (lf 27577895) (lf 27577895))) (node (node (lf 47000211) (lf 209269) (lf 47000211) (lf 47000211)) (node (lf 46488744) (lf 33327476766) (lf 46488744) (lf 46488744)) (node (lf 32132404935) (lf 12253577372680) (lf 32132404935) (lf 32132404935)) (lf 12885122300288046)) (node (node (lf 15480339) (lf 30115952736) (lf 15480339) (lf 15480339)) (node (lf 14445081) (lf 27426068526) (lf 14445081) (lf 14445081)) (node (lf 126681) (lf 6274519346467852) (lf 126681) (lf 126681)) (lf 33484820696)))) (node (node (node (node (lf 75399) (lf 130687) (lf 75399) (lf 75399)) (node (lf 21650814607) (lf 12388846819344) (lf 21650814607) (lf 21650814607)) (node (lf 10985779032510488) (lf 47218740) (lf 10985779032510488) (lf 10985779032510488)) (node (lf 59093717) (lf 12116139991054) (lf 59093717) (lf 59093717))) (node (node (lf 27017945737) (lf 218399) (lf 27017945737) (lf 27017945737)) (node (lf 6587435529) (lf 14588952215576) (lf 6587435529) (lf 6587435529)) (node (lf 35395) (lf 14596199980096) (lf 35395) (lf 35395)) (node (lf 54885) (lf 12254925841450) (lf 54885) (lf 54885))) (node (node (lf 7259959083474566) (lf 203089) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6589009423) (lf 33317486620) (lf 6589009423) (lf 6589009423)) (node (lf 105037) (lf 15348108648484) (lf 105037) (lf 105037)) (node (lf 12674634408300584) (lf 8174891259944998) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 12389946041476) (lf 51181596) (lf 12389946041476) (lf 12389946041476)) (node (lf 92725) (lf 14178781265960) (lf 92725) (lf 92725)) (node (lf 30253883085) (lf 8174887233413128) (lf 30253883085) (lf 30253883085)) (lf 15733664309))) (node (node (node (lf 9710085) (lf 197891) (lf 9710085) (lf 9710085)) (node (lf 20003) (lf 37781520) (lf 20003) (lf 20003)) (node (lf 65894059) (lf 17066621988916) (lf 65894059) (lf 65894059)) (node (lf 63051) (lf 8175712672446478) (lf 63051) (lf 63051))) (node (node (lf 40704651) (lf 203051) (lf 40704651) (lf 40704651)) (node (lf 31319216805) (lf 33325903896) (lf 31319216805) (lf 31319216805)) (node (lf 8036082504795268) (lf 28506630216) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124651) (lf 12943194355762) (lf 124651) (lf 124651))) (node (node (lf 9575653213214728) (lf 207763) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 62743215) (lf 63516) (lf 62743215) (lf 62743215)) (node (lf 31863445133) (lf 16795916888106) (lf 31863445133) (lf 31863445133)) (node (lf 29152811) (lf 8175716430542890) (lf 29152811) (lf 29152811))) (node (node (lf 48050839) (lf 24470388790) (lf 48050839) (lf 48050839)) (node (lf 30698005) (lf 17065815596076) (lf 30698005) (lf 30698005)) (node (lf 42515) (lf 11014211902476) (lf 42515) (lf 42515)) (lf 17075377121460))) (node (node (node (lf 10228231) (lf 201993) (lf 10228231) (lf 10228231)) (node (lf 12392097727620) (lf 12527360030744) (lf 12392097727620) (lf 12392097727620)) (node (lf 16793233949) (lf 33333768246) (lf 16793233949) (lf 16793233949)) (node (lf 8811378329097370) (lf 8596276678510612) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4830535838627795972) (lf 205113) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 5372023466279846922) (lf 22556) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14116229701) (lf 54065230) (lf 14116229701) (lf 14116229701)) (node (lf 62247653) (lf 15970877886544) (lf 62247653) (lf 62247653))) (node (node (lf 28097979021) (lf 203117) (lf 28097979021) (lf 28097979021)) (node (lf 6589010449) (lf 15414394388510) (lf 6589010449) (lf 6589010449)) (node (lf 10892383759) (lf 7327988395808776) (lf 10892383759) (lf 10892383759)) (node (lf 6561611424266754092) (lf 7331843665856572) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 29165431433) (lf 33337176128) (lf 29165431433) (lf 29165431433)) (node (lf 16792832788628) (lf 54041644) (lf 16792832788628) (lf 16792832788628)) (node (lf 8600134121530516) (lf 16789063919628) (lf 8600134121530516) (lf 8600134121530516)) (lf 64868023))) (node (node (node (lf 9804456457) (lf 206101) (lf 9804456457) (lf 9804456457)) (node (lf 8104935923207842) (lf 17062862805016) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 66942639) (lf 30113579066) (lf 66942639) (lf 66942639)) (node (lf 48719) (lf 14315704852516) (lf 48719) (lf 48719))) (node (node (lf 4866635141830415366) (lf 209221) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14645746219) (lf 14043220831260) (lf 14645746219) (lf 14645746219)) (node (lf 31327621769) (lf 12937537026056) (lf 31327621769) (lf 31327621769)) (node (lf 62771943) (lf 8174890991509540) (lf 62771943) (lf 62771943))) (node (node (lf 7400970914441363) (lf 201607) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 46485648) (lf 17475986585630) (lf 46485648) (lf 46485648)) (node (lf 8389164252632206) (lf 15964429144072) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288291503)) (node (node (lf 49100435) (lf 66668158) (lf 49100435) (lf 49100435)) (node (lf 31752759) (lf 28499814446) (lf 31752759) (lf 31752759)) (node (lf 108183) (lf 6626775386841100) (lf 108183) (lf 108183)) (lf 32831035))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7822d43fc8ce6dd8dde6c9847e2ad9ada12290fe5e69b3217e9abe02784c6133857e1e89b6a6d18dee0b787c6211870e469908a458850e7e09ef37bc9acd7f6d1a24be91b943fc8862339b767dd8dde43f97a76cc979b3a38ec543fc8ce6dd9b265e19ef21e89ace6d1864a1f188465dd979a23b97a5233db262ad9ada1229fda6d190fe1f09f866d388ce6da857e3729fb21319b62017809e2e79fe66af48cf7f69b461f09f866d3902e2335ef319e9ef17e1c48a1e49f85233cfce366853237b88ce38b5ff325180ae378897d7f5cb922e79b62476c94602b8de226048cf3f38d9a7f69b462ad9ada12292a642291da4ae92de3d78f522e48b9e3538f1a6d8894602b8de226184ce28f87922338eb26db48cf6d387c22a69abe1039f7623388d221085fa1ce9b320129f9b3a385d543fdb2643f857e6da8dee3f3850e11f9f9a420915e7f55ef37bc9af97fbcc462f05f9b366979543fdfb26d88db27fb9b6a3f38dee14c981a14c8dee11f84de286862e0319ace7e686f1427d09e43f5fef2ad9ada7ec9b622e780827f69b461228dca13184c202787926af9b4e7f9c40e7f95feb4be91757f9db4e36c893e7dd902e3f28f5e4b892e6424909647791f6234896618a85fa28f9b6e6cc9fe33a38ec97f6c47e2ad9ada0b78f1e1f1871646890824b69fda7ec9b6236c8b9e7f7cfca3d55fdb1f1847e3c78ab66b682de1c591a64229162143857e6da8dee7f5ca1a13780c66be862e6b39ef30a786f52adc48a0298ab66db8dd613184ce15f873e1ea879e1ed9b6a6d39b466dd8d9a40b9ef17f4d1625c1d2fe4694ab7029848a2ad9abe5c1873e1ea879e1ed9b4e6d19b7640d84863c78da67bc84c63568d5e3729b6a3f38f524b6908245791a27e59b267f4871221088466cc81821755fd31f09fcf19b84fd7e5c48614c87c67f45ef33c784867f557072ad9abe029848a13384be3648dca37785626da9b265c19b326dd8fce1439ef20739f930ad9af97bccdee05e9ace615df82606d15e42097974a88e2d5c1c48a0299ef212f8ab66af818217486e67d34ab73aa80a6122819a5e59b325c184ce12f8ab67e58d623728de2377856218a9b622aa9b4e2959f926dd9b6a3f398566c99b461f19fce60657075e59b32029873e1ea879e1ed9b4e6d19b7618a90361218f1e36997067ec9fd7143856215f9b266da87c63f38f524b6908245791a27f4ca1a5e7c0161c557076dd9b460668eaa1229b622aa8a565c184c6158857e6c99b6a1f18fce5e797ba7f3cfae1f98bf23fa57071228d5a3578dca12d9b6a5c185326c9865e7f2c5027f1c03a174579705b86022ad9fc61ea9b4d2adc19a3aa80a612284ce3588de23779b626dd8a565e59b4e2aa978e1d39b460bb88521cd4aab2ad8c922aa579740d87725e550d349f90d17f1c73e39d84821e787b66d19b762118da640d8f1e170917645f908242491d64b691aa2328f521ff87117f0c07a24f879e1e89ada6dd840e2e781c225990ce7efd2f247c5fbb3c987357edc66217244bb0299ada0279abe017802e00a893e1228d5e3588d923728dd637784ba6da9b6e6dd8a562e7896647a91f2420909245791764a690ce7ed9b321208e7605b860217081c2210840e2399b4d7edc5d218b866a199865e6dc9ace6c98e7237a80c611f8d5613a8f1e1f087326d15fb312280ae37884c57ebc16e6af81766b3828a7eac62e1bd5fa74af9fa34bc914d7e6c29e6be5f977e59f9a6b65f9f2189b4d7e6c76e1d2877e6d39b466dd88623778f261cd802e1335f9702984ce3588dde6dd87721d39b4e6d19f9321882ee1cd5f8f3a685d17e2ceba45d92fa4ad5f87214872a1cb802e35884cd510dabe1ab9ace0b4824e5104ecf3b38d5e3b55f8312080c619284e17dfd0de7ded31a44b423f3718e5908ec23a00e823d7dbd6ee52881ee66e597b65e9f6e5238b0e524597b52299762c599797ddc9326d35f73416907265b5f6f2ca8b1e6655f6b02f8dee1385f670628e8e17652134b592117d8db266ce86326cc4e6b3428c4e2d78d29399ce6a3568e657d7c6c25405f5b3428b8230f8c116c6c52a1449b197d5cd0a3148d2d7d4cd0a2cf8a2a2be4b033438b017d3c1820735f4b3a68f0d7d1c86e1ce8d7e1765f432209f3f40690163634a1b37b84e5283ca1a2fa8a0d7cec9462ec8dda2615f373a58e9232f5f3331783d17cbcc5e0f54e3f4c2924538ece3e34e8e397caccde2e984167c9d24a4bd911d7c8d11a4c292857c7ca222975f1b3138d0a2d19f123248d257c5cd0e2658a2a2ce8af92c0c9962c05f132659f0f3428b462be5f0b3428b5233c8d257c1d0123cb87353c5ce9a1764f133c58d6e3c45f0331883d521ac3e622688490f6df02175886a32f43c70f68bf20f15f03219818e1755eff1a88509610cdc2396582734183e27be5523548982662787ee610552355295221fa9515609c8121fe98257bec36e10c5ef705f818632f5ef33618d5e02984cd7bbc2ee1cc5eeb11e84a9) (ReplayFast.packedGroup 6 0x6af809e13387ae1e49b766d1a02e3b58a3e2a69b6236c909680960334b792fe4a9602f2e48b9e6d8a02b25189872a68985809c93e36c8b9e259602312280a61ea84cd3b4c0b26ce85e65e94a933f38e3929dca9229d8cbd2add08246887150c6c4ba02c9b3a122831a7ec9b6224fa02613184c2017809e0299abe6b685e618686126cc9b6e6d38ab63a387ae6d19b763b48db22e7a021809c31a7ec9b6224f84ba02c9b3a3648dd63779b6e6dd861a17a86166af9b326d3809e80181821ea87926b69b460778b9e020a02328f909625951134be91a142ad0aa44452e342792e90c6c31a6dd92e236c9fb26d8601f6af9b4e6dd84ba103970b40b88d14b8d70a6d3831a6dd902e4b857130398c114b8d2e25c4578f25189854b8d78e6af80b26ce970a6d3892e0c69b7612e80ae0299b626b6840e2e788d247790924b88fca3d7601b03b8c11805cdfe398600f3f28f51802d1f6800d2ce4b9578f027971302c9b3a12284c63729b6a155970d5c2c31a6dd80b26ce848a680978e1ea9ada800809e1319fb23729b626da8b9e1558fce5c29fee5c460035e387926d187aa6b6831a6dd84ba6af80727ec9b6224f8db22e790962598a3e8008a566db8dd67f860036af9fb26d8831a6dd8db25e387aa6b6807224f8b9e12e87926d1909625982de3c780b26ce848a6cca0028038dd61318026802908243c91964b6831e0c88f5606b882e20a86d1802c16e5e387aa6b687926d182de0c69b763c7848612e848a45d91a216f871639f87c66dc9b26385869e14050970b78f1e12191ea47d908242591a243e92e68028715804c80a3d5600f6d89abe7e29b6d802cf56202831d5e3c4ba7fe9b625c08dd66dba0066af8aaa295978d801c48a02784bd7e2ce76120816e2959f895c0c48a130431b1228dde0c69b4e1eb84c1510c0e214050f74bf9199233c62e02c9b3a122864218f9b726b388c70628f150c6c8ce37784ba02c9b3a1229fb213084c61ed87a200a805e0279ada6d19abe103892e0c69abe6d880b26ce848a21085d61728e8e1a39b6e2aa94410c6c4860b788c647591de420909246890f6286831a2009701233cdde12e80b26ce848a6cc848280084c213187b61e887ae0279ada6d19b4e6af892e21188cd7e2df8a16f60036cc80b26ce9f6218da0020389acd800db3202c9b3a122862e7d8863a1408e166dc52c742992c57ffd2fa4575ffb12280ae37884c9510ca565105ff71228dde130516742491657f9c09e13344bb12e9b461cf848a1d2874e6b69b760298dde1335fcb25280e62bc8e122695f9f7e79b3112ec4ba6b6848a1cf80a61338d623779b760bb87361dc91ad7f0d1767ebd08246586d55e6cec23a2ce863a28cbd46bc8526d350ff1f49f61432c6d645792fa4654ab70279abe00a80b26ce848a184861a6d39b6e218c8627e6471f1228dde3c984ce00b873112ec76e1df9b4e6dd873e12284b902cc48a2ad9ada02c873e1d2876e1df9b466d39b7612ecdde133802e2149fb9090d2fe45e40b32ad9ada12282421589fb26d884ba1c7979a6cc866e02c84c6009850213e8e0a1f087d26da9b4636782de43288466d387ae6dd8b9e3f38f1e46b8715432c2425e69b32158866e12280b213180261408e166dc8e7e13e87d26d1809e6af816e1f0871e12e9fb26d88ab66b690ca28687ae46a9b4e42485fa45f85c102ccab66b68dde6dd82421589fb23728a0e7f59b6a3f38d92356979a6cc871e6d8808224f848a13f850202c80e26b381761f49b460b78f1e0088f5643f907d5e6c562122865e7eb84c63568d5e7f2471f15884ba12284821219b326d1865e7eb84c63568d5e13f871e5e65faf009802a1408d6e174579b19785cd12edfb26d8848a13084ba12f51af3d591a243fd2fa4b650cb6b69b762e78db2020893e6d182de3c78a1a468908243c91ea4b683220c789663d581b620b882a5c04a1b0b7870d236d09646b48cf103816e17e88c616d9fea47542432339b766c9847e2ad9ada2369b6e43f9b4e0909b3217f8a1a017809e02b9abe6d88aaa103816e36a8a565e39fc20709b4643282de1f1884642091a21c34a1b2339b7623690fe6d39b6e0909b3217f8e763779b2611f8ab66b6848a13184ce143857e1e89b6a6d18dee0b787c6211870e46991aa4229092458917e1379fae17042432339b7623690fe6d38dde6c9847e2ad9ada12286625e684c6133850e15f87a26da9b460b787c6090816206281826b39abe03180722869162422908646980223548715090dada6d182de37b847e6809a0617485ca3608ea23a6884221e9b721c391a642291621378a1a19580b26b3805a0bf8c0a1148af6090579b6db809e02b9abe6d88aaa295862a5ed50ff6db8dde12287ae133802a02780ae6af9b622aa8a565e386026cc866221585c9236c8ce6dd8dde6c9847e2ad9ada12290fe6d387ae13084ce236850e15f802600a884221588526da9b326d18dee0b787c61c391a642291621379f826be862e6b3844e)) (q (ReplayFast.packedGroup 6 0x12d9b4e1eb9b763f38fe1353d0a64bb44b702c9b3a24b88360078d4634f831a15a9b6a0f6850e02c9b3a1b5919e4248fd24aa8e2d007c31a20d856a6da801e37a9b723fc9b4e353908a1e88f2a1f4884223384b53fcd7a60078d4a34e831a20d856a6da88c66cc848214384ba1e487aa1eb9b466b69b760b78fce3fc88ce1f0871646890824a892da50f8e393fcc31a20d856a6da87ae6dd8fce0078dea6dc83da3f8c69e5df88d33f88bee3fc401f4759b4e20d80b26ce935e6d1801e23387c22ad893a2344ab72319b3212084ba1ea87ae6b69b760b78f1e2ad9709007c8364759b4e4d79b460f684ba5e4831a20d856a6da88c66cc84820f687aa1eb9ada6dd8f1e366970a42091764a685be0078d555c2c31a20d856a6da8fce366850e12e92a24b68e3650fcf5626a9fd54d7c7d27e151d70c6883615a9b6a0f6850e02c9b3a24b8d4e42287a26dd8d9a3f387d223386d638b919e469d2f24aa4f2b20d87d2233831a15a9b6a6dd8fce0f6848a1a78e165df850a00f873a3ca8fe1233c8362319b3202c9b3a12288cd422cd4e02c9b3a24b88862319b326d1884612c84b70c680b26ce892e2319b3212083da1439fc216e44b30c684b612c88362319b320f680b26ce848a18e86366dc9ace38580e25ea935e7d0840310083fe0164d4f02c9b3a24b88d30f684ba5e148cf18e86366dc9ace38580e27bf483723180b27d89b266cc84820f6831a14384ba1668dca20d88ce6d187c61379162422917a46988d26d388461c48d4e16e48d32319b3212083da12e848a8089ada0b787163538f1e16f9b7605b87ae7f99abd233c31a02c859a37288c67d883da12e9b3a122970a233892e6d387925dc84ce1a9809e50f48cf20d88ce23180b27d89b266cc83da0c6850e12e9b3a5dd9b4e5e184b21e787a26b69b767eb9b6e39d90365e0908246591d61b4a01e2345faf0c680b21668dca5c2979f3a08ec55c2db7202c9b3a2319f620c6970a0f6850e6cc9b2620d8e7e7eb9783120915e45d84e200485bd5ddc7925e1570b02c893a6ce48376c98df26dc831a02c88c67d883da12e883602784b250f86a65dc4837352831a02c859a37288c67d89b266cc848214384ba12284ce5c288366d387928089b466b6979e0b780125e048375c2831a02c9b2635188c67d89b3212083da1439b3a24b883616f801243284d920dc0b26ce892e5c2848a0c6859a37284ce6c988c67d89b32120850e12e917645e908242291ba458883613680125e79b461e88fca6dd570b23180b27d8831a1668dca3519b2637c9b7212284ce1f19b461e49b4e1e89b766cc84820f6970a420917616f81766b386a65dd570b02c9b3a122831a1668dca1339b261f19b461e49b4e24b87a26dd9fd26b688ce2319f620f6850e46591d61b4970a807c24610381ce6af48cf80e88cd5c2c0b26ce892e0f684ba5c248cf02c9b3a8119b4600a848a0c6859a37284ce1e49b4e24b88c60f6850e233917642091d61e79ada1e8a04a6c99b327e09ace05ea01d233e04a233816223180b27d89b266cc84820f6831a14385be3518e7e7e0a041812e0466d1816200a88c602c9f626cc84820f684ba6ce848a4579162420908a47592da45e85be34f8d4e39d9b6e37584ce1e787921e89ada6d39b7624b902e807a02e3d6604705888c602c9f626c99b3212083da12ea046458908a45e91a616d85be2118d4e39d9b4e6db8dd68089ada0b787c61c56047058979e23180b27d8a0455e7c8c602c9f626c99b3212083da0c6850e12e8d4635285be45e917e422909245891aa1f1979e13660476c99b32120831a14387c6137516745f91667e060436dc86a66b3603f39f9b7180ec16223180b27d89b3212083da35185be45d908246580b26ce893a0f6831a14380b21b59b397f4c79e1f19b45233c0b22319f6223357831c59fd2136577740b978141fd07e00848cf0f680b26ce893a5dd48c70c6850e12e80b26ce848a5e984b680f892e6d3a02221587ae1e49ada6dd9b460b78f1e121a03a6c988ce1f18716469908a45884de1368df20319b726b38692231603b02c9b3a80f892e6d388560f6848a1a085ca060818a80e9abd80fc3da5eb603b6b382d2093944550fdabe0f684ba02c9b3a6b382d2093943d5e9c3da12e97911c4c47e1f18711219c62e0318866138508742180213b5cdd63b14ed31139af9114c45208b45d711f862e13880c61a39acd0f6c0b26ce83da3759b6e1859b4e17a9b32357848a1869abe0608856175486737c86926dc43db0f69b4e02c9b3a1859b6e17897a50f6c0b26cea0226b6886601780720209abe6d88ed26db85ea0f69b313b4ca9a3b543db1229a0268181820f681dd219e0226b680b26ce848a3b49b6e18685ea6af9b32027818213388660774a7b3a78cbd219c7926d187ae6dd81821229a026818a7a2e7886529eca3e6db8da606084ba1229a02681909680988676d883db2a58a7a0f68e9e32f886623860374bc92bd3b4e0226b684ba1228ed2) (ReplayFast.packedGroup 6 0x1709b4e0079b160789b3a14ea0522ad45c30079b160789b3a14e876a23345bb210801e6c581e26ce853a11e886e2149b326d385de1da88ce45192fa45d85c26dc863a39f85b9170c01e6c581e26ce853a6d3876a6cc85de23391464be847a170862e1a785b66c945c30079b166d3876a0789b3a6cc85de14e88ce45292fe4a991464be917623181e26ce801e6c59b32177849611e85c216e81767d890fe81348c70079b160789b3a14e8e6e34f8d4639d9b6e3b18dce36f9b766da88773f38e2d078c01e6c581e21da91ae80e41e30079b160789abe01d887611e88c6210886e214935e6cc84a205b914645392fa4bc917643391de47585c239b8e766db88ca28f81be09186f5232db4e4bb9f7623248c712588e26d390a621d88ce45192fa45788c66cc801e6c58ebe6c9917a7bc4ebf12588e26d390a621d88ce45192fa45292fe4a9915e2319b323af9b7245d970a1f49fce5dd4ebf45d970a21d84960079b1611e8e7e5e09fd66c99ace1f49fce038850a6da8de636888d73f48e2d231c876125801e6c5847a19885ca173804a0628d7e3a6873a5e19ace6dc87c26c9865603184d9078c876125801e6c581e280e9f866cc88c642985f66d39b6e235879a81487966dd91566b6927e01f91fa6be82b60768a3e2a6a0266d848c712581e27e19b3280e88760079b16231866e19e9b2645e9acd231c4960789f866cca03a21d801e6c588c66dc8ebe05e9ace45e9b261f48f29231c4960789f866cca03a21d801e6c588c66c9917a7d19acd231c496078a03a21d801e6c5847a1f49fce3859b6a1428da23f4803e129908a1ce91526b68d623c68f264b39b764b98f523d5902a2319b6d3afc4960789f866cc8ebe6d3a03a21d801e6c5847a3b49ace7f5865245f97724bc914e8144ed30a28ed200981cd3b4c28a3b45f870609fb53afc876078a03a23391464be91763af970b19fa03e5c24ebf3af9f470a286f53afcebe6db8876078a03a23391464be9176125801e6c5847a6819ace05d917a6c987d27d19fd66dc8e161428f0e00f80ee1ce8afa3588a7e3b24f2b1258f293afc876078a03a23391464be9176125801e6c5847a39d970a3af803a058817a7e185bd5c2c01e6c5847a18b867a16f81766b34ebf3af970a39d8876078a03a23391464be917622184960079b1611e817645e85be6c986521f49fce6dc97776da8e16142803e7f44ebf39d801e6c58dae21d81e280e88ce45392f24af8ebd078c8760079b1611e884221b88526cc9b4e1da85ee233914645392fa4bc91764af91d60789b6e36b8e76170816205d9ace5dd8ebf28f8ebd5c2d7766b348770079b161459709078da06680887621c8a9e0785f876b386521929b726c98e167e157770a2977607541e37e481db076802a078605f35b8ec5816c3420e4883d815cc620f44a7736e8dae6d89b6e02a8a767ce4ab70079b1611e84a61288db62ad9b757f1ce163a69fc614260530079b1611e879a1e59b766b68db601f84ad813ce166b3a04b0388509429c01e4299b15811c47a46e91be4be92ce457915213784da34e800212b603b0079b161dd877a6b69fba6dd5fcf12587d238285727f347d70dd87d62455fbb1259fb980bcdda3de601f39f97817f9db726b39fd739f865205d85bd7f4c01e6c59b4e1da84961ce872a3c987be3f490897ebc67238285725105f9b40c9969233c01e6c5847a233570b6c9850e1529b6a3829f9945ec0c6192847a45e84e234e8d46129970a7eb517b11e915e45892fa4bf914645e84a634f9fad233c4a623384a236b9b762619b6d422c2ee125801e6c5873a1ca8f1a3c987966dd9b4e36d908a2335fbb0bb87a67ee5faf05d864a16f57831938df25e05f9f37c8ee97e6c49619b87d213f5f871f485097d1ce6e0079b1611e85be18b87d23f85eff33b8bbd5e9cc5a3958fe93afd0323af578712587d21ce9f4635c803a142577f24f8a5625957770098ed33b4822d5c2dfea451543f49f91f94d7c01e6c585f21879f9d4bbcec2373902e6dd52ab7ff9145475c01e6c5847a18b867e80f85b92a7ca7e2a78cbd468cdee38d50a718785ee1889abe6cc9b6e424c1827e648c72e788c5422d1524b392e640b8f51420c93e2e789613fcd03e2464fe31258d6e35f850a00f873916cc49618b85b23cac03a012850a35c873916cc62e1258f2a142803e038873a6b38d7e18d85b13cac62e35b8e161769b7218e9b31218c4960079b1618285de1839abe6cc9b6e06088612adc01e6c5805e021807e6d89ada2ec82ee0d34987373801e6c5805e021807e01d9b626b69abe2518bb226148cf11e8db61e184a5231db62028a02d20dc16609381b916dd17645785ba16d8d4600484e116cc5da6cc44bb3108c1112dc53a6ce44b33708e610f6c0aa2ec834d0c6c0ee14140b302a9f39007c3da12e80b26ce801e24e9785007c01e35188c66cc80b26ce831a16c88ce1f090fe6d18ab66d3892e12c431b20d88c66cc801e39f9b720c6856a6da83da))) (q (q (ReplayFast.packedGroup 6 0x1724d333428d3134bcd0a34b4d2b3428d29349cd0a3494503123850113fc48e13f44fb12384f92f1cb822f14bbb2e08bb92f0cb822f04a3b2538a3925ec94625e497f251897d2becd0e2be4d373428d35269c94a26945db12485d9173c49217345d312485d12bfcd0e2bf4af73438af52c1cd0e2c1505734490556c5c01e6c5473712587351cec4961ce473312587311cac4961ca472f125872d7bbc4967bb60b30df9f01115cd161154f333ec8f317ebc48e7eb5f0b3139f09266c99a30460af10b8c822b360ab28a8aad829c08a0524ed33ed8ed1828cd0e2658c11827d1ca44c51773459175826c9e630460373e98fed47ce03647c609733a83e622a8419822cf4e82260933728e61823c37e0f45f7730e8cea7dd608b33a88be814608733c8b3e2a86083341835e10c607f337830e4c544c312284c1483d2f64834ba72dd830e4c59f262e9512b479912946ad2f246a607b3eb8fed81dcb762e9607306b841d81bc98e275606b48a90dd7e4cce67e44fe33378fe1819cc623f960633fb8e0630460530c58fe1813cfa63f9604b0c58419426c02249f9099810c3021065efb3419ef980fcce606b827e1099b7338790e143ad1e643a522b4c69229321cd0a1179b7131acc8631a84192edcb822ed603b06b8b1609d48772e08875807cbf23038fe57fbc6ba5de5fe77958a526f842030dd8d1611684560f583ce080832a04b51934799191463d2d64635fd30c384192efcb822ef5f772dd830e7dd5fcf0ce832e0165fb70f9889a0c284197e4c1ae1055f8f28a8cbd7e1cc4a0f35f773d08ba97d8ccea30e8f424775f473429b717cecaea08e5eff04f9f2d04bc12e04880597bccc5e0f351cb4c291c96ddcb762558ba16dccc5634b52574c692562f85b6f3ec8fb636352374b5923521ac70621a4bbf0cd8bbd6dace0a3985b637bd80596d1cfae3f95b3b0c288be1065b3303f83a5130cdca1304c2b30a8b323475b272e09efd450d1e64505adb33c8b5a34a510f4bd910d6b3cfaa3e88d8d45ecbe2441931a495512f45e912d6afd00e4028d8d681c09a0cf804a0774f332e2900a3cc5a032e09fed5e1c6527a757832e08cf62ef57772e08bbd2edc96a2ed577336f8ec55c2c19a107535f2e08bb54c5c3e622484194c1c41a4bbce1e44252e70f8835e34f8431057c35e43d415b0568026057524b3898fed3bfcef63bf8d8d491c0fe27451fb3d98f6e36351df0c38fe32dd8fe1475cdc23e1513f1c1913e21a929247351af31883cd45ed31a4a04ebf3188ebd45dc3f60808455459d31a4c5515f0928415453c3ea3ff8d060db870621291ca4c2913210c511b2658a1543fd30a4c150f734183ea10c50cf27690a7491930a48250934bd9249422d2464c291093fcd2464c291313f8cbaa3cad24a4bd911e1064ed337f90553afc37e0f34e7f2e08f6a7cd8d8d387d30a4464e1b0f8982634fc41a2add12e4c691152a6cfa629dcf72261cc463f948c726389d112ac08612a487733d896a2ee4867060868a7e348633878e1a30445d73a68f09170cd9a21d431b1238e1e0c642fb35f8d860be873516ec09a07745b736f8e5d16ccdce3b144b70a281cd078c1e20079b1612d81e20079b1619b85166c941e30789b460079b1611e85b26c9866e1a0869e1a69b3a6cc9b726b385de7f5917e4bc914e16e45b30789b460079b161709b3216c9b6e17d85d516cc8626d385c26cc862e0079b1611e88e221085b21779b3a19e867e6b39b7205d8e7e37c916617145b32189b4e238885e21688421709b3218b81e26d1801e6c5847a16c85b61d787624be9ada6dd9146231898612a48631709b320789b460079b161d485ee16c45d71d185b31709b320079b1616c917a4519ace4be86a68079b71170c01e6c5849219886926ce9b7237c85d645792fa45185c218286061839abe6d39b6e2159091170c1e26d1801e6c585bb1d185b30079b1611e84a2129805e021807e01d8dae36d9b626b69abe6db9b762a69f39078c01e6c5847a0789b3a14e85ba80e886217091464be915e16c9b2629d8ab66cc868e2199acd2adca7616c9b2616ea03a21885c245192fa0079b160789b3a14ea01e45ea04129dc01e6c581e26ce853a16c858a29d9f6224e971529dca766b385b26c985ba80e886217091464be92ca457801e6c581e26ce853a125847a06285da3c58e6e6dc864237c84de3ba87c23fc4a7716c9b2616ea03a21885c245192fa457801e6c581e26ce853a125847a18f917a0319b321388df26dc8f160609abe24e8a7516cc5ba80e886217091464be91760789b3a125801e6c5847a68187d216c8d3e3f88f2a2ad85da6b39b3205d9fd616f9b7239d8e166db850a13f80ee1678f0e36f8afa28a8ec134fc5ba80e886217091464be91760079b1611e86821a7869a7f99b312adc0e2232859e13e48630789b3a0079b1618188626d34a7716ea03a0079b160789b3a14e860a09385c21b488cf43d9149232ce0a81248c70079b166809a0629d45c3) (ReplayFast.packedGroup 6 0x2fc8c0a28462834a29f29453c89e4535537871895d549d5261c1953589fce32044a27b43092ad89dc18289cc08a074626f2888ad189ac312534625b33ca259564c3660d79591899c08a84462633138b5e34d60ff33f898e83f625f0f8a081896cb5a34c60af263a0ad895c1fa884e21210b60cf3358956833612f263a12d892e24a896a256799861e6fa625b177860a1819bf1895c5ee17c9bfd892e24a77e9bc617e9de5892e24a6f0861277b6253177860e1819e81893c5ee17d9e99892c5e61789bcd891c0a6890cdde13361e3878924184bc0fe84b623f3358ba927ec9fa2788c11380ce063808c1188eccc62ea623737584cd24acd16344892988cc95681d61b7255a1b588bc3e633a88aa1075b7f6df9ac20989c3d880e202281622b387841d4c1d3060e9512744991cd0d4d12e87d43470d4802e0d162273828509888ce1e825515f0d783e2309830e337908a2ea92424949f7a44a915e10b621f4969115834cc1e83461f387c9115886d1fe008621702781cd838e0e238d4ed73a38ed5884e1062b5620f3248d25882c1821746207035a0a5880c0965e361ff49b802187ec10209e61f73318d1d87cdf7a84f61ef3db8e466af61eb37f8dc236361e76af9055878df7a7be61df0fa8435876c09e13361d73a08d8d874c6a23c361cf3958fed872c1ee10b61c747f9159870cefa3bc8d8d86bd0563b6a1ae2b543f7016821f0fd821e11561bf0f8843186ec9a630460cf2e8a0ce29a61b73359f1e8338ba186ccffe49661af48e914210d61ab4459f7a48aa143850842d869cd723de61a33768975867c37a054619b05e81cd865c37e0f561932658af5863c3e2106618b049837a81561870288979860cc0e0f3617f37689815c2d70a2ac617b07b843585dc98e2b242232608dd22ab421b0868222016617344b8d1d85bc13a0f1616b3e99055859c13a0f561632fa8c0a0f4615f3938d8d856cde25e361570519f31854cc0e0f5614f0dd83d5851e1462ea614b81da14738f928634761432f68acd84fc3ea7be613b3a08ec94bccc3e4bc61373878415840c1ae8406117262a115433c95633590ce81d6133028897d84bc35e07b83a644392cd84ac17a075508b4228ba9849cc4e34b612333683123d38ba9276cc363cd8bc62548fce276611f32c8ab1846c19a2ac611703d8a11844c0ce053610f053803e0cf610b4158eda10e8ad2841d23644e61033398e1e48784163208a5d83fcbe248489d583ed17a0e960f7023814d83cc9da429d0a62e852cf44d92324b360ef2f689d183ac08a075803a05360e72638acd838d2664a960df0258979836cdce3fa60d728b8cbd834c95681d8a5a833d22649360cb11583fa24660c7376897d830ceaa40e4f8b28a8af53dfcf8a3588f7d82fcc5234d48cf7ba88ce1b860b73208acd82bd25649060533138d257fbcdc625f508b42283a57f1ccee30f8d257e2c0ae37884cd2b2ca222b25f6b1e7856a1f95f2b334a0b56ced35e5dd833a25f5b1b39588d15dfcc063fb531b02a897d4c2ca2a2be52ff3168e562848c063fa52fb33c8d254bdc99628152f333b8d2d4b9c08e0258bb94b7c0da30452d725b935d4b4ca5a2b2922a4864e7f3d88e7d4b3ccfe82b52cb337a0514aecd064b951df33791dd425c74e42552b32dd9f294a7ccea6ce529b1809f8930accfa30a46c71b19fed12acdba12a529336a977d49fc4927f1527b1499b19286c48628651e714d9f6910dcd0610d44db11f84d91c5c4861c5471b12187191c3c4861c344e311f84e113ac47e13a44df11f84dd16fc48216f45c712085c5257c93e257496324f8961256c93e256496724f8965129c47a1294acf33f8acd2eacb762ea4ba32dd8ba110bcd0610b443b3418439411cd024114adb33f8ad92b5ccfe2b54acb33f8ac92b4ccfe2b444af11e84ad128c47a12851d347991d1497d29249750af4a490ad449d292449508f4bc908d42fd2f242f52674bf9265421d2fe42152774bf92dd47bd2fe47b514b4bf914949cd2fe4ae40cb4b580c9489d2d648950e74b590e542cd2f642c50a34bd90a1480d30a480521f4c2921d496d31a49642e34c682e1471d31a47151e347892d149bd1e24ac51ff47891fd264d27e26450db49f90d9430d27e43051bf4b391bd43ed2ce43e4d574be8d5541fd2fa41f526b4be92c9435d2fa4354d574a68d55499d29e3554c8b49e8c89498d272322525f49d8c89496d26a322520349b8c892f8d25e2f850ef4998be142cd25a2f850af4988be1264d20226442e343b82e1032d0b203250a342b80c9008d0a2008508f423802182ecdee139c47e1394433341843182dcc2e347ccfa3474bb73108cf62ed4ed33448ed16b6cd0a6b6607b318a079809c08280948cb12388c97f5c4827f554431239441219c4922195f671249f651c7c7a21c75f071259f053c5c4923c544cf12284cd132c48a13249772518975260c94626042ff2e382fd131c48a13144bf12284bd141c48e141450b1238509172c492)) (q (ReplayFast.packedGroup 6 0xbb873513ec4fa13f80ea21860c730f9b26831a15d25fc9ee4b9897d29ac1921764a632988c6629a6487167858a38298417fbc9ea7fb648307b8acd91fc0ce05263d3377a3d191edcae0e79b0191dcdda028978d91ccffe3fe991191bcd6235f8ec191aca228426167341a165919cdde13264630858afd917cd0e26584b9250c9428ad645b4e1938e016645710b81e62c142072658205914c0fe2764f473d08f46617644f07a8435912c5a62136447009802a08b64433138b46446643f28881ee10ba43b8418acd90dcfbe2679f5990cde022df9e691c8c94a2e18c110bfc7220dc82fd860cbee860642f125848e1f9642b2fe8b8a1cd87e5904c37e90483d58eede8e7a48a4a7a661b32858a0a371978d429c0ce0228151273cb763359201047d0a6273411b046800204761670faa1b11efc37e85947bb1ef87ba3c987398a2c37a04a83c934aceae5a44cb72d38d2a2fa8bf22be8cb61156233335a231893c5428a26073339a071433cc1e433618f0b2a3b91c4c74e1c46147331a1452dfc5de8934993334a18d0b8cb7e0b849432508991905cd129055a933769a91881c56e88162db385a2d98b3ccf28b3630f03aa30d6c3ce9a6c35b1f0609b1d6f2c0926f26427314a04d848cc2684844ab11e84a94a4c07a4a4527f1a2927d852cc1a331a149857cc3e85762471eda24512ecb8212e4aef7d68e122bb8f0d4b4ca224b464230fe8455907c45a0dd83d645d812d906ca228c464172e1894a3188fa630464132fb87e5821c946253a085903cc3e33b935d6cac94e360894a35d8b4e6ca8af9902ccf234b62873e99a896cfc9463628d663128bba4d783363de501f4078cbd6cac2163c28af56c2c57a131527b6c29b3e49e9de214f9b296fde2867cb5bd36f49bf5901c49a8b286228bc487b21e8cbd8fccfba8fc5b3f6c29b3e77f851a78f62c7331a2c687d640315fa3d58ffc3e647763fb3118bb98fdcc622e1894a3eba3f30df8c118fbc37646b5f237ca9f227ed43530d48431783c8ae0c58cde3864a3728d87461d09e2528dde0e1da9eb5081c20628d8af98dae13a3b08e86415615f33b8bb96a4cbb22605a4f391a15d477cc264774d470628e9a3515a47095a36968fda4668f86061889a9168fda3e1859a4d80ac0a2374a0298fac92213b87e58f9cee265163df17285ce00aa3dd479cea6363447f11f91e5881c2ae88163e30358149691daa26a1860e69162e3027a2e18f7cd5e13163db06085c98f5cdca8f4c09e13140f303c80598f3c58a5c363cb3c787198f1c6621bb63c3372858202484c58e7c5768e763bf45590c20424ecb3988d6e3b263bb16186fd8edd9f241a99e18eccac252463af27f81518eace0a14163a703580ce1aa63a30f99f614a6cdaa4a6639f382a39b0358505820ce7616f512f820912e7ca639738584fd8e4c0e213e57e307b97f1512d7e207b94493aece723ae638f6919a861449a598e2c08e054638703585018e0c0d613e637f035a37b38285018ddc24e1b8637302d81118dbc24a8dac0b604252ab4aaa34d8d9cf1e3d4636302fa3458d7ce16140635b02f84e58d5c1ea07c96d98a2cda237aa28a129635337a8e318d3c0c6195a3458d2d96e65a905e65650cb43284dd8d1cdf213863430628f158cfd28287d62f73dca2f587dcc1a87d574b29297498cece328cdd26e45c544338594418ccc0761285a8b3188fed692da4a6a2854a68f5a4b14e8556692632f0628686174632b01a9ee98c9c0ee0388af98c8dfa63ae61d33a08e162baa1d18c7c9ee7fc4d471a585d134ecd3a3518eb98c6c1128c5d1fe4315adb31584666b663132638b1a2b3630f3039056385869e1f785098c2cf261cc6307022828284a630327d8dc602589818bdcc620cd97828bd8bc1833cc1e83360db36fa0d98bfdbfe77e86267a662fb3938fe91c4cf1e1c462f73eb837e882cfea0f49deb0258dc627d897d6c7c09e0775b0f19a85d16c2db0e150852a1569b096c3db0e153851e6c75b0f77a9b0d77cce9a8825bd36f49e1a17c9c196f4c5fa17b9bd16fdde7a6fd861e77c62cb8bda2ca6fc85f66f362cb180a2c98bddc2278885f27a062f38bc85fa1879df58bcdbfa17b9bd98bbc02a01283418bac02600f83418b9c51e14a9df98b8cdd613162df3658eb1851cc1a85162db1a284fd0d4cc1a0d462d722692c98b4c1ae09f62cf2cf8d258b2c62677b622b88a91318b1df2210762c319a9e71790de4217d9dd579cce9a1735e0b17d9cad77ac5367755c131079bef6dc82756f2c57a12f4c6f31b9bca17d85f27045bcb78286026f24c6f79c9dea1899bed109c04a0d344131048c6e1094c7731d90b18afc0a284a62bb06081d18add2ae38c62b302980ae2ee62af3578f0d8aac8c210762a744e923644d8d0607b898e42c8c762b3613784d91318a8cf7a3768bb98a7c026074629b218850921dcc4221d629702680a22ee629336f859188dc09e88d628f05e82358a2ce3249b9159211dd5e758884674e6287) (ReplayFast.packedGroup 6 0x87790f6213a17601c81a20b681f67f5909a4615cd733b92e68315cbf36f88d1479cb862e28ca632a91e51e3cdb21e35cb737189814aaca4a26e895d3efcc5634d478f2e790828028f5d1e2cb9e420a00a3d547870af81d91e0d1b6353876740a8f511d8c37e3178fbd0c6ce0a0c6850603a8c111d7d2aa12b475b6e38f5a6e9475700e802a05447531d5875e1d887861d49cd51d5c75a1d59e2a1d99e051d5c7561e29e111d6dcb672e875a72f47631d79cd21d89ce11d7c78e1e0875e7ae62f300e802a05262cb8b2a2f218a85fe6f0662b0b7831d989cf1e1c550db07f90da461662336884ad987c7c6981661b14584ad985e2be8c18a09984c462898443b0db8439814cb5e814652b1199f45867d22a7de83e294a4cb72d38cb54b8c3ce86783c53d6c2de2e78f1e0c792e23d6654f0c7a54e25940c303081151b3d44e1b397e53a8c02600f834e3a8660f0ba8405982c18a1764e6b1188e69974c59e16380d614265cf973a5d1981dffe444a35a3528715980cd9e271811a8c5895d97fc092132cdca1325d333b89d31172c18a17265fb2e38b820d3648b1eda48997dc0b6018824a04465f33658dee2728e3197bc2626bc62ff033814e00a823571be2fe71b65eb30d8bda0e689d52efcc4a2ef65e79799e121da9eb9979c7421d19e29978ccda22ea5b18a8cc4a33da2a25e065df13586593decf868fe8f79976c16606f65d7031863e1384157035856605565d373b855674062ff974a2fe181860a70862ff9749c06187a2fd974c622189860e6ff5c6f9749c6e6f1862a8bf5c6f1859c6d974de026f6861278865cf14e854a75b65cb7439c8a2e79cf9971c86286e4e9f3a785cd850c30a4ae52f748a9f7a8504b3b2ce92f581aca222c581f22b4a06a80e65c30ba833d96fcb8296f645f828a45e96fcb8a3e160cb117837683265332cca53132dc21232d84623248c9a2be8c0a11565bb31e842d96dd012415641f0188d96295a37f271895d1cac72a1cb803e35c85098b5e37e1f943f30f9a2d5080c2020fca41d96cc30e4ae64570d58c0a91565af4dfa5ab0df8fae90b65a78c08ab1968ce4a3909abd87ec6ce87e654b6938fed4b5cf6a31192d532dc46232d623b306a2398a2cc1a9526233307a231429c2824294ea3317a28929acea229a62a72c7a2a583ccc1e83c508b309908993be4ee2a94ea728b8ea5963c7a28cfcf263e1577f2fa977d5fdc1ee07a97f52c8cb22963a33d967cb0a851659b404a169965c5721be6593040a06d376e30202589823768fe9963cb22958658b20487ee62865873778f8571bc61a6f3501b3908fed25be24225b84cd405d0164069a4e7cf8faa3fa5b8b6e2826271b65832e38b8a1cc657f3c0821595ed8ae07e97dd95dc1fa10e505f65b905e65a6573670905e66f656f947992595ad89a2009741959cc465e0656348a9f7a07ba0b710e84362f6a0b592cc6c25174b4b07aa4b1081cb4a08165579559925957c37e8fa655b049a08d955cb3251f412b04a9f31085c2162d0a55328a8afd953d0fa47d654b3318ba1951c6ca5e865432c898ad7e3c0f60f44d0f3439f8d25cc9722ee549707e949529fca8e29f8af594fd1ee4a9653b0faa44d94dca2a2cea19194cc0fe09e652f03da08d94aca22850c1ee8505b632ff837a6d861532fba151949c30e2ea405300c80520cf4a4729189cd948d7762f18c427fc651f2c69941946c5f6750651701a8dae12b6513029834d6a4c0aa6a4650f1c087e5942cde2260650747891710bfc32a0bf604381097758d8c5268d865037de90f593fcf0286457fb22d97f993ecdd2373935d93dc09a0d064f303da06d93bcdd23b1530b2d09309827e09e21364eb0338059939c1ae25592b10ffc06a12b42ff0ff82fd088c2222a964e360386c252964df319841d04cc1320cc83c5861ca8686157fb33981b610754535fe81ee51464ab92a8435936c6c209e496f25b8bc5497d25e47364d728a8b422ab64d33ab97a185ec3ea85e64cf06a841d932c6761bb422f038822d85dcb0e85d5f5f7d7940d100c40232f64c725ba40d930c8ae588602f2eea02e5dd61ab07b8a2286a841d5cad27a56c482720988165ca64bf3088cd62e84fbf3ef8999277c6ce5d744bb344837e3ee84ba2779f3192eca222638b0e07e8acd855c37e85564a7313a4a592dcea228e5f1f2c59f1d92cc6c209d4bcf07b8a223388d060fa8ffe10d8bce44c8bd24805c1b7af8a567066117254a11592bcb162b35b272fe90553d2cc3e6c94f473d28f4661d644331389962d18a09491cb2a491629730fa29683162032d18996313a20291064ab7df82752f3cd062f3643f3ee90552f3ca2207b8b1690f842e2f3920244c64a72d18d25396cdbe39664a328889cd1add8021ad97c92c0cb4a2c04acb288922a4968bce2b261a7356a1a53d2cf463d299d5927c862141501f3628d82253901d925c17a925649b15ea3d1925c0ce08b649302ba159923ca22263926342c9261922c0a613244ff)))) (q (q (q (ReplayFast.packedGroup 6 0x4e1938e0fe989a433972e1048c6a06b98aa2ed8c8a62998ae30d80fe2c7898e2749206485916642a83a62f7890223e98c65f78ee2411572f908960d433c3fa626a40e2548cee2e08d1651793864e3912248988c662b8c8a62a90ce491cb0a7f150cf58381ae3398a5e2878cbe404a1b5343c0ca547898a26598a630d9245322ccee2e0a4c63228d0e7d48e127cf48c74489226447920e032951e583903e62a8bb66298c3603f8b1e231503f33981ae7c750173038f3651798b262690166308f4262f8cf262a960e032951e0c398c222e81ae104911e424a23262988226c6972d405cc0e62c989a3cd945e40f98be31480ca5478c26583830e34593864e38d262c288223f988d25cb8bfa3e88e263958e4e69398a603f90ce62a8b3e28b98ae81b920a387a07e62283fa4058cbd914c412908c8ba630621f3408cde2dd83e681f9002887503f62c8f426304c0f91498b251798b6462903e622960e032951e0c38cd230b8d1e4a2910e4a18e3e62684769088356303882a20898be9b1972d40fd60e032951e0c38cd230b8d1e40f928595ec3029ab49db27683020e98fce97a64539149899951d8aa2ed98a5914d8b6517918a58380ca5478cd230b8d1e4a2920e4a18e1e914988a240a6cd914cf3658380ca54783e6224931681c830262a8bb69598cf6629a45262f64ff7dea1bd032d89a032a1b786d98c5934d062631518b4628b32629648331882013efc4663ef61b741898c17e7c3c686089fe6a25f7f30c8f4286d5c133dc8bbd462cb2e9509f1662a503f9ac960d2d2c3027e440cb62680ca9b998b52bfcdc23808e61068c0f681540cb58381a251780ca0dd845e240988a6308fbe7d18b0a3268cf211598aa24481e606ba4b26fba22d068d60e032845e240988a0f998c23ff8fbe2c29ada62a8cb662b8a2233f845e0dda52a4bca26232698b26298456273898e079922e2b340cb583938a4e096a69b898b66269f7e6228892032945e6b6846662a8ce66308ffe41c98be82f9f564bca2622c28b4e32598b262998ae85a8b7626381a22558eda3ab92d1032d6a67df988a9b898b6315960e0328b0a3498c9233c98c262a81ae2c58b2a9ba98ae629a4fe5f740cb583989a7df988a22496a69b898b631583e20328b4a5f792fa62a8ce606b841e86a911662b9f7a3c08436079a20e2bf4b4b58383e22d281ae9bc40cb7df80ca31fc62e24540cb583989a7df988a22496a69b898b60f8903e4e2938270481a606a81ae06798aa2d48b3e62998ae26381ee958a1de445913244e91ca48d8ad69208e7a31f8c66213884a4c585be0b7917e462908e47880fa0da9f9e0325c13091960e6269f7e62288925a9a6e262d8c560f898c22388cea70481ee62ba2ce62a81da3b3a4d27085f7f95198c12d2e44e7df8b49951e57a5a9989a9b898b6315a6c9704d60e5e8a54606a9c1186ac3e206b8b1686a66cb58388ba33a945e0f8a6ca62ba2ce62a81ae10791167dea6d19b2d45e9b28b0a2c5a6f33498cf262a66cb9b2945e07b901258383e23e9a16a23fa1ae3b697de92c898e81a98a69bbdf0a62a657b404960e5a9989a9b898b60f88466630907262f8fa623f8fbe8988b0a2d398a662ba57a263a1ad9bae53a2ada22d8aac1aa8aa66e741d98c19b8d8c29b7d07662666db3d88f6a3bf66d704e83d19b4d60e0f888fe10d81ea5f766cf41a98c59b2d07262f66c70e98baa03f8f365e998a528ece9628e66c341d98b59afcc5a3fb66bb3718fdd7aecd5a37f9eb99adca4240e66b3387a6af82598c19aacc5a28562bf2a1a2bd9a9caea3c4648b377a4898dfcd9e8df66a300680121f1871635284e5606d81a138669f33d896a2a85fdb1d39fd931dd13a48d9136341898e07e8c762b6669b0519f2d977c6be97766970dc832a46b6693659906e65a4b6b2da8bb62db668f39985860f1668b0dd84559a1e2a610b668360286c252864b392c97dd99fd3fa41c93f199edba20929ae999dd1fe431810d8fccd128fc52df0de92dd99ae66a73b66731809de599bcd5a817666b74e85f26e843ff36d83fd999c48e12486a93d1cf4667a98723d399d1998c37e0dd89156d8c3726d8652f0c0a52d997cfae29d665b44a90ed1efcc5611987bd79cc8f63a79e7241566570ad828a1154b7f995a2522df9e65995ddfa78885ea77b66532ada049993c54614b9dd9992c74e1de9e05991c57e130664315f8e6183ccb2a255a0f1884c98e2c781ee884663f22b83e2822a04a940cbca9409115812ccde8125fcb3188fa60dd8d161179f463238c963268c1285a9fca115663b1178fbd98dcc628735fdb20e9fda98966330198d9a2718b9e258a62f94f8e3596ec6423bb62570dd845e908600b30e8fd283f5fd73afa0b2023834d7aecf863fa5e2b263a255784c34e0f451d33ff88aa0f98849461da4e1635143341923248e90b2450a5b943de0d63634c8b2cfa5510b6c0ee14041f7314a035068ca2233983e2341925a32292024459142474922e1079316) (ReplayFast.packedGroup 6 0x8088dca3759109433c6024339d5a8088dca422510b7748fce77251074339d5217e9da1433c62a1809d4142acfca3f49dcd422cfce753503f40f9b9e1779b9540fc60a1799ce9405cece3434f2394f8e39343cc6a0768c41322c7ae8904c6b31a861a1809d3931add521799d71310dba26ee85ea6e743f704e9f010cac1ee0f881aa1b2827643790e24bd8e1e937413341c99ad049c37604ca69a0f583ce2d981260ca83f5303c88e9124bdf3138b46883a1912ced22e44ca0b52cbcc5a3eba1cd2b5cdba258a1c612a4a63298a23125accde0c388924ae443f3eb8c6281e84b23f9442f0db8f9e9a1432f2638b1e2b5419f32aa169032c30e81d4023630819e630896a62698c20cb98b210f8c9633c98aa10ba4d258380ca547830e008a16a898a0be3b698a62d3a23262b8a63490922a85d442f58380ca547832e62c98c210b802110fd8c210f896b62f9072626443f008832e62c98c2032951e5838c5234b842f118989a97896a50cbd8c200880ca547842e33ba0527f18b5a626906241c98c662f8fa610f8cee30f8f72903a6ba6ce419f9b798b5008d3864e3945e0cb8b0a0089fc662d918a2cc8b2e950819e62998aa28a899694d896a310887633da69e2ce8a0a2a98dce3a08dfe4b980ce05e8d8e9169fce3c882e6917402362c842e630960e29880ca5478c26008960e337830e2ea90924c3925244a832e2c2945e31a841240e819a06b8eaa62a8cf27c28aae6298a2a2c798ad2daccde9494a6322e98990cbd89a032951e0cb843f20498210cbd0aa62f945e583832e62a81ae626842e00880ca547843e29898b2309a23e494912a9144a6310b90aa62f8c520cb8cee7f18f725dd935e0ce904510fcc52032951e58383020c398b233b8f725dd432f626832e32298bd0cbcc0e62c842e33c92d630fa2ce62b8b822da945e032951e7c298a603f8a626268d0a00893864e388126088a763dc88c63e88fa63ea8bde0ce832e6318d8e10f821a7cd97de8bf8ee26de4c0f51780ca547842e7c298a603f8c3662680225838cde0c3a526422924e2f692122758e2620a98be3148fee6308fa69344b6b032951e10b8cf26268d2e314882a62f4a6310b802251780ca547960e5a9846a45792f262c49a306b8cee30fa072447910e0e98302735a2966ae48c73dca56510be6e262d41e300e81d1008d60e032951e5178f3600896a60d783e22da81e203f98a623198b63349f2a4a092867de8e1e487a1ca10b98ae079824a7c58362105841e62a98b20c08c422f08952630903629848c751780ca54781e203f98a603d8b6a00896a63cda6ee58383e2032951e06b88c662c830e30992b20d88952445a44286798ad231d60e06b8ce60f880ca547835e9038f4a25483028409f9244c9122231842e48998ae0798a5e2879f11078cb6a58380225a983e2032951e0d78f365178c0e62c81e262a8ce606b89a29038f4a25483028409f9244c920a4429122231842e0e9922662b81e630d8a5e34398a62879f0d268d60e2da80225a983e2032951e44b98b5078d45e00896a62da8c0e62c80ca547835e3cd960e2ed98a630d81e20e983023d290ce62d920e8a041e351780225a98b6a30398b23cd8bb658383e2032951e0d791064439f7a4a2a1ca10b9f2a62b81e607a98b67d48b3e5f78f4a268a0f60784c0f58383e2032951e0d78cde0c38c260e99106442910e7de8e1e38f928a87283627e4a0767ca98ae06698aa25498b628a8cf22cf8aa52dad60e00896a60f880ca547835e3cd945e2da8c0e62c830e30983a6441910a7de8e1e10b82520d84c0f5178f362c2819e7f198b52dad60e0f880ca547835e03f826609698a610b9132387836262c819e2ed98b662a8b4a3d24363337830e10541a7395a6a9008d89a00898b23cd98c23d098be069a6c10d6cfa65e941a7909a4d1008cc0e0798f3658380ca547945e40598b630b8b6a08a819e7ca928a4a5989a483910e43aa4b2008827606b98a9067cb322cba545008cb923cd960e032951e4e2938228f8bb643398a60c080fe09c83a6069819e2f6835a0d8a5ea00889d236691fe2594b6b032951e62d8c2e3cd960e517938a4e098ae9508b6a7ca92824a2929648a920e44390ea459830240f98aa2ed8cf662980fe8c4898e81ba53209c83a62768a262b585563668dea38b81a60d6836287f503f032951e5839f2a4a590ea4a1921e4a0922a06b8a2240fa4ae9068272254898a62980f63108a09459c0ca547960e9509f2a4a2910e4839286487928248a98ae30b8f3643398aa40fa41a25498a63108bc1433cf36032951e2ed8cf695998a662f80fe2765017405972e62650173cda40e3d283022548cee30f8c0e079960e5179016104912223190e662b822a626a4b209d8b0a3495017517960e06a97a1303cf3630390162f798be42ad89a322d0726304bdf5178bde622a40e3d280aa2548cee30f8c8a23198ae8b38d26411dfee2344c8b583a57a3d24bdf3d28302903895258380ca547945e)) (q (ReplayFast.packedGroup 6 0x4259d3d1f5c49e6b982e673a8eaa31a9d3a31086160279d421f5a3d67ec84be7539d461ea89c61569c920f1839e53947d70b99cea3aa8c6a310809e74e86167508c8a7568da61279ae614387d680887aa3728de27539d46271896e50f92ae2a4496f01b89c6258a37e2e48a3e0d3804a16e47d714382e673a8eaa31a8c420279d3a1859d423229d5a369849e6b99c9201987d67519ff29428a962e4896e1cf879274f82de3c7839e0c790f2440a61e3539d123d5856a42247d7019850e0b99cea3aa8c6a310809e74e86167508c8a7568da62e787d647f90c60e790964e29d3e27187927538dca87647d701982e673a8eaa31a8c420279d3a1859d423229d5a369908280989c63ab9d4e37284ce1cf87920e78f5a74f449f0b99cea3aa80928f09d4e365849e31a9d3a31086167508c8a75687d614385667448dee3f38e2e4a89ffe9759c3a279c28286647d70248c8a7568c6a310a3c27539fb212f9d461cf87921ea9d3e7248f1e0208b9e3f390961e2a02626d8a3e75282b2343449f0b99cea8f09d4e36580923aa9bca459857a3778de27569d460eb91066e787921ea92090ebc2ae54742e718385f674e86266e782e66b982ae0229a2e3aa930e17b8a321cf87d6002808601f849e4bd9c921ec879607681ce4e09d3e00e804a3c789e64a58fce37989aa2ed89f238e83424a883920eb81467ff91127f69f961f0a49e7444de700e8756053856e0e49d122ecc7c67f649e716189f61d547d728c873e18385f674e86266e782e66b982ae0229a2e36b8eaa4c387d672481da073a19a28f803a70e8bb275385861d5a2f226a8a0227f89e64429f160eb8e02752943e7ef915648fa61a744a39e140a3f219d9d562b0a5722cd4bb33aa85ee28c85f61f59c921ec93821e59d3e3c786266e782e66b9808a1839d3a0ab81ce1cf8dae1528fce12b91464569ffe444926e7e59d1215b8e3a26a87551f5ca321cf85f60b99ae61899b9e1839d3a36b8eaa17b830237991464569ffe49b918a4a5854a1f589aa2ec8e311f5c2ae022960e1f5814e00e81cd1f5c56e7448dee0ab808a073817e05e9c3a031a0ba13887c21f1862e74f88521f58456245560f0ab808a547c756073518b36b85f61839d3a1899b9e0b99ae61268a321cf8de6455943e0ab808a3aa8586462910a4b88c629a3510b17d82e66b98dae1268eaa26a89f627f910a7528a4a257518b022815a8bc89aa27d81d64428e6728f895d379c2ae02284ae986850e1529d12753a39e035a2060df815228083cd2eccde637b8dea7449d56035856e2ebc6761404a333aa88ea17b42e717d86266e7860e74e8dae3aa849a03d806a0b9910a1518e664629c92026951e75292aa26e943e2ec915607681ce12b804a28c877a0d38aa22eb9d59547c09a0af81da0738a3e2a2804a0d3833e2e48c4a25983d64d7943e0df91568c284ae1d19d3d399c49a1518eaa0b9910a01a80f617d86266e7860e74e8dae17b873e94591464559ffe50f92aa75282be4ac895e259a37e26a8b92753951e724809a1ec8796073a19a74f804a70e834202da152399857274487c67ea84d9399e066399551f1cfa0267568dc21e69d3e0b7a61e744945f15c9b694acca3e0764bb3091828a0af9c3a75280b68c692a90b9ceaa151945e0b9839e4ac42eb0b7a3c90b9ceaa17b860e17d86266e7854651780a201a80f674e8dae5a984ae451915280082e675687b22ec42e74448392547879674f8f1e5838b920d0804a0b582ea0b981ce987a6261c6a65674487c2210866e245560f3c79fdd547c3920d1833e2e482d60bb9d3e3c7a012989545f17d86266e780a201a80f61839d3a36b8eaa5839c9254796a612b9156430945e04256a71cf8bb21de93812ecc0a22ec9a920d383460dc9f2d583c5f61899b9e1839d3a36b960e1cf9189583c0a201a84ae45590c2517810a547c24602881da8668a8670e825a752545f02d9c3a12dc17a12d538b045811a02d82468669c39462c39e1dd830203d83c6544510b4bd9cf905bdff68918dde890a1da143805e02b80924e28c6a462a646158945e7549cae76d910a772a47a74b848205b893e37b80be04590b67ff907e8d682de1f0871e763545f1809c927519d4e74489c6907839e02f938f47f90c6045538b1439b8e3109bba6eb9ab2991856236a9bb66e689c637b80be0e78116431926e38c51074419baa6e785fe6ee538773a9d0617f9cf54e0dd5a17d9dd14c3da2a17d9a354bdddb617d9d454acde0a724529775385f677245ef17b862294645ef75485ee768528b37b9819485cb923d5520b7249d3e2e7807a4259291462db021809ae5459c0926c2515f38da27a04550cf891a0221ea8d9237590cd44be33638d50cf991806202990ce12f850e15891221809dca76d910a74b8dee02f8e364a992ae47b90c225781b204451237549d4e7519d1290789c637ba62d442ddca2719db5433c0a6433910a4418dd6131857e4488fce75685fa76a512375385fa767510b) (ReplayFast.packedGroup 6 0x2789423229d7a3f3a63238d9c964a987aa44040bb2ed8a42143896e36a849e18080ba1588f226e69c3638d809e05e828a4a981d647b8e6502ec2e62ed8a4238a850e36a849e1808e7617a84826e59c32739828a03886728a380ba25780c350fa2b502ecaba6e59c3205e9a1a6888daa24f8a3e29285ba73f8e327228aea4a892a64ab839e742926a35591ee430811a0308ee6258811609d8f962e580ba49590dd2edc50e2de8daa12786020b99f822ed92a64ab91ee430895e28f8f9a38a80b6044824642085620769b95420c1da6e64f9b143849e17a82e673b9d164058566091a3726ba4bb71438bb53c8c5626e68fce0278c8a74d4e2b31a9ae21589add31ac56e15e9ce52decdaa8ce4a431438a4227c849e18085ea0b98942279857a6e59c322b4c08a0aba199279dcee6e89c3e02489e5290c50e36a849e1808e7617a84820b985aa192864e0b8894238c92a647b895e28f8a4a29090166e882b275a4a4315e9b9670c808a0aba129250dade6ba9ab26b0870b02784b50b8cdaa24f80be2ed92a24a992ae7ff8d5641f91ee430a35a2de92aa8df896204581120d9870a3e68a42309830609d90de439922a0b88ad231c89422f84bb736a8e3125bcdaa12785ea17f82e63aa93864419d62027896e143857a15f85626bc9d9e747806e27180be37b89f21929c4205e828a0758a3e8df91ea50f91fe7ff92ae431a35a38d880a04549f337b89c636aa33a11f496f3aa82e64e19106027849e17f85ea75884be8f5a3d2767896e7279daa1cf8fce27c8baf0208daa379878a50f8d4a4ab8e2928cc5325d6496f17f85ea758a3d276a809e1318d5a8f59d9e12f873e1e79d7e25b89f326a89c60eb9af125bcf1e3f385fe17a9d6236a87d66bc896e38e8e2a14c8dea7479da60358bad25bcf1e3f38daa1d9d2a649d87651f5cfce36a806e1578f222578eae3d4a03238e449f1f59d4636a849e26a82e673a8eaa25b8bb67568a3227c84be5c080a60248dca7249ae66fd9d4e1df855e0e794e128cceaa0b99cea12789aa1f59d4636a896e2ed9d5a4419d42027a3d61dc903613184be7538d5a3f38a32724879e74f8f1e3d492da4ba9ffe444943e7e59d1231a895e002806e9899ae61f0a39931aceaa1f59d464419d421859d3a28f8a4a1e19d4928ce3d6753808228c4bb705b8dde27c84c6027910525bc7d6751849e26a82e673a8eaa143896e750861674e857a1589ae6744806e02f8bb605ba2461e8873e4824bb70b99cea25b9d421859d3a15f9d4e1589d1237b87d6751857a6b9849e1439d5a4bf877244290363f3987d25bc50e1f59d4636a849e26a82e673a8eaa27c896e05ba6466f285627569d4e6b99d123f38dee4488e3698c9b9e4a99c92027910125bc2e673a87d67518daa12789aa27c850e3aa8c6a310809e3229d5a8768dca7538fce38e92a647b8de6724896e6b981420518d0e2ed8345379c08242049f327c87aa0209c911f5c49e26a82e673a8de202b9fb2133850e1cf87d66b9a3c245985667539d3a7448d9637b861638c9d424a88c8a1e49ffe4449d5a74f8f1e7e547d70b99cea02b8de2133873e7ec850e12789aa1f59d5a8918c8a1e89c927509d3e019839e18582de74e856274480be46247d70b99cea02b8de27ec850e12789aa3aa87d6744856215a8c6a74e9d4e31086163f39d4238ea0224ab9c9243080660e793891f5cda60b99cea02b8de2133873e7ec850e12789aa02f87d672480660e7811642d90c649b8bb274f8792750861674e857e7538fce4684bb30b7a61d1f5cda60b99cea7ec850e02b8de2133849e26aa0221e79d4274f86161f19d3a15f9d4e3f38dee44ba0b9127c2e673a8eaa1279ae61f5908a143857e1589d4e7448d9637b8de67518de202b89821338b921cf90ce7568fce2eca0221e79d4274f90361f18f5e8d692977ff92d92ecc0ae37884ce4339d5a3f389827fc8cf62ef9c92959839e55689ca7528a86441879274f82de2ec50cf1cf80ae37889822e49a921e89c9274f80660e782de98aa61e43c4de71f582e673a908a15f9d4e1589d1237b849e6b980be365850e3aa806e2718de675090ce1cf910a756a2461e8920b7249d3e0e782de462c11698790b5442c73e2718d963f3903698c8e3672492a61e792768d99d3d433ceaa0b99cea12787d6422850e15f9d4e36585627448dee3799d426b989c605b9d5a1dc8fce234984d379dae6271806e25489f205b9d5a3798fce02990ce38d9b9e4a9910347b896d27cc7aa1eb9c9275689f2420508b1f5849e6b982e673a8eaa7ec9d4636a806e4229d4e372a6468f584c64419b9e02987ae2959c9275689f2809508b1279ae60b99cea7ec9d46271908a029a24612f9d5a1ea9d4240d855e5d4508b1279ae60b99cea7ec9d46271806e36a8eaa7248a324419b9e90789f27fd9d5a379dc926b983c60e7877e54249f31eb9d5a2e789f128cdfb27518daa027a3d212f9d5a1cf8b9e42091f680089f275090363f38f5d27cc792))) (q (q (ReplayFast.packedGroup 6 0x6f282ae77387aa1e49caa13a9d8905bc2e66b782e602e9d0212785ea73b86026e585860ab86fd02ec96e36a895224f849e1808e7617a82e602e89aa27189b605b84821699cee6e59ade73f82e202681da073a19a2a2803a01281621d59c32053850e38a864a03183be37b84e2458824249985c621086721ec88e519cdd0e4d78f1e0d3879673c45a7029a2461ea85a66e89aea75a82b207681ce2a2803a012814e0d383be4d745a71eaa2460299bca6ac9afa0b883af07681ce2a2804a0d3833e075cc4a4d7416f02e89c626a896e127860217a82e605b9c8a6b49b8e725857a0249bca92682ae05681524b8879272ca182035837a3189c9a3f39c8e1f985321f1973105bc0ba26d89c626a896e254893e127860217a82e6020816e73b9b966b782e202281d60eb9cf21e69d0e97286f23f385a605681524b880d63188a3273945a71809b966b7808a17a9cee1438e2a1c28dee36a98550ebc2de6b7808a12081ce86681621d59c321438e2a0318dee426916e7e0427f4449ffe1438e2a37b87c613785a628641d70b9849e180816e6e580ba2719ade02289b617a9cee0b8808226a8e2636a89520758fd209f874a73c8f260eb8f7e0768b926b78a3e8a88966056814e47a850e38a80ce7ff8dee7e09c3109fc6026e589b627185ea73b82e26b789aa3898e7609f8b923df83af02281ce00e814e8609a8909fdb962719ade02289b673b82e226b89be26a827e0eb815a31892e109fc9b62718daa2549862516a15e09f986a439928e30a8cce332a2de47c89650ebdcee6e582e225483ae19ca3f90ebdcee38a8dee1439b960b89ade6869a223898daa526827e43a83ae6a2a0ea38b8a3e4a991ee25943af3e3a1823eb90ee543836660741d773b9b960b88e26743a5ca1f5416f02e89b62718daa254849e18085ea3aa81d605b83ae2e787da6e89aea75aa0060ac8fce14385663439d1628f8dee809943e4ab8e2d1f6c3ae3899bca6ac82e21f5cfce1df86f223498611bccbc619cccf607645ab5459a0254343af75e9bca6c141d702e89c626a896e127860217a87ae0759d7a6c19bbe15e80920eb41d72e7896e1e4873e02080ba26d89c626a8daa127860207585aa6ac9bb26e9857a0b2909605689660e48eae1d645ab3f38b9e02782e213a9aee15e815205692e2035837a46b8c4a28c9d1913acb9e0208daa11fd0964ac89650b8c2ae0af9af9075cb9e02080ba26d89c636a849e18085ea3aa9ba26ba9d6a75782b24258d0e28f896502ec96e127860217a82e602e81d673b9ba2027a006322873e1ea9d7a0b89c95075c0ba25b849e39d848207586ee18b847e027a0068f484c61cf87aa1e48d5a1bc8ad216a850619c8dee03187d676487c614c8b7a13a47d736a893e0b89c9a3c78fce1f545070ab80d68818506054837e7bc47d737b853283846f3075896e02e847e80187921ea873e8f487d61bc9b051f5c1d625b80ba11fa0061ea873e8f486ee18b87d61f686711f5c0ba19b86ed11fc49e25b80ba07586ee18b8daa1808eaa1f5816e12f9bca6ef80a66ac9b8e37991ea7ff847e19b9b991f6c53627c47d71cf87aa1eb9b8e0b89bbd1bccfce2eb9ad27268f1e1f5467372382e274d45ab7139c2e0b8cfce2eb41d702e8e26254849e18082e66e581d673982e219b86ea0ab82be6b79cfe283855e5d242e30b981d6739866e28f849e0b980ba1809b960759ce60b89c3216a82460ab9ade01b80b68df91fe431855e04445ab02e86f10b8c28a19c86f1075c49e1808e7617a84820b98dee07587da6b785362de89f27e085aa19382e11f6c2e612786026e582ae1809b960228dee14c8b7a7e0870b8669c31075cdee0b9849e1809b9625b8daa017806e0209ade72282ae07681ce8668a3e0129c3214c87d902ec96e36a849e18082e614380ba017806e02081d638a8dee1c29b966b79c8a0ab81da073a19a28f804a70c87db7e0916245c91ee49b895a38d8b923f3834e1ec9d0d1c2c1d638a8dee1438daa18085ea15e8c8a2509b067e08fce44b41d71438daa18085ea73b9aea32285662799d7a7458fce37b912e7e040bb25b849e18085ea0b980ba3528dee0759cee6e89d1602785663229aea75e87d61cf877e1d3a1da7259d5e35882ee7bb87da0d3833e31283d5075c0ba37b8d4a25b849e18082e631a8e2a07585626e6809e3229d361f5873e1df874e8769c8e7468d620bb9eee0d3833e312a195075c2e612785ea39d860225b80ba0758dee38a80b605d8d4a1438daa1209b961c2895e4aa878728f878673f470b24f91ea47f907e43182d604583920e79c8a026833e1cf87b21f59d0d075cdea37b850e36a81d638a870a6e59c327399d0a0a280e219ca28e2ae8aea73f8a4a4aa943e7ef92c24ab923e3ac8e3a41b8b351c2cdee1589b9a1c29c35075cdee3529cee6e89c3e2799d16122809e05e80e22508c8a75e87d61cf877e1d3a1da7259d5e35982ee01640bb143896e36a849e18085ea0b98bb602e9cee6e889e6) (ReplayFast.packedGroup 6 0x3328d1d127c0b6271811289e8e39120c74e98943af216885e2a742eb3a085b10b9d7e6600816f41d980d002ceaa0b9816e4e1800a23a40bb2a19fed002c2e6127860205b9b9602e9cfa02885ea73b8eaa4e181d673f82ea09182ae0a29ade70c84ea00242d73f48e39043cdc684c400b05d80b639d810e74384e21419d0a00282d60eb90b67fa85c618b864a1209ce50b5c52e0b5867673943af002810a044839e0eb9c8a73987961c49cf1002c73e002806672287968f29cf1141c1761948ac243685c5120c2d60eb84820449d024318fce49b8e39138c17639d91b6236926e46085c618b864a73982d60eb84822a49d01120c5721bb43af26a89ca7408dc651742d714386ed043c17602d873e120879a1ec9cf272282de0e780660eb917e171862e194864a7429ce60b591b2430909e042810e0c7855e26a8b9272d9d010b5c0b61c3871a1f08d528e582d614390b604243af46a908e35487190bac2e6127860205b9b9602e9cfa0288eaa4e19a2668781da0738a9616942e337b8532615427f19da35d05bc0ba127860217a82e209f9d666eb809e3229dba9009db23f3816e76b82be0ba9ca20eb879276082de3c7877e36984e21e08715138c7c674883bf19b85621ba43af0278c8a76e82be0ba9ca21dfa40276c8fce6f29af60f1839e23495150bac09e32287aa0eb416f17a9d661809bae9009db20278c8a76e8da60ba87aa12da0066f29c461589af674889ca05b42eb17a9d661809bae9009db20278c8a76e8fce3699ca21df83be80184c61e48d5a7608f1e0b782ea6bd85067488dee14c85a90bac55e0ba43bf1809bae0278c8a76e9ca21df8b0a17a9d669009db2143857a1589af60f18a0e74889ca0e7950a1e483bd09fc2e2127860217a82e637880ae7eca0221338c8a143873e1e4827e6e89d7a7259d5e3698f1e0b784e275a85ae75b858215a9aea745839e0198bb202f90b643c81160c789aa2e4a50916bc2de3c78da61438fce0ba9aea1599d1637b85ab1f18e2e1c597064a942eb3f389ca38e92a244482ea13ac84223844e302b8de2133873e7ec850e2a19fee7fca15a8c7901675b89aa2e49aea0918fce3d5839e04690c24ba427f02b8de213387927ec850e322a022180916615f856209f84ea0759ab26ed9bbe6e39ba61389b9913addbe7619dc66c59ca674984e31f18fce0e782de7f6427f7ec856215f8de245980ae13387921cf850e322a02239d827e72a9dce7629afe74a839e01982de3698bb202f87c64ad90b643c810a7f681160c78b2a3d08eb109fdfb21588de245980ae13387921cf850e322a0221808d9609f8e2a3c89d3674689ca38e8f1e1d9427f365850e37b83be6b49b066bb8fce09f97950efcdee27280be97c92a24ab9ffe43084e61f1824272642e302e849e17a85fe3aa91067659d623789fb2459a1da143857e1589af27679d1e37b80be0759d9a272a5f24a892ae7ff90c213987c675f879e72782430e7806604541d70af8a86076416f37b853638ca3367e040bb05b80f602e896e127860217a82e60759cee6e59d020909c8a0f1839e0b89ce615c9fae70c83be73f82be1bf43bf02d806e36a89ba4aa825a99d42e30b89c8a0e786026e585ea73b806e36a895224f80be14b83be73f89ba4e392a90efdc8a0e782be0ef9cf21389d0e97286f21df950d138cdc20768f262a28f790efc52e0b7874a13842e372286026e585ea73b806e36a893e1cf82e21e68dc273c82de0ef91ea4aa9cfe0af81da28f895e26a945e739852e138c48202f87c61bd862e13691625c1908616b870d0efc2d670c9fae739852e98742e31809b9617a9cee254a5ca0b889529729d0e1cf9c8a0e786026e585ea73b806e47d91fe43e90c60c7801613883be1bc44e340a9571090c2e6075849e05b896e23a87961ec9d0e1cf85ea73b86026e5809a12d9c3202d82426899a1e73c8f1e13881da073818613a8a8a169def621788e113ac0b601b8daa2548eaa73f8aa226e825a4aa8cf647f8342431839204344e3026806e36a82460af9cfe26e92aa47d91fe80090c604381120e4882e48583410efc2460af810e26e9cfd0b8c06e36a92aa1e189650b5c48205d80b641f424301b8daa24f848201282d6073828a0af9c3273f817602da21a4aa41d705b806e02e896e36a849e18085ea0909d6e6ed809e3229dce0b8a0221ea8d62801850e1589d2a0ef9d8a1d387c60758346681833e2e48a3e0b5896698191e9075dd2a76287c6773874e03d89526fda41260589ba76f82be07681ce2a2804a075834d0efc85213f42e30278c8a773806e03d895272a83c60e7877e2e782e2762879242a85a90b8cb9e36a82e1090c16e01b896e36a849e18085ea3aa8dca80883be3109b8e991839e1cf87ae1e49bbe6e98b9e1d682de09043bf372a02201b8daa027a3d68768c8a15f873e1e49c9675e9d5e0e78b9e0b8c2de3d682433aba54d05bc0ba25b849e18085ea05b82426ba9ab29009afd090e3c20249d6e6ed8c8a)) (q (ReplayFast.packedGroup 6 0x4b0db2a10c4193064a4b54acccf64b552a782184312b2ccfe2b244bb0cd84b94a3cbfe90a5283335a0d124ac92a14280ea80652773ea8e0a6a247673568d723ea8e461d98f85422ccd242252570f8a2a948fc8b6933521b022a199485dc6e141520b02281820ac81cd47fc39e04544ab36e953612a427f035827d47dc6a251051f336b9ee905dc63605da08147ac7ee008497333d897146dcb669028b6d46cd1b2145852214c9dfd46cd1b214e854a78f51b3775855677851ab1f18021468cdae8ca46971a5a341436c022135976110cc43243693b5462cf92442c36e42c913660950872c7a12d420cf920d992552eed35e1ed8bb9249dc6e5c3440b85d922e4878ce62888cfe2558a62273840a29744334ed84322499399360cc26337913238f8f5a9494927420892623d940135dc3e210d492710c939a24988fe421432b22d8329249d18a24593f24628d8235d910a249518b4ed84324e690822409401460c13e7cc512f0c09f8d448c1fa10d510b4048f0e85a51032c2909f288909d43cccd27f450ef11683767bf50db41c93f910cc43299f93b5083c20e9a250cf2e1894a312a3f12b3cb0e288898e85d8ace19586461949e31431e15e891a40d10cc4324ed42371a8823542ac506901a2c91dce5e61dca649422e17286f501f04e813e3984f9b0e393a110cd3fa10c932e2c48d0a8fd80222c4908a4d193d642a8896210805601384060db8ffe34283ea21089462538b863e693364f2a1ca33a8cf244c901e38790fe88ba4260668f368308ab142acffe0fa8cfe28890aa27391327be50ab3388bce22593de251a15e33b830294a8e1a4c7509f3388b762558c1e859921a4908a5a40a8ba1422c4324cb8722421d402420d0624fe4f9b4c99ada4f243f711683f51c8c376905443310c87222c4d3ea41d93f91c8cc521c884e31fe802110cd34610c90764fa83920e393de25a933510cc3924d284320e3933e25a93e110cc15e7de92820d793d64fb8c2e13893ce4cf889225a8cd210c93e285083022319379138cb121384f974778f5b3cda4250e3c94600d8056857838e9034ad33dc8ad13c8ccee6cf4ad33128ad13b9c58297f45ef17b93851c8cfae34583861c84e770c08ebd399cc1e3d392c9327ccaa3278c1138ace7236b8eb67e9a329369cf4225b4d6352a96f607b99c1354c8a29334d2b3349f21347e2b21324d0f0ae81d9333d9ee332d07267c4c6b02987aa12f4c43377a58d2f1c26a1b8424f0939ab12f0c17a8a7a28d2edd5c657289565744baf0cd9f85149db121499dd92e5c58a889859d0fdc3760fd4b7b48da1752cdcae23c44ad30cd8bc12a8c3362314a9f0519f011c2d21a29945071c2850641697d11c2c70a5f3442f07b842d2a5e2a642c8c7a872470b1c297ae41897d12a4cc366cc45071c285065eb4a432028021283cb4e3ef49f3970802a98349e733981ae0f8a22a7be478324c85a91c2d5be5f5870a1e08c525ed8cf27c2a2ce7d58d262c28b5a5f48fa61e0a4265eb88ba5ec97be511898e2798f6627c88e240488fe240977a5a481f20f8a1ad27cc78251197be9098c523e98fee37097ae24e8a0e1bd89f1283d3664d8890a3bf802285a87f64039a4e5c349f35de81f271a844e08e49e71e097ae9098c523e98fee3708d0a23a979296f893a20487ea53e97a27f2837e2429e7208e8a325de86f619c470b5f597ae1e08c529098fa63fb8dc227997d24d8936627c8b462f79f1a3909fc682f8d263bca1c2351844e32691fa3c9870a23a9f4127cd7ae1e089e65f488ba4d993629098c523e98fee3708a3e5ec89f223a9792283a16a8708f623c9a1a25f089560c59eaa73687468919e15283c7824d993623148fa63fb900e4029a4e203970d27cd7b21e089e64d993625eb97d222e8a3e3b3a4263148fa63fb8dc23cd8ce63428a9a3d9a1a25f0a1c2307895685aa5b62e88c9632a8cb26af97aa23892427d58e020f99ec27de844a9158d29279ca3e27989f22834a33806a5c5283c78290997d25f092f27f18f722d99792119846253e85b25a449f31e0a4263148fa63fb97ae395970e5f08f722039791279d7be1e0a4263148fa63fb8dc23898f3633997ae2e4811e5ec8e56390970e5f493624d99abe85a8eda2798f663bf977a1bb86c627c88f61fd802127cd7ae5f488ba1e097aa23883e647794fa758a06a1199445279cf8635f8f0e23f89121c2411f30789562c3898e04749bf06ba6e925bc3e2477495b00c805283144330f889922ad8431250dd2a1529ce5239c7ae7fd48db4bb83a5217c08e84347831e097d11f6ccd20f8a1727be47d701ba37d1e1c13a11c47835f290765eb438f3dc833d011c046015838e1c847673118fed1d6cfa6316a5a23fb47573078ba91c6e64e6c8470b5e495be5ea969298f97c11bcce1e81c467378e9c6a1929e65067cd128e5819e13e45c702a897916cccea22fa14116bccd683c45ab337a5b1141c5065f445a7339a1a9141d0725f344eb2c780fe80244e3) (ReplayFast.packedGroup 6 0x69a8a12058c9c65d340970e49a0a0179a521238cae3298b862e08b8e035816206e9a6a025805a0658292844949a27b826a69b41bb3689a0a01d808614e860a128915650f8b822b5896626d9a6e0b1949a06b95b9058c3b668583960e883923688076021853a18284a2456926e45590d2451911223a88860179a5267d8b720c3830620d9a0e0a481620259a6a2e79a7e1e69a6206e9a7a37aa24e38b89ae255880a3f181c21c3871642b816a40191ce21341bb1a8844e911416301d808614e860a12891564348836683805e69480d61238b862e3805a844816226a81ba070a24e09a9a7a69b89ee8749a6a2959a75170da72137cfd224e883d136e62237a915a49b88d512ada722fe8be669f8fea3f39725120c66e14043db2e080a272d80ba26a81c769b826e04640871cf87761de87466859a7e698808669c854a0c89a0a2e383da1209a6a07199f90c8c09a97e41c74e69a760219a72271862612a4087370a5bd017c4d2017873e1da8746538928e6998852698405f1458b820179156430808636e8dae36d8da269a9a7669f9a7280aa30268299fa01d80be1ca811204289aa0e79a92685408702181c6088d36668a41c714581c668283221f19a6212580865168b8a1f08b8e1ce885269984d21269a5e16286065c340870719a0a13680860aa9a29021c5160179a0e0c887c66988b8a1f08b8e1ce8852699914a4668086697892e181863e1b54087145805e0889a6a0219a0e1d79a7a19f86f5136c516017822269a808668380c60719a0a45590c24519ffe67e84da137825668a9a5e52586f5137c51651091aa04244db1458b822e38246510810a685839293d43230719a0a017822269a808645590c245191127ff8516134849a0c886a613799fa02fa35a1368df269e86ea683863e69786f609182be17046eb67e9a6a1c486ea1bd9a5d1bac6ae162897a1ba9f3925ed9fa69a8bf62f99a6e28289ba09b94351c4c2460a385c304489ba69b44df1a985c2697871213784da352801603187166839a6212594591c4c63e68392d61bac44e68a46a718b84de1368df20319a7a1a99a0d170c2ae16186ea18b867e1378df269e43231348bfa2ff9a7237ba0ba8d684de03199fa18b9a0e516828290b934e1bd858d071c51601791467ff9112455822269a8086071847a45490fa0c8861e24c97ad120cb822e3808e1e9834d0c9c08e97e43236999a2a03d893e50f99f62e28b722e383b668585c221484821ce9a7e1f0a0262e783ee06b8a4e0c983220e583a200584e682e8dfa37d8be248489d637945c31348bfa2ff87e669887c69a882de286909a1c588420318d4a68384de1138c7d120cb8a2e388521e687350fbcb828098b9e293949a0b19a6d0edcb822e3808e0ed41c7017822269a808645590c2434915280091464449ffe14584d267d8b722e099fa02f872a510810a0449a160e48c360e689b268a81c622183461ec879669f9a621f184823c7871213983ee37d90ae473884e3ffa00d071d9fa26e9a6e1ca80861268b82699861e8f382ce4d9949a6838956976417369b8b8206e81c60598172295928268382a2526422345590c23649a0a25e915a49b85162e0822238c99fa8c089ee69ca17e37b85c269f4e3301d85162e08b8e02f872a510810a68583920d0472b092872925ec51602580aa67e9a1602f839e51092fe1cac2626839a2a4d99a5d088cd9268280761459a6e088809602a99fa68580be0999441088da6e682915a49b91564308ca62e08c8e1ca9a7237b8e3226a822225e472b2e0a30272d99fa26a80be1ca4d93456926e45590c21458b820288d9269ca30272d99fa26a806a02f811647f91ab0e494466854d932e080a237b8e3238b89aa3f3a17e69f405f01785161348b822fe8bfe3648dba36b8db669a9a7669fa02a682a3321879a6696f879a1f991aa698405f986805e01a807e67e9a165149a29538c73e1d1a58269854974d9867e683a34e69e545b0228b862e3817a93a54532e08b8e0edc3b60d054472e08b8e93d5443146806a1dd839e8efa6193bbcdf28d3a5063bb53f32ec90b54fbc5e270845fb17e93ee6fa85fe6ff53ef18a860279945fb7019e6a17e9e994f8d3e2182861a1799df54f8d3e26f685de6fe53e317a860e6f053df7fca48a4d753d715887e54f3cc1e2e8539b373a5bd3c2cd5a3578f094e3cc1e6dd538b67b938741899e9446cc5e0519119414c7ea0084c0730190522bd53830f8a4a94ded07259e53670a7867a1bd536361c983e41c987521fc91690f892112aca5612a487b21f88791cac266044427f15b827d1a6c7d21a687294d2d49e1b0980140fd03e99a531f51481ea5254aeb25da1a29ae423705e828e2ba80e208d478f020878d4c3c06e98044ab02184a94bfc0628db411f335811d421cc364214ad70218ad5032cc2603252f730f9cd54bbcfba79c52ab36a92a94a3cb8e4a3417717a81754bace825dc52e30a3a2bd4b5c2829254b6b3098b69379cdb237941570248155))))) (q (q (ReplayFast.packedGroup 6 0x1d08b8a2e387366988172682819667e801268e809e0449a5e15481c21328165070da66065801268ea23669d81be15a9a521f1903260a41bf67e8112697801268ea23669d861669c80765e281bb2e08bf62f98a122858a8692441970449a5e699801268ea23669d8616027848a3b9945a69c9a0e1d0892e15581961599a5237b863e1f190c9065c1126979a72155801268ea46612a41732e28b8e1cd9a62699801268e817267e809212f856669487c61d09a660c99a1610395e105ccb8a2e387366989a661d0816b03d9a660049a3a2ff8be605a9a160f4840e0e794b905acb822e3a511059da7203d801268e8bf62f99ffa69a8a12271971d045c9aa476411304499fa0049a3a32b8caa2ff8be6045a2466858166239a3d27fd9a6668287a210388820f4839e52d94c222394c5059c11267e801268e81168919a16019850e158857e6949a7202f8dee0599a6a27191fe42d9ffe13987c21f1871e698416702f801268ea24668580662e091da7e289aa1cf87a247f93f26984117044801268e8b822fd8bfa2f99a7e0598162143856215f9a5269c8fea3668fce045a4924768de2285a0222a08a866999a76682862a141411769c8dee67e80be0049a3a2fd8be669a8a1201b89c638d92a24ab9ffe43084e604587ee1f1984e1e79a61058c01268e80a669f99fa2fd8bfa2f99fb21319a6a3729a723fa8a123f3855e058416704499fa68580660049a3a2e08bfe2f9839e0f48166143856215f9a5269c80be37b8d9a3f3a63269a91da26a915d059c11267e839e0049a3a2e09fb269a8b9e55a41130049a3a15e8cae32a8bfa2f981129229a7e4599bca8f08c6a375879e69c8fea6999a762208fce40d9916141888e65c4113685801268e857a2e08bfa2f991668f09fb23568dde69c9a6a69f8fea2e78fce5d68532694866e8e1409737ba5d5021c6428d8405f37f805d01dcb82044405f2e28b8636fa1d5005c92e5eb40130059a5e0049a661818505006c39213740170049a6624c805e694801669e827e67e8e161238b8a2e18bf62fe8be60068e823638dbe3738dd269c9a7e3fa9a6a2848fce2719929006c01269d9f9a699401700680763b680160179a5232a8bfa2f99056021a3863829a723fb854a3f4976d021ceda32a8bfa41599fa151976501dc0860179a52143856e15c99fa69c806a36884d9006c0160049a660179a5224c801a01d8e0a15ca38667e85465c58ee25cf40772fe8be669c8fee3f4a3e65fa401b3b68ca62fd82222c14017017866e694401368a80120179a5219b801200582b61bd40170048086682807600599fa151801a69ca62245590c20259a160e792fe059409769c99fa02581670889a0d025cb822e3a5f64bf89c60e49a6a02a8341006c01667e8546682807600488ea021805e6948b8238285727eb9a0e02d816600692fe0e4839e685a2ea120401b11e90b642e914a12b83fe3509a7e41f879a1ec9a620b79a15005c0120179a5268a82c215b86fd004da2a697853a021805e6948b82004801603583b602282aa685807e006860e0769a7628f8a8e80a9a6e69a8dba12b915650f895e26a89b6054857669c401b0ed9a1601f805e694853a02184a2456926e00680960659a71025c53a0b5401b0ed9a1601f808614e84a245491be0179a52035808a0aa89aa054814e15d839217040170049a5e14e80861268b8267e801a0059a721678096044c9aa27189ca69aa18669b409701a808614e84a245590c20179a52893809669e91f6683401b01a8b821839a7680a801a69a9a6e36e89ba12b915650f90c2257809628f9a0e0a181d9005d9fa01a853a021805e694848e2e18b8e128915650f90c2005809668380e205e805a0269a16044839e07141132e18b8e12380e205e805a0269a16382801a69d8dae4b8823669a91e62588dc22e79a7d025c0b60958111005d9fa01a808614e84a245590c223a805e6948b8226a801668587b2511809a69f839272d9a6a26e9a6e0069a760259a7a08d9a46683409740a8e29005d9fa01a808614e84a245590c20179a52382848e2ff8be60c0839e0f483da69a89ba69b80160959a0e08d9a7a0069a764798dc238a902a69f401b2a38d0d005c9ba69b82ba5024013697853a23a80860179a522e09a0a01d860a1289146455914a44490d2430919a02581ba67e826207089aa0059a6a3719cb625d80aa28f9a1606f839e0048109005c05e6948e0a01d80861289156430943e434915280090fa451911223a8dba006839e042801200581be255831d006c9ba26a888667d8b7268581721ec879669f9a623c7801a3d592923f08e5a69d401b26c89c22e6895606f8012006816a042a626106839a1f2a659070c26297d811a0449a0e0e7801668587b21e59a7e698a6261f087fa232862e1b441bb6979a0a182819715d970d025da0a01d8086697853a18284a245491be69c84de69c9a5e14e88ea1268b822e38bf62fe8be60e4809667e859e0e79a161ec834269f8fea02a8fce) (ReplayFast.packedGroup 5 0x5a1401769981620258506229801268e816600687b669f80162e0816a80a9a6a36c893e1e79a623c784861cf848a2e28b862fe8be63f08fea6938f5215a805e39b92da6949a7a37c8d5505ada6604481c669741630049a3a059801a1ed80166998112697a2e20589a761858169025c0960049a3a059801a1e79a6232a8cae2208bfa2ff817215a9f6a69487c662441731439a660449a5e0049a3a059801a24b87b669f879e6988f1e005809e1cf8b822e39a723668fce3d48d4e470a059025c01268e816600687b606f401b6998112697892e69981c20049a3a05997ae2299a1632b8caa2ff8be60069a728f099fa0f4839e065823654a401b0058b820449a5e69997ae1859a7680a8bf62f98e26088801a2818a8e3b3401b05c850e0449a5e0049a3a12280165169a0e1599a52025916a46f916247b8b8269981665eb861669da02a69a873e09f89b669b82b22a3801a83a427f0058b820449a5e699801268e81665eb861669da02a69a81c22299a1632b8caa6348de608dc8821e89a7d088ce26685801268e8bfe2f999fa0f481ba0e7807654e417305c81c3699811269781c6005801268ea2e20599a660449a5e2fe8bfe24b81c21e89a62088856669487e61f198a1088da166998112697892e2ff8be667e83d20e7954d070da660449a5e24b80162e0a02a69a801268ea2e26858bfe2f99a7e0708b9e36c953e0f4850e00581661cf8112697801268e848a516a3c21599a0e69c9a523f380964a58f5d070da7e0058112697801268e848a2e08bfa2f9839e67e9a2a51682aa68381c269a91da8c089ee69c8fea69b8fce09794ad070da7e699811269781c2071da761858505070c112697801268e848a005839e67e945a6839a2a0aa8b822e7949a0979a6e0e481661cf8a8e8f0a0ea69c89aa3f3878d06fda7e065d02e6994173699801268e80168b8903269d416b0449a5e0049a3a8f0970e1559a71005da0a0449a5e699861200541670049a3a2e08b8e9449a662e38b8a32a8cae05988821cc87c21f49a5205a9a0a0449a5e24b9a161db840e57a416b0449a5e24b85220049a3a122a23669d861605a8ee65169a726838dee18f90c905ac01268e809e0449a5e24b8b822e399fa05a834a685839e1db950505acb822e38bfe2f99e11059cb8a2e3873605981726829a62699801268e8bfa2ff87421f9816a67e809215984bd05cda62699801268e8bfa2ff809e06587e61d081be15a84c9059cb8a2e387366989a66)) (ReplayFast.packedGroup 0 0x170049a3a059801a1ed9a7e3f280160588096699850622888a6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,22859012653),(4,28364526629),(5,28369310762),(7,14315832778760),(8,93238),(17,4439367833563511960),(20,24201998485),(29,3807029132314039305),(33,20218437193225),(44,32936921749),(46,16039741299332),(48,11442150190387240),(50,11969020128410137),(60,479652297668448248736059524),(67,16039071025805),(68,28366427178),(69,28505885257),(70,9293627408785417),(71,4088545417140809),(73,267901344633604298373859193488),(74,13833189533831),(75,3500503712831706249),(76,8950866227009601),(85,13766353039497),(86,13766483845257),(87,38401752601),(91,23379345966),(93,20493046666767),(100,27702433451),(103,4602447396448325799),(104,17131724417033),(105,8775229331034760),(110,8177301155289736),(117,28103238285),(118,53551245),(120,14038137638532),(125,34290913505),(128,3897948306243662481),(129,27835835019),(131,6168281612890769),(133,16383072362129),(134,3500961729889246852),(135,14246448278667),(139,6133578140294794),(142,14179607584911),(143,17073763356869),(144,9293627407995398),(147,2887238926039522824),(182,15832234676391),(184,4229353628782095),(185,58809390),(186,64347885),(190,16174088808091),(191,25146241683),(198,2273154701721228365991),(200,28367202957),(202,1443935918967503377),(203,11759150042456590),(209,28501422229),(212,3418735993697302),(214,17556950848169),(216,9998206727893516),(227,17141404632728),(235,4277237836005340813),(237,28362222217),(239,23800400528),(241,21515020424),(251,401603543714077662266967465997),(252,4087445900257821),(253,17133874262673),(256,605513308098504043514104964),(258,1127235968512134779421),(260,19524392069132),(265,14592727389828),(267,1172956300338697876497),(268,105667),(269,38394409998),(270,38400704014),(271,8776741021372569),(276,6132476749354118),(277,11016497343630),(287,681323380199269962885636),(288,15829280312966),(295,1108698586738673324548),(297,10280715588489253),(299,10280715587439108),(300,16867604926632),(301,23794096772),(302,4601179730276608665),(304,31320002725),(305,30645766788),(307,30648912516),(312,47743513),(314,1118156606040701152273),(318,4006810749039628455),(319,16655125145237),(320,15828877659782),(321,44),(322,15829952974470),(329,1736990112672209195556),(361,2784864855931409),(362,5849216727577),(363,2093335253306581512),(364,8597056272921),(365,17074301029544),(366,27419548298),(367,10492233332577802),(369,14595962014357),(370,25010198159),(371,31455796395),(372,31452649098),(373,17486885510315),(374,16105367754378),(379,8316453934678061),(382,4258024827672092717),(412,1737170469836129591343),(421,32126883471),(422,12806028873359),(429,15416541872689),(433,23370949161),(435,11976529173545),(444,14677182621430801),(450,7425738431041672204),(454,3392558813812904486),(456,17556937981593),(459,16655125670067),(461,16655125145234),(462,16655125669522),(468,8597929985124405),(469,11970670339854868),(470,8989296944317602),(471,1025597568283200200196),(472,8142873914863257),(473,17144093698217),(476,16792832002101),(480,5849887816217),(481,7892934590018185),(482,567765169637493801232900),(494,3393263744272378002),(495,15486488490641),(501,22279223282185),(502,3418942158421533),(521,12392086958657),(529,3392981855501317680),(535,7049264363806857),(536,8142874722520726),(537,32122949261),(538,11056284545346077),(541,28642218644),(542,7826077127374507),(543,17211861851294),(561,17139791915668),(563,923491852253352173572),(564,65399016),(566,10033596720490504),(585,4258024827409995816),(586,2273100447003929304231),(592,8174203811418662),(598,4060747981552436888),(601,11406619798702596),(602,2995146320525849),(603,4087236379032089),(604,14872049166469),(607,2106899606564699736713),(608,15696547383940),(609,33484826837),(612,9999035523676692),(614,4439684908055106198),(616,37453789381784207342406519430032400904),(617,15833181032070),(623,2254513071101590033),(627,7516303142908367898),(630,406722372231977262526014697992),(631,7892857121956369),(633,2713327209560593),(636,6556683961446549),(638,4439755275993715350),(643,30253331089),(652,2272956331818542517910),(653,8386823752571957),(654,16451657373322),(656,47772185),(657,3848347209169083053069),(664,3876132708717076),(666,27295046827),(669,33484810933),(670,4241209726855632538),(671,8390194910039181),(676,9856644067895313),(677,1018473647945519507741355025),(678,34290903733),(679,8774743989760662),(680,17139791915673),(682,16245767637132),(685,147229),(690,3811454284453059009050),(691,3083782787208475611695),(692,17139789556377),(694,11759150042745870),(698,4494255456309579973),(699,2273263210943633775766),(701,16383207118022),(702,14321487285390),(703,2263931329684378308758),(704,16383071298190),(705,16383071587470),(708,58820161),(712,6677218475537),(715,33472999081),(717,17486880018094),(718,28598060465678),(722,10002611217642513),(730,23380213643801),(734,29220562311753),(735,4258024827678390317),(741,3284824958128164998),(744,11970670340647492),(745,850138489812765391385),(746,11970670340647444),(747,14661583975062),(748,7009434117609368073),(749,3826243863183645724),(750,7755433906367141),(751,16797136153241),(752,7262022815260301),(753,5479231485656453133),(755,4403485700013585),(759,32002907849),(769,17556672978634),(771,5660818100069358106),(778,24202299085329),(784,32939009701),(795,4257672570829038637),(797,1356409523169436475604502),(801,30256742041),(802,32932973188),(807,17281662946454),(813,30253334161),(818,34124395073),(819,34156379201),(835,28105065101),(839,4205110286611468453),(841,30256771280),(842,3418389583510041),(843,30256771232),(844,30256767136),(845,30255718560),(846,25028546304044),(847,10104245042033684),(849,62740111),(852,5119330199421596689),(856,8951007966985231),(861,38394411534),(864,5179121528474974745),(873,2256062971924724249),(886,4494255456308529801),(896,8213862748890262),(902,3241092790893076),(903,213789),(910,24755145314344),(911,213845),(921,2254795509901572634),(922,15491462938257),(925,17135753572885),(927,603204246493442935081223322),(930,8354875116201114),(935,33737497771),(936,7472923698868871),(937,8812479994763946),(942,12814753958238252),(943,17135753573012),(946,8354738478354600),(947,121548),(948,34291176167),(949,62215845),(953,31320001161),(955,2003333144297623055),(959,4602202692570930850),(962,34154072750),(964,34154060974),(965,16448965138058),(968,17072685155993),(970,12004201134830612),(972,34289608370),(977,33341663349),(978,32808217236),(982,34290909813),(990,4422057950488651924),(991,33350330548),(994,16383207119558),(997,2356453376959765034009),(998,8776396744730688),(1007,30253593233),(1016,2092772301059929108),(1020,174879),(1029,7189729393057837),(1030,17144227934409),(1031,8213794818171529),(1039,6204153852401709),(1041,8777704307526276),(1044,47743541),(1045,34291182830),(1047,66634304),(1056,3811435706829984263705),(1057,2784586084132881),(1058,3418942152129046),(1059,7154040715702963204),(1060,215893),(1061,5858802970351380996),(1063,1154455548669112645151),(1064,7586527292834713607),(1065,13766481484425),(1066,16243074091148),(1068,7588219999861902358),(1071,203529),(1072,207625),(1073,30254925989),(1075,17552106155673),(1077,199439),(1078,12529525874215),(1081,217873),(1082,221969),(1083,27019522705),(1084,5119507910001701913),(1085,310071218169265385156247110810),(1087,213885),(1088,1929939551627153536543),(1089,8316453933619245),(1090,1090054355677905436189),(1091,215833),(1094,8177095811617433),(1096,19664385883674),(1097,161565),(1098,221981),(1099,14863981619721),(1103,10106306498947613),(1104,6038981313300278286),(1106,201509),(1107,8597867883039),(1117,11016496292491),(1118,5066204208534424598),(1120,13833189533841),(1121,1178105532474597272275106),(1122,1117724471788469763613),(1123,217903),(1124,221999),(1128,10281332988987913),(1129,203625),(1131,17132664728724),(1132,15966584522793),(1133,7614214443188368),(1137,211771),(1138,213819),(1140,21594708403229),(1141,16868813678772),(1142,28506688165),(1143,4087236378506265),(1144,208751),(1146,47737369),(1147,201541),(1148,10281332988987908),(1150,4494221511301360290),(1152,7516303143849202714),(1154,28096404105),(1155,215881),(1156,217929),(1157,16243075664012),(1158,19364911753),(1159,213837),(1161,217933),(1162,211791),(1165,217935),(1167,5119330611738457105),(1169,59091537),(1170,33484812393),(1173,5120493551443786257),(1174,7444245549811274778),(1175,5678834495882040346),(1176,295536007888346133676176406),(1177,7083676930625537058),(1178,199535),(1180,201581),(1181,33480855193),(1182,8174891275718697),(1183,32125834919),(1186,2165429058339360262),(1190,7499696068109),(1191,10000958728975385),(1193,31734471363),(1194,11407237869474308),(1196,33480354509),(1198,3241089569141268),(1200,34150385297),(1201,208749),(1202,2092772301066222106),(1203,7568867561991580686),(1204,1016519721563463126084),(1207,4439367835569164935),(1209,15147331818117),(1210,62773993),(1211,34273582251),(1212,59091616),(1213,7931148401453193),(1214,30255718605),(1217,435270455049298007042056),(1218,14252498297486),(1219,1894190602793263113),(1221,9998692604721684),(1222,15695473642133),(1223,7259957199126031),(1234,7893275889402417),(1239,16797136956100),(1240,65103924),(1241,46482063),(1246,33318797852),(1248,1442842864819379212),(1249,33319350337),(1250,34156376129),(1251,11970670339856969),(1254,32945579700),(1267,11970670339854916),(1269,4437993029292608150),(1271,2033040466503014632085),(1272,8315216172442157),(1275,2180107440857894114828),(1296,1802814586903073286),(1298,3717098077903404559),(1302,14521590422153),(1303,16042292241063),(1352,17066905120888),(1353,3357092140501198360),(1380,12528158519831),(1474,687786376872987134541183514),(1476,4439367835568381575),(1482,4185544470882750492),(1500,62248169),(1501,16797136956052),(1503,65392839),(1504,16796599294612),(1505,2198555448270330287631),(1507,15696548432516),(1510,4277449768890374298),(1511,62773988),(1528,7259944021402127),(1533,4474830784305046031),(1534,9997661808900634),(1545,38400704029),(1552,17075374771400),(1630,14183645126737),(1679,8318861535430701),(1682,15972895377449),(1683,4494115958587740834),(1698,33484820633),(1711,8989294401258658),(1715,8777913827689634),(1718,30252806801),(1731,32124524170),(1735,27425327757),(1737,34291178707),(1742,2254617815286635663541),(1745,33484288183),(1752,1182643179314186465122948),(1755,8989020060222626),(1756,146193),(1759,3176173414194881038),(1762,1921636923615767436297),(1780,3753621256284446765),(1787,10033050050370572),(1796,17140733536921),(1798,1921998830070982023740),(1819,8316454739974189),(1839,33484298981),(1868,4293278463206120998),(1914,31326309001),(1916,32123737741),(1923,2995145789423133),(1930,1016014860523017090070),(1936,2179892186717611120166),(1966,2301059710283233208500),(1981,8811378329066123),(1982,38400704026),(1983,13834129845393),(1984,17132664728712),(1985,17557202495122),(1986,59087561),(1989,27836912270),(1990,30253355662),(1993,174877),(1997,8425243860378778),(1999,8847113526539938),(2000,1088250721305268557792410),(2001,30256742553),(2002,16454879108267),(2003,22989052548),(2004,15489719176334),(2005,33479309472),(2006,16935246204054),(2007,6132545448337944),(2008,2256062971924198425),(2009,16311526184591),(2011,8739901734449167),(2012,66648697),(2013,11971292707437081),(2014,211743),(2015,1155104243006303408652),(2016,10351220562611727),(2018,51734693),(2022,28606525),(2023,8775298040541844),(2024,203557),(2027,31319215759),(2028,51728549),(2029,9998691797842457),(2030,32932193941),(2031,203589),(2032,10524531889821736),(2033,59091664),(2034,8989156283858585),(2037,4493056915609301650),(2040,31869474987),(2041,2180108357854895044646),(2043,16039743163012),(2044,27432946341),(2045,32930615461),(2046,26488164517),(2047,199463),(2053,16455287541928),(2054,4439367835572841607),(2055,65398935),(2056,30651271829),(2057,22280833894933),(2059,4476100595728869524),(2061,34290913496),(2062,4902701257823887886),(2063,739258985998369956360),(2064,1343406554694117875530266),(2065,5640410269157969445),(2066,9998210895723034),(2067,34290919640),(2068,30256763537),(2069,17131724417160),(2071,62246628),(2072,4494256488447059094),(2073,33484826777),(2074,1984368699292531217),(2075,5912387943879447048),(2076,9997661133616145),(2078,33481125529),(2079,9998211568384537),(2082,4404105247472154),(2083,14868009003144),(2084,16042560671909),(2085,19533124090388),(2086,2273154701721233337481),(2087,10106306634208282),(2088,8670227180917398),(2089,5921439235773062),(2090,8318658069502604),(2091,3147298876980914328086),(2092,17135753573000),(2094,10351428197436934),(2095,33479303328),(2097,7931148401453188),(2098,4583586235468821134),(2099,2093475991198667276),(2101,4511883240118262426),(2102,17144229513944),(2103,14595962014345),(2105,11757088458445326),(2107,5911824443227778568),(2110,558107830107083554433032),(2111,558200063828146558086152),(2113,171807),(2114,1206513730503195102030862),(2117,8177644727994889),(2118,8318657665533965),(2119,8847524772546700),(2120,23381421615641),(2121,30256763552),(2125,10104240880494604),(2126,32140282060),(2127,38401764895),(2128,3241092522457625),(2129,7984500744212),(2130,6677218756628),(2131,14864923570824),(2132,33193800328),(2133,13837221048980),(2135,30254925972),(2136,26749511816),(2138,34291184366),(2139,11635106588817),(2141,22967089928777),(2142,19664389029393),(2146,17133872687239),(2147,31327609481),(2150,19364911748),(2151,7442766773364734481),(2153,33350340276),(2155,1206513730503194565161998),(2156,1996074744839839223940),(2158,1163827537165161588665478),(2159,38394411542),(2160,4602202692574348450),(2166,30648912525),(2167,38401752590),(2168,45782679066),(2169,4602343361617167522),(2170,4422058708291650722),(2171,1206523013734447824851618),(2172,38267547167),(2173,47270111824),(2174,4902736169602916878),(2176,4187377981426866377),(2178,1178142606882713872182420),(2180,1984368422127414289),(2181,22183746186),(2183,2290824376312674841),(2184,28672814496276),(2187,19533124090380),(2188,23376050819604),(2190,23380216818196),(2192,32930613892),(2193,64309909),(2194,6626779440683053),(2196,8316453904472613),(2197,15487022740110),(2198,30252810385),(2199,38394411545),(2200,30251761809),(2201,7047339143142025),(2202,4472927112668657685),(2203,11759150178277902),(2204,14038137640073),(2205,14041762306697),(2206,185097),(2207,496791068624948602080260),(2209,34290913433),(2210,23380216818244),(2211,7259957204163206),(2212,4277481785309874312),(2214,2051487103508289498246),(2217,2649236575264828042257),(2218,5120493551443260433),(2219,16454885153966),(2220,15147331832453),(2222,14041762306692),(2224,32126886571),(2225,1750392832666121228),(2227,30255718093),(2228,4902736442195976712),(2229,2273153326914541268105),(2230,16448427479207),(2233,3392910653373043239),(2235,28494080651),(2237,17139786148505),(2238,8777846450663593),(2240,31328406153),(2241,27417975433),(2243,34291142295),(2245,166665),(2248,10316525698324524),(2249,14321487269511),(2251,31451860623),(2255,16866929109171),(2257,10351839440555526),(2258,66699328),(2259,20218434833935),(2260,12674015933009960),(2261,14177430938127),(2266,17556546373836),(2269,5478632319866641933),(2270,16035036089990),(2272,12530342776457),(2273,15828877659785),(2274,7048439326118534),(2275,4023837646518253609),(2276,12530342776463),(2277,16448428265639),(2280,2256062971932064281),(2281,8385998717784711),(2282,16036109831814),(2283,4204719950711295108),(2284,7257891174359055),(2285,34150086721),(2286,2180469704667532916784),(2288,61164169),(2289,46487208),(2293,31316855437),(2294,25010198157),(2295,12805221470373),(2296,5922471102452356),(2298,2347174596287253527702),(2299,17132666303124),(2300,8986886527348377),(2301,17140997254809),(2302,17140733544596),(2303,4087236386372121),(2307,32808217284),(2313,34290919649),(2316,2180108711771348426797),(2317,8143080477519510),(2318,10103422970268686),(2319,34291178679),(2320,15489718126728),(2321,11978433175173),(2323,19660086719505),(2325,5160506106352254490),(2328,8388202044415633),(2329,16860475116164),(2330,1206513730503195504684046),(2331,63822540),(2332,34140125819),(2333,16864779537037),(2334,8314526829172761),(2335,5921439236297348),(2336,4492423457056567953),(2337,4476204769075349640),(2338,32927468181),(2339,151314436038833220786751550486),(2340,28507736741),(2343,2051487103507484191878),(2344,7516303142908893722),(2345,30256766665),(2346,1442842864416726028),(2350,11757019470257695),(2351,11971017158466116),(2352,6552823163810869),(2353,16798347274957),(2354,32124522663),(2357,8318657934729868),(2358,4902735617424890888),(2360,11976548844081),(2361,813190677333598021649),(2363,4277660736072029324),(2364,5913550128744013385),(2366,16317309628629),(2367,55440062998),(2368,38275413535),(2369,188199),(2371,16929596714035),(2375,14169252598336),(2376,8600133716494996),(2378,30256738961),(2379,14868008937993),(2381,31998188233),(2382,19661701529105),(2383,185157),(2386,2301059709937616769698),(2388,16383207119502),(2389,13763248169536),(2390,7612422758410375),(2391,2347174596287253527705),(2392,28391902035473),(2394,24471699481),(2395,14183081222720),(2397,19664385883670),(2399,17551303466641),(2401,16868808157349),(2402,24460159513),(2404,3027142627266276905489),(2405,16035440316048),(2406,34290916539),(2407,14377965365780),(2408,4602520039787431074),(2409,2180920910708392663177),(2410,33468270233),(2411,17133067337782),(2413,34290130107),(2414,6597182617747481127),(2419,15966583996457),(2420,4187445390393037476),(2423,5444222416683541006),(2424,4403896398920217),(2427,3392345773231579661),(2434,16105367754383),(2436,30251761297),(2437,1996002546301737705101),(2445,17144220045977),(2446,30253596313),(2447,2254794960011542045),(2448,8213794830508709),(2451,6626091413295625),(2452,10103764011989530),(2455,33476144821),(2456,25010188951),(2457,16378903742094),(2459,121575),(2460,1626381703966952278029),(2462,3176173276195987983),(2464,8737700825825841),(2468,65061440),(2469,17135485137555),(2473,17486880005263),(2477,1795654386839409893607996),(2479,33484820681),(2485,7611458537466001),(2486,2356454091250584870562),(2490,2253878925622256140)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31788,get4 s31788 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31788 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73884fe0ea87721fa880e24e9ea2103a63e11fc47e121c90e11798b911fd6aa4f5968d103d88e4f597390ffcb920d19ce20c5a2690fbccea402901232583420c0841a82583e2623890e5ac434b8259126474431f41c8045071c046071831e2438c9641d90725489f461fa98b90c7c04641c9012237804607183fe0c788b241d96ea0d294de4bc83460fb431f22c907633a900a3fd8c9641c83e216c904e769840e98f914e11f957a67398ba0d0890a0c0980610691167de91c60c7a1dd11fc34a4bc956d103d012640834a54c43ff071937a01141c7011840e0718c967d583fe41d95a6453960a126881253243ff40483fd071cc967d5804611f901201188de071440f01190763259f56121840e16c914e0089576126cd1296a81bf8fd81bd121d0763259f5640498fd11fc90e40490761fa988506ec1ba794440f0119012237840e071d012402890e1cb88b2071440f0118c967d590765b943ff41d96190fbc30a72743db41d907267743b730fa02d0e8c8b23df8f46738907259e8316674439b38489a50e5cf6a3d24343312a02d08dc05600d89460cfa3f9065e05211a40470e582364048196237900a242804620495261cb9d7d011d01223782d608d83420e5904e2428fa6402900e32e8caa3258d1211b846a0c98c529098d260118dc20b382ba2d682a23e1979a9999a4e34792150e5c3423188fa608d880e24287ea3fb93925cd900a403890a69387ea4e5434f7fe8dde3de434308d82d659f90123fd83420d3991624298ca44f98250d3c23624287f2008434b3259f450d0c8165be4237603904e08d43273fb9a8a314846d0c8da4e6a2423740488de06582d624e8236403832298283424d99da6750864e74785621a683250d0de9e799864e78e869a7a2874e1d287467a89cce8919df90c8d012237900e0c89e9e71a86521739e650c9dcf61d19d7d0c8d01224588de0c99c860c89e860c185621f48a350c9d01224588de40383260d09c5e19385ce718434315887d2715874671d4327404891619486560c89e3615887d277b874679b4323404900e17342371fa880e20482364d693565cd81be53c431f194884d0c1c64a1949e590b5c90e4144293892850509fcdd68a442632df850508dc80e2099769088e4ee3b341c775f870600841c3195864e71da60a79b41bf402900e32a8d120df8c6281e875a6938e0210f41bb1539dd9065c88a930417322e8896579416b3189b45059c46685b41633ff83e6497884d044c44e0a88471029c686172409765b996a4169965020d0664e1407b418968101dcb8a2e1a1e9019c58e46c970d006ccaa6c94017385869e14240130049a3a006a3c20049a3a005801a0259a7e020806669a8076682807a69c8d9e04480a61ea87926859a622e790960fb9a29044c01268e80160259a7e69c8fce0449a5e2f98bfa3fa8076682806669a8ca63238dd669d8ab21868a565ee40a70049a3a006809213340972e28b822fe8be637787ae02940830049a3a2e28b822fe8be6020809669f8dde029cfee3e040970199a6a0069a2a0ed9a162e78f360209a722e08bfa2f98fea0254083006801601d9a0a68a83b6685806669a807a69c8d9e0049a3a2e08bfa2f987ae1e49a7e3fa9a622e78fce425a02606c97c501dda720199a6a367801268e801a02480163229a7e02987aa1e480766859a620918b9e020847d029c01268e801a02480163229a7e0199a6a69c8b822fe8be60c89a163fa8b9e025c77e3f3986101dc01268e801a02480163229a7e69c806669a8d9e2e0873e1ea87926859a623f38b9e0208f1e526878a0ac89b669b406769c801268e801a02480160449a5e1228b822fe8bfe2f991da37889ee69b8076516a1da1318c8a6838792159814269f8fea097806501dcb820049a3a476801a27b9a6e3789a7202480160449a5e2fe8bfe2f99a0a09a9f8a1318c8a1e485660509a7e3fa806769887e66948fce1f19461017ca564c3401b67e80160049a3a2ff8be60199a160f4839e0069a720178096682809e06e8076322950a1df9a7d025c01a67e801268e80160199a160e78be62ff83d20449a5e2e08bf6098809692491da2858b5650340970449a5e67e8262017801a69c801268e80160199a160e78be62ff83d21548bf669a8a124c389c6295950a69d877e4e69a7d017c01a69c99fa0049a3a0058066685839e2f98bfe0f481126978b822fd8bfa1eb9a7e3fa8fce55b8b9e69a94fe92491da06e8a166828a821869a75006d9fa0049a3a0058066685839e2f98bfe0f4811269785522e0801a682805e15a94ea02587ae69f8b9e7ec9a69025c0121309a39019cb822e380a61ea834d017da5202f80620449a5e0988552005839e04290b60178066698874a2ec40672e28b8e2148735017c1126978552005801268e873e1e48bb2698401b0049a3a37299fa0449a5e15480162fe8bfe2f9809e8f584ce808856a1cf879268583d269487e669880660e78bb202f87c642d91ba53d810a1b28831) (ReplayFast.packedGroup 6 0x1cdcb0610c462b675907665446231d18735187c61e1889e1e18a9bd5188c6221899c1d187dc2a78b861e7b647533b389251d3c19221e474b1f787e228c47477fc8bb91cde2b24f7a46694843cb315845e0dd83c91ccc0320108c62316814d05cc73205c95f22249835125d51a22e94b90e0c4960e094c51ccd82e61188aa57a472f6e49cde1809cc51cacc9a220471f02f8dee89f47177a18646718449f01b849d1c4c94a2538af610c470f1418b7e1c38712178861677d471378085fe779470f2dfa252188a431179c5e614147076b38fed1bad5fe57e960204796051b4ccd64e346cb3cd83f1184ccfe92845fb17e876e1d29e8917edcce1d09cc9179c5fa1b2861217993ed184c6ca7a086126fe46cb185861a17a9bf11abc63e78d46a71398505177c00a1a985de75c46a70029d51177c5de74144e74f884e61a9862699c46a76f185f66fa46a33188f366d1404b012802e073442700a84251a6c3ea827a13d182cdde87646072558b2685242f31ab826e0959b8900fc03e0bca1b917ccfa69af45cb25085321459d01170cf123c2a20104ac37a04a456f00d8ed1153ce3e2da44ff3398e19139d3e27809e6a17c9c05137ca321f944db903931a3d244c7117a3ed130df2688c44ab0029bba75485f274144a33118c11120ccf682a4453372a641103cc120fbc0de11443bb372857e39743a33168a090d3c16e5f9434b22aa3a10d0cf765dd42f72d3a46108de19a009a28d070d1162f2a4fd06fc3e634fa539014e22244c40370d0805200d81c296b81be62641c308d84a20d080523188fa640488de0ee82f612088aa402900e32a8d121f087061cb834a0dd904e2449eb60119e4607082e50d2c2f612084a200d914e5b04323922834d08dc4a20d080520bd848200d8c9632193ae5b083a206fcd1206f41bb06e9b21014c4a200d95460d08fa60ee82f612083e600d8c964a780524479092848847e654405300d83ba0bd84aa0d28052625890e16c96bd014c2f60ee84820f9929e4479092848803622a901223784aa0d2830a014900a4038c960d082363638fa632c8d1234a8b0a6548c463fb875a0c88e062bda56d08dd3a608d8c2e82293a1014d37e01483ee727434b0d0901223783ba0bd848222a83e600d900a40384c20c2929e4479092848834a1318f9a9098f861038d8e1228052734874672e440f3259f5635e840e132c5b25b044c70ff83410d2c7020d244c300d954512fca22497886912ac4a200d87ee551440f402900e3258c463e9840e3638caa344844a81844a300d983d125c3160c2953d121c5f25eb434300d83420bd84869a4995d121d06e65643430ee82f6120803632584863158c8694a8d264d884962d48b3e22a83e6402901232a8c9634496c2649914e39980226548fba0df8341125d9325b0947e45381ae008a6ea24297e5121d36200d954620799650d0ca320d084fe1f9448300d9012638447f311840f0c98f6a3f743ef243846d0eec03658e43a345380210e1cf022f743830c496310cfcbf20fba01d0c9cdc6370935d0c8ccba3258c462618fee37f8e7d0c7c3e63398aca4459fb50bdc03665a41c71d69989015ccd230a403700d987600d8c96071805641d8c86619405700d969e404803601581c605c95ee41d8022609913244e90e66198e1e0f8900a4038c96315a52a3498b0a4d894564dc93763e9a072614a2ce7c2985a61281ee87e83225c841c7015803600887fa544405701580364d84057015901200d88de3fd8c96243890a126846a11b8c523498b4e2d682a25f681725a795ee60c95126169852341815e33a83e207e8a2244c9a12480405700d8c967d590766194047218892900dd012071831e0e88fa6402900e32a8d1200d84961cb9f0601582f6243846e0c983ba3148e023634037071831e0e8905200d890e0ee403700d905240488de071831e0e88fa6402900e32a8c9634480460d1805231189863638fee1d98e0292283820e1890a0cf846e11a802a0268d2617682ce0a440473e9900a4038c9601187523e1880e2048c463fb932a402900e69394ed011c48a36380461d9834d011c8d28078e0a1f94037011831e0e8900a3258d660158036251833e3dea42641d93e90ffcfa6314a4260fbcdc23fb43bb3e9846e0c98dc290943a312690510c7c0460c7967a0e890121df874e0d299090e8c04641d831e07188b20e88f7e0ee967a1fa83ee4459f7a12183da11996ee52880220f8843607a890a60243a3011831e0e883bb0ee952224396ed0eed67a16c957d0e8d012237804622c904e7b983fe412831e071900a3258d1259e8cea11f83ba0d083a10eec3e26aa9aa63fd8caa0c084fe0ee83aa386841a1dc8c9e445880e24e9f7a471925a7a8843639e840e2b1884e1948eee79780ee2188562120447f41d900a32584a211f8341128d9ce11796e111fd04a41d88b2402901213f83aa1dc87ea203893a11f9ea10ffd04a01190760c781c622c9012237900a2e48f4e3df83fe59e8316)) (q (ReplayFast.packedGroup 6 0x32690563b4901e398a0b20f183d624c87a61eda30e16286e62459f4a22041c73188fa634483767f2a63a3218c8e30489fa5df416f01182020b581c605b46b750c9e0e515416f1f386b623986f21f6833e0f880221db91167de890a913816d1f3c6b623d80221bcc6f223941c708080460b586b611c8c1a33787ce1f6833e071883e0d3883206f8302209cebe24541c73188fa620f90762428fe64fe93f60088f6e3d9836e3bf908a85a8b3207147e36afa1691f3cc620cf8fa620f907696d8fe62c893fa4fd8f6e3d9a1c266f46b71ad907624387234149875172c7ea17246b71c883763068c623e98b920cf89021f6907620c8fe63fb83e63cd8f6e3d98fe20c0890e0f4802203da3021ad87f65d846b738993f63e9a6363919a4e6629abe2cc85ae415a2c6669a1c23a0819a2db8aa90cfd07652942d70808046527833e61988ae1ad98020b596e61b2c3e2994a44d0b5c33e0b598651adc33e61989125b988fe25e98fd0cfd49e33799e20cf98021ad96e60f8a44e44c8e1e49597c91add34a600949e243802224098fe1ad87f65d746b74f993ea3188fa61ad8fe63fba1ee85a46b767893e64fa8c623e98eda3f9a6363db8f66660a1c225099b50cfd9e222e949e4f993ea3188fa63378b922dd891211c96e634183e223f98fe3ff890a0088e1a609830244c91ae0f18fe63fb8e1e43f92020cfa3023cd8f661f8a072287903a3bf819a6678eaa85a8c962ac465b3bd91fa8194203011865a08086b61f38c1a23986f2008907620c816a1b298751f3c8f6008883e1bcd07678398751adcc620fd8902116891234488de258890e68c84fa747834e41d90d9172c7f65c842030118c623e98d121ad87ce1f6820220f88323f98fee3cd82f60c0a662245a6d646086f210f420331883f61168722080a14e35a8d7a123848a17293511f6c89224b47cf1ad8c623e98cde244883e41d88322428fe60f893fa4fd80223cd8f6e3d998260db8efe44c83524158e1e38f8b0a3258cb21f8a28a0668a4e2548aa666946b73068c623e9890240488f6008883e41da5b63f98fee3b498261f693fa4fd8f363db8f6644c8b0a407a1c238f99be88ea28a2c68302254998a85883a1196c0461ad986619698fe678a63e5b983f6203975d1adc04619698fe22489764f993ea3188fa634482025b98fe63fb8f363db8825196c9025b9865a6199e0e20d465b25d980224096e64f993ea3188fa633788f6678802222e9826386836e44e830246387f65d7a6d61ada5b63f9a6360cf8eda3d999828708c1e66d81fa31d87ce196497724496e623f98fe25d986625ee63e678497724496e623f98fe22483e218b93e64fa8c623e98cde6788ffe2428fe63fb80223cd8f6e3d998261a68efe44c90563878e3e43fa5a2107903a660929a4f3496322b8171257cc9a115488b05a8f360bd482799882f60c083d240786f33b48caa38042f70f88cde106a5023f840470bd888a209940e1bc9f5e540804611a94da7d5a0be0f881ea33c8b0a92a81ae557404720986f25038902243895e5578cf27d5844e1128046560495f2438022240952e22483e63148fa6337a07244787f6424a4263fb94ee3cd8e564e39555011df5e008952e540940e4cb932a3148fa6344a2ce7c2956655581f22508eda4158caa403900a011a54a54086fa53b84d6716494307c832e48b923a472919247487c619646f3209940e23f890a54b80220f98892244846a5369f567be8cf244c86f25574827249882524bc8ba64348d70f98f95222c8d6222892641d87825bc488b24987825b942f70bd892e2408c521188cb698488ca34d9f562c28c9685a8eda222952e5599556560955e3ff8409222df56325a16a3b6830e22298f263a8a6263b49331eca42524bc2f6249886a249957524acd7e3c349271fe88a32438021084c2124c242f70bd88a231488ca5b58c52232878255748a322880221fe88d5228c8a2239c83e5b948a323d88a2235c86a55d48a325a883222848cb2d692f9228e5e2678488f22b88ba61b42f720994da209886a55d8c520f888a20bd952e4ca95824cba63e3ff951222d95662d38d26325888e85a48b744888a718491310bdc82622883e2341886a55d8cde2dd9502242952e56080223ff982644c861248095662878f020bd48a30f888f6008982644c8e1e5fe8505223cefa3bc91fa909486b41d9581209c82620f96e621a96ae222c3e62248f9521ac8f6138483f41d96f1209c7fa209883723d8021209c96a209883341d990d209e25e25aa5e23609905125cf020bd8cb285a422722b8495087c21e0898059207e2d26dca0711fcc1f20cb47df22487dd1f8c3e6224841d1f7c8ba63e47d322d8505065c19684947c365499d241c99d5078c026078470b06b8ce6288a19e1c247a32d18d351e7cfa6836a3691e4e1f288b478f07b898e2c7a1ad1e2ce9e85a477f345a5aa8fda481172d01e172477b5b7a53a5ff47730f98d511dbcd1a10a899211c8e751dacdca3778fe9) (ReplayFast.packedGroup 6 0x2e382ee13744fb1a8802112cc4b241895821a684b24188c5213e896a88788ca5bc99a632d8a2266f44fb05984b2418990d12cc69a31481660118cde232991256199aa25a8c265bd8ba6984895666343d73f984b23fb40670fd8c6292090ee8538d6a35e848a1248d860a590a63b08e621398065059cb921a68c520598fae13e87f60df9ada11987be0f59efe37688ee6699762603998a1ae89561bb9d651fdc4fa1fd897b1e095811fdc16623c96f213ec69a05988f201184fa0df9ada1198ebe7bf830241888ba33796f666a998e0f88f2a88c44fb41888ba05988f2011958616a96f5059c69a3148d0a0118b7605980221fd8466283a52a8988c8e67c99be6628c1e263897a5bc88fa0fd8f1213e980e4369d3125ecf9e34091091fdc7fa56047cb1fe9589059c69a0118cde22e9062008870a5bd8e1a1fe830256181661fd97651c2c0224ff92c21fe95860fda482172469b011839b8ed907641899e5011c69a1f2870a2438fba23d837e0118cde048839a24284379a0990a5bb843667a99a226f980910dc3e631592fa8b38b0a5fd843644c913a38790e64c5912e09e439b1a687ca0df8fba1c289b6048cc5634484667bfa52a28383d63238c960488c120e690550f6c3da67a47cb01187ca22e99e91f2c02201199ea1c2898626c897a1f289b601189e65bb49b701194a11f2c70a1f2804666847cb011869a3159f0a4bea2ce528990a5bb99862c29f6e66e98260db8c1e2cea2a647287ca474497b01194a267a869a0dd845e3218c9a11581e698e8b0a244804626d81ae642a22e25e9bed26dcc8633c99a126cc70a1a680466b68466283a52a3efa2623268b0a26496ee64299ea66899ba4279985264c4663158376115829a85349871c2802224080465bb80461a689863378c5640483e2609836e44c8e1e107899266881ae52849937c2a2ce528998666e8c1e1e38f8e8a949871a689020118cde6b684662838fbe8988b0a5bb99ea66899ba6618d060f89826288895644c89ce4879022296497b011a681250cc1e939483f22488ba645470b1c2804667a470b01183d91a6c04655f870a1a6804623d883e5bb492f2648ab6448483f25a99091c2c90e1a6c04615bc0221fe957d126dc6a5e19e650fccb161c242770f8878d05bcd82897407724e9d61011cfa63448046318816e1a6824609d803641583f21268942008837e96aa3f623da07a05a83fe15b883e8b38ef287080763c9a46e82888de1f687e610fa59624b483f09d83fe1a683f21268fa600d90562e48c6220f49431a682760fc849a0f88fa600d90563b68c623379826783913244e97da38f918e07aa5de5c8a636909984a3cd878e4e3985a8b39851126c3e23e9803641588fe2428f020089e0e60c985a22485a61e398527c298490fccfa609d81c65a787ea008880e23d816a5a296ae3cda6360fc8c1e5b442771a681c63188cde90983fe3d982760f8897a25087da12689b28b3898681c91167dea44e4db936a87049b33e98c623fb81c625e8cde1a68276250849a37f87da0f88f0e4038e823a5891699889b226d91167dea44e5f88d7526dc3e23e9a07210698ee66997ee665830294e878e815913265d91ca98d91d28e1a50d26cc3e23188cf24be8b0a26b91167dea56291397f126bccde2e4841a1078302066a5a6815494323d894200849874f293c687049430f8894125ec2760f8869a337890a25dc022250d82624cd132387923e14147cf30787ca8a946b73b6876e3c093d24f1a2127c293c109dcfa63188fee389a4263d98f360ff869a07193424d196f222e82765ab83e61ad969a126a6621b08eda87096da8d5a06a5b59f0a4be96d22c28c1e0cb8fe248c8302483a4f281546b707193464d08fa63188fee9098f660ff890a3bf802285a900e69387f65a242774d193423d98f363e98cde40488fe96d8ed25a68eda87091fa1b096da3a08e9607ca06a5b58cf27c292fa5b48b0a09d469b2e481c63e9869a00d90563b686b6008890a05a83fe3cd87ce50c945622b81c11adc6b66b68466283a26224c9826783913a614985a2de984924cd69e5b596da5b48316298469b2e481c63188fa6337820290983fe3fb94324c893265298f363d983e222e869a513893251b849a9988ffe0bd8dfe870830247e94928158e823a5912222da30244c948e3878cf25c24933071820250c94a69098f663e98c624c883fe4c9869a51383e23cd8cde23da5b60088eda87098260db949244c8e3e1fd943a98d948a4e39e2a0b5948d1a6c8ba0f8a4263cd93264c883fe337862e23f890a3bf946e008a16a3ff98261d6869a44c948a3878e3e43f8c1e107903a4a68ba1070c3e2070492f15a892b173826120fcfa69098fee3e1856e24a41c381281c24b247cf3188fa69098fee15b8a0e24a8f851e9cd7224a449b85a849a245476f3c084323bf46f3126a16909dcc1e0cb922e48e8e3e43a8ba209d895284642d72c292f9080cfa63188fee0ffa4261198fbe94aa2622d38c96))) (q (q (ReplayFast.packedGroup 6 0x47299d63ff97fe3038505080c05205980461e1869a13d820200887ea61742035b78fa6080949a9099a8a0ff8f6600883e2314836e60989e644e999a439a2ce7c292fa10c8b0a4f686ca245876e85a900e693975666c87d265f46cb3e988fe96d8eda5ff99b278a997d1a6c8a267544f722e99d5014c69a059805211c86ca13d8cd20e688e641d833e23d9876242896220ca1420d3886a39d81bd13dc39a0118166014869a1b284f6311888e3eb847223988f624288de4d29d621be8fee161a0b255d8976204986d1a6c6ca1c886ca1a6492f33a8e19248cb0e83944fb3dc84f9014c39a05989221b2893201488e60f88c462e08d123e980362618722433837e96a88f625890760d3905605aa07a8188f623da901e87083d266f830224b498724286ca014872341d8721014c9321b289223118b82059839a2398fa600d83e2415986667893e64fa90520dfa3f223d816a81e890a38198fe3d88f6a600901e87083d266d8302014912124cc1661b289322398cd241d886a61d88ae850497755d85b2619493367896e62238cea55da14261946cb2488a9a0e644fb80786c9071c6c25ff416713e8046059845e4bc99d607188a1059c93205984b2560a65e13843270c99b39059c4fa24c89762618166418898699788932249585261ccee2e08d163e99f562a6803641584421129f362bb8cbd25dc906244816524cc04667580461e1890e228d062676478701187850c9c326234489320498791b2cf7222444fb248839a13e88a23e986ca0dd893241d896b1fa98751b2c90e0088a9a1b244fb13e88a10bec2fa7cd44fb25a83763e984fa24ccc463dc833624c8ad125ac7fa55d49332a8a209248c04613d48932a883362b4a05677a88d1222cb824ac8cf67cf90f520ecfaa6b39f3e83547f711892f11f3cc9a0f7a0411f2cc462e08fae3048b2e81889a5113c44e71a478700887fa55a470b667907666946cb21a90761a8c7ee61d469b00884fb1fa986513dc62a67244ef22b88ba62040673a28ec5011c0460199385011c06601199ed082e4465e3412f08284660dd917632d843204b433304ea14d04bc12e01683320f244c30f883e65ac44573af878682342f7307a5910bbc6266ea411b38ea27a046421f1308411086deca786851e793408f1f298cd019c04633780661a68c5208787da086990e52983e6023a4e20bd958224883761178c8698e8c9a2c2845607982ed0bdd90e0f987da1b241c33cd86a1023c06608694a6087990e01199f240093f64fe87da1a68c521c2958224e808e5bc87ce0088fae0dfa07a05a8e263cd81c20bd83020f480f613b850e13d9132877a17a07999be7c6a2ce66285ae66944f70df8fae0f98e1e472a07221299a61c09f0a1f984f610f44ef61d9582008837e18b976216184ee8fa85821e69dfa13e9e391f3cf9e609836e27999a68b39f0a66f883a662470b0f986c9086c21e1a6806601187f64188219137c5761f9421b1f6821a0f98c521c2a47252a981222296f6341a53a1f39132008837e81e816a3cd84dd222cc523428376117891a321a63a82c8fae81e8c8e3268cf227f8c121158ae62d947f7011821e1a680661fd90621f6821a0f9a47231494aa50093fe24e808e5bd8d061f380220dfa07a05a8e263cd82f60c083d203d84de44ca1de0798d627c6a2ce66385ae66a44df3378b7638790fe480a07240e8a1e66a8eaa13747cf609836e279913266a91ca8b39f0a47499c21f3998d20ecc1e8a9408f0dd845e0238c862378c9a758867a11547f7011821e1f6869a314870b08690620f995861b2d1de3cd87fa1a8db46008421b4189911023cc520dd845e1318c86853a6960238c9a086845513ee04620e427b2c282790bbdf0246b80f60c0827a6dc8419087c69a01980460bb86a2529821e61d88ae13e980e1c286ca5bc44fb22b88fa5bc9e0e13e81c1087d4a6337821e5bc83e21fd980e24ca44d1fdc3e233788ee25d44bf05e86a9087c2fe4fd93fa67c88fa895837611784c6938980e0cc821e66f8f123b884bd1f4c1ee87e477f2cf8f891a8c046019869a0bb90621a8470b23c90511a8c6a2337870a5bd83e21f488ee604877e91347d35bd8022609877f44c8e1e49597d51c2c6a222e8c5223e845e131981285383021b080f634b8d3633c8b0a80f99a91a8d06252a44df33c89ad0b6cc1221882d912fc6f675d42ef01182ee12f84de56044e32049875137c30e33788f25bc87d24ae44bf418958623ca5e25bd42ef0bb84b313895810bbc046059c02241887fa56140670118b9205984b21a6846613780663af82ee0c096f2643889222240672479ada3378b7632d806667c8d02643987666999be00883e640084bd0bbc46634282ed019c37632d84666b692c2318a4828538d7a1238d860198f0683284569998c9a0b28d310bbccb60bb44df418804605984b21a684de1199ada2838fbe89899125bd99aa663910267044df4188b92342846632d870a0bbc3763188fae1df8ebe7f590ee) (ReplayFast.packedGroup 6 0xcdada119980e6698a0e89899be00c99890b5c02606f80aa67c88f61ff946504bc0aa04b88fa5bc412f13b80aa02382fe06f82d604b42ff23c88f65bf412f52c96fe501988204ba0c9023c0aa005897a02a808e0b5c9025bc408f02a96fe23c80aa023412f0bf812d06fc1be13c80261ff83cd06fc16600584f21e0802641c83e233784f60ca990e1f6980e560a53a07a81be315913244e830238790e6823a07203d99a60b5a4d90cac32a00944f700988f60ca4167005816613c43cf2428021059c02641c96f22408166315890e0dd845e1f6802641c8c221ff8fca0f398920c083e63f844f33328025048c95e321401704880161f044ef205802500cd12207e803244e44e31868bc5136e68265944c337ca5b912ecf6e8be439b0e6a349116cb16867420f116820d11fc28248640cb33780c910dc06e4aa40bb02880b9102d07a00940173f080150ccca3e26841270cc8125100cc3227643973009b610e3cc3a420438b2c384090cecb0e7df432333a9255048c1224bc424f6dfa67a095824d0c7cac21958eed00cd23600c4123009831e04880267dc831f059845e00980aa5bc83e20c8831e0cac7fe008431f7f18b0a0cda15e2548cee2ef8f7611796f211994a64fd8fc23c88c3e2e0a3f20df84ba0c7898a858998a6af80f630ca43627499be95892050c8c16611780aa5bc83e21198c3e2e0803661d9fc6414831f2c28fba8fca43e2628ae224299be4c7a1ad059c026059882a009416741c9581048d06667c40e77e290c502ad072009404730f88c9009c02601180161f0402702a801603980264bc812211784c2119883e7f18b0a30f802252896ee27999a28b380e6008982644c8e1e0598cea8aa8505059c016671832a141412300580e615b40ab05988fe04889020058026091a6825bb80aa0f89fc62c28c3e8b397f692a822706a8505048c22600992f21198121089c01600988fe7f192f233b831e240846a06596ee2d38226609913a48d980a66899ba92e99850c7d2f27f18b5a24084690bec7961e68f4909ecf7693142270398021059c0164e240e700580e62429389039c01601187c2039801605940e700599ea039802630f801633a938a4bc88ca23d846a528837e10d40e7005980a00580e6059c90e4e240e700599a200580e69a080aa048c01652840e70098cee30f80165bb8d26814a52a2c28b4e661957e66e898e89781fa288a43902ac016009924660299a25bb81ea06b9381014cee21fc4033288892100bc94a2538735009c3da005c0520598122005827a009a2f600b80320c7906261d833a8bd906261d88ae60382263eb837e7d683e231487be529a44e07a913244e9fc638790e62c28b3681ca4da66980f602aa2ce82382fa03999be7ee88523b89c850c7c2268bd827a31484ee60499f261e8cea0c783e21ef94aa91381ea44c913a7f18e1e4398b0a106a52e93640330148122005802600ba2f60598322418987623b80320cec80e5d8403308980310c8c2268bd987a23b80320c7c80e5d940330df8fae314a55e7eea08e956a15602a92f500bc01605a80270598052048801609e8cee2e08c5234280263dc8f623da833a0c780327d5803600b88f67f1819621f846a0c888de0ae82a22d68b4e84e82ce1d4874a71b92ee1f686c619c977900cd87a00c830a561433b41884e2560431f24280263dc889100cd58667c88ba33a92b900bcf720e38cee3429f5600d802e7f1819623d876621f846a2d6895a83189f239f402f00b803200a8f7233b8d0a00d88f61d9887e1018e7d0bec38a13c87e509ed6f20c782fa09e82273da8f6224282250c7d6f20be8f7209e969e5368fae33b9f5600d9fc623d846a4158b0a2d396ae2d68eda5b68ffe0c796d50bee42609ed0625bd42273eb837e7d68d0a8fda5aa8bd8cee2e08c5223d80364159fc681ea0628708f0e2788a320be87e502acc52342a2ce1f240273eb8c523d2a40e02a92f27f18fde11a8b5a7fb4017014812233b81660059c12009802225a802233b9c1241882261fa9879089c0220ce83023d28f6285789460e588ba609913a48d836e0f88cee7048b823148d0a3e980364159fc694a8b0a08989e61ad89161fa937261485ca25c8a6e8628401089ceda3d893229b6a1c2513949207e9e2a89b948a21d948d080ccee94a402733b9c1200887ea5a740170148122059827a080802200580261a89581009d06256185b261e4017008982644e92360e38cee2e08c523428fa600d9f5611f9fc6065905611a8b4e0ae82ce232a36a136895a9b689161d380160c0833a0894017857a0c67fc802613980165ed97b25ef8ace5de42271fe822613f95610cec8ba24b427b059820200894da1fb969d080c12201481663dc8f4a0cea40e31492f27f1846a2329045048c052314816601182023eb84f60df96de1a6890a23d81221f798f652699d60718cea5ff877a07aa6ea06f913a06b8302439999a0f492fa03d827913dd6de0f8956a1a6890a23d98f60579132)) (q (ReplayFast.packedGroup 6 0x41895810d1c0928f843135d0975e41d9761095cb124ed40ab02180aa0f6423756386b6505423341d967d08bc77e2faa2cd01fc23201f971107fc7ee60f415b51f94aa41894a5025cbea2fb8e2287940830258082333414b64c9952649860665641231178121042d63a59e907259f40df58a962658b811e58c40bb062868e0fb40b7590963e416964502cc1520568c624b740a7418907641c968259c81f659e40879a4995901fc0de08c407715585526d440071c5863a18d9c85000c00201d9dfa01f80061459e3901fc07e01d800e485400701f80d6001921602280766a09a86000850e0988182124814a0548c5e94d843201683722188085001c07e01d92160039216001807f01d9dfa00085466cd40770009216141807e01d87de14480b2485808a7d3826101dc07e01d8002029855678740b30aa9cf5029c002143826238280871a0a38501fc00201d85526c4407714e800101ac52614f85126c8400301a80027a79b3601f80867a480760294087485920a098407f485808a098a2ba003c2aa758400301a810a000800e14185ba01f9e1a01da5521e09c5501fc50616e806a0428002003860e7b3807695487821ff407711f9215003c0b6141400301a8262485800202e80b60aa9cf61839da1000c06a48582620009b1201da275000c002485800e01dc2aa01d9639003d216001c08a1f64003042806a6d39b566d6800e6b286460978ac21b6919e4659fa243591f2000800607f400f01a921600382866bc400f01a810a6d39b566d6800e6c882621a186c1003cdae39c847a37c86421f2808629291f21299b4a000800e01fa3466b5916202c92724999b5e3ce8eb5042d21601a8262141810a4829b11042d216098860e4829b5502ec5068ae808a02ddb121839b55021ce72451915a452926a4b1919a12b406b48580ba01a86d67a49e9e0219d620a180a771aa5521e0408728f9dfa7a69e9e7a48e72029921602180b68668236028a5367a389ba59340b71a38261021de9e7a49c6a09687fe954a3b101ac0ba28f92162a1808677e9e9a7a79e8e36b806a7a589c61e8406b021921602e8a722a29e9e28f9dfa7a68e720429c6a2a19e8e24f8dae01a847a02d9e3a37ca34e1d791621cf91ee49989663c68f3e2e491d67a840b7098921602e8a722a280866a19a821a080b5077c94a1cd410b6a09a8609892161a380b721ea3d9029cdae8c891a1021c0ba4858a8a29c8a8628f850616e80a602d9e227859c5639c8daa09586460429dda37c808645891727ff927247891963ac8eea41886dd042c81609840b714192162a18a3e01a860e1ff9ec202d825636e81de79580861d7916245b873e47b90c2259810a2e483920c4834673741df4858506183880e1918256098868250540a71419a3e0989216060828e08b9a4202981de776422f1419a3e0989216060860e6a780a679581df1308aba1a38235029c0a68cb81de0fe8a79077c68608b40bb02e80f616795b102ed21602e826206086d67a49e9a077965a0288a4a7a3481771586461a095d51fcc26e0959c791ddc28674746d724e9639174d06258e45bb7b8860e78944c3141826216e9ee21308e6e1a385d116ec60e7898e7213044af3ad8eea41886d502ec0ba1fc8776098818212b9e167899c5601b85b912bc50612b87fd1f7c7de77646c350995d61b0963916ec0b6095864624e86de46790be042839e16e9cb9203c2ba76847773439d6112bc06a14182561839ee27b0893a1918dba1b7919e7e884ae1dd85ba73747ff71a860e72047f30a381d91f7de3a1839e551f6e2ba09847d319a9df1030c0c21f5478727f87851f2c5121838dae3ae86424ad92be7ff9fa28d1800247c47a31f5a53e8d4479702282b28eb44c3021a506130478737f858282447832b096611ded5ca59581fa567475325596691aec6ba1b3474f38f86d11d2d49e27799591c8cc4e1e841230dd81211b2c6ca51281ea07e94791b2d42e5ae81f25a546c71ad942207e94151adc1ea07b95cd1a8d59e5668956568469b318879d172d5be5968eae59f45c7365928915bc7ae1eaa52113fc0163398cea64e416703f8c36483910e05944f70029da10bbdda20bb9cf5039c0e630f8cee7f192f223282ba0b383c913cc1b6708443f49d843d13bc4d66f744b3169993d102d96a3ab99310f3d926255993106ac01606a81b651d43cb71ba24a93e9fe10cac85613942ff3aba0cd0b5e5ee6ea41bf6508ee25f9416783b8a9102ad07a02a412f769864e75040273cd8f422ef87c1005c40a005802602ad072678408f1b0971900ce0de17183c9005c02641980260058b7630880aa023816634199f200c812e1198a0e89899be662890a263918a008403302a808e05983e200c812d04ce52a3ef8c9a264408f02a801625e80aa023813224396f104cc0aa12c408f02380aa06f801600994b25bf958a64684620c3a07e4479092984a25a664a23204c408f02a99f223f808d04bc1be02a94a5023c0aa023812e0f882d6) (ReplayFast.packedGroup 6 0x795863a141409b14180b215f80a2026852e1b982ee0a79da10bbd0aa0c782ee1b7452f02c80a215f853a42a40a3028850512dd36676840a302680a20ad9da1026c09a141431f57580165f942e31cd82e5026c0b2026857e42a82e219a82ef37f85d68b092ee00887c621b88150b8c57e0bb857e42a86621b782e5090cfc202a409b02682be028c53a02c857e17b86f611c89120e6409b02c858615f850e0c780be14b828a12d80a202682e215286d617d89ba10da316090452f02c850e15f85860c7852e1f4854a1d7825a17b82b6129452f02c850e15f85860c7852e15586ba19882e5155c52271082b614ec6621bd4523096852218b86561bd82b6769452f152875e0c1825a148c2e61b984a7509801651f431f6d386ce1f49b5a39c831e6b2828a0b8c6661bd41bb129867104fcd960b840b30c481ba1489e3a02c855679440b314b853a02480aa3b98dca06e852278e9e566969a561228002005839a4ed996a2a6902a8c099527979e4a9228f66730830e55180b204f880e40783ce1a18ed102cc39a3e9833e02c876e968a169148c1ba18d8522188463714ba3c218d45533f58fda82680b114bc1ba14b8551203c2aa747455378e85526c8452f06e852214b9b3514ec1ba18d9e3a14e9dd918dc1ba145852277e451f01a863677e41bb06e9fb214746db3118c5a476451f14780aa0e688321a186ee19fc67e85a4687325a11d147c8321a1823213cc506005840a13c43830e0950511fc016533421b1b6887506ec87e1be81ba0b2847d06ec21a0e680aa3e9887e1be831220c90aa2aa851e06e86fa3718dfe8059f4a27d886a7c5451f96d905629a8c962ab421b21f86fa0c4883220a8219146c2ce203421b146821a1478685146c51a1a1487f20c866242a487759687db005993106ec1ba0b087d921ac29e203451b1b69dea1ff9fe621a851a7888a526f3486b6d58a526ae48630a7910520ce3c620c483f5d0801656c483313086fd1c6d95a005967111fc71a0c440c30768a3e11fa19a06e86ce02880c120ac2ce0b2880d00ece168b6850200e88f63c548177ac9c0e1899e05077ce4e2058d8a253876e07748173918e4e19f87e117ddcc672e85f673747ff1ff9b4d203dd1e6bc851a73d471b1c6a64e1459b111dfde5a789851a6d6473b4fd93e641d93ad069d77e06940c31cf877e1b587ee37b89c603045331ce85321459e1d1ffde1a1469e4d0b8cfd20b846d71b59ec11fcdeda79f8602707451f1ff9fe61fc851e2949e211ffdeda2949c1d1fcdbce1479c1d1fbcd963689e211cfc73e7b647db73d9d1e1479d9d130c2b613047cb6b2864a6cb46cf6c49b5617d9b2d14cc5321ce454b1b39ecd151c546787855e6c44547151854a6d447370c1812f4d9812d1b6c6da7b3873670845377b09c161809e7506ec53606e47a37b7865671f47177209b861899c551b7c6de1c586267b8865672042ef4d982ed1e2e59a1e247831c29e551dfc63a795473f78785f679f45371cf851e14d9b111d7c74a72047531949c811d2dc5617d9c611cfde1e6d4851a79444a32e084a104bc12e747473b794854a77647372939ec11c5de261959c551c2dbe21899dd91b7dc261959b851b6dc1a2948a4a70543070c19e5a78d865271743071b683061939c851b6de861959c611b5de1617d9e751b3de7a17d9e191aeded21959c7918eddda17d9e35000c23218e8c5200086ce59f400308c86da33c863a3148d2e8b388ca4be9f0a4a986ba1b59a826a1848a0008dfe372a01615a86de3e986be6af85e67bd8a7232f803e110840623f823a08ddc6a19c82351b7c6d61ae800208c86da37f8cf218e8c528b388ca6a09a863c18e9a3a485e60279ef6073463b08c86da7c286d67a6800218e8dfe1b746cf58e906280d96811aec2321b59e9a000826248581821b686ba1b3810a31488ca07346bb7c28e9a37f86de314a2ce1ae46df6109ea240a8fca5a146db1b585ca7a646cf022886616497291afce9a37f86bb1a48f0d1adc5461459b368e19e39120c4822aa46af095a1c11a1c70a64c464763f883263846430c482e6135802118ede963f4967918dc51a6cd462314c9e95183c25a71a45d30f083b2304448b122849209842073a69f4a08185d9150c5d25a0407b58e807a59f44837fc8482476452b57095da41c95dd144c542144852a78745437768542794460723996c10d3cdfe3838fed023c08e1ae86ce1af947d023d43a02397410cfc74a0d383121af833d16ecd727ae433f527833e51f453f344858a2e5a30e80645275f9907260344c313d850512bd2ee49f44a71299c6218c9c5d129c6361ab447b1fc9b4e0979ac90fbc58e385a5d1029cf2e1ce400359f963a08c83ee00086d67a6902a7a8810a37792a67c28cf212280a64188fd65a090561f88cb200d8e4629d91da8f58ab10fbc6d67a68002042967e08c902a3149ea258e8dde4cd965a12280a6418968285a87e21d68c96391964e7fc86221d49e8d08cd67208c96390f6d546)))) (q (q (q (ReplayFast.packedGroup 6 0x8de8075015c02a0158061001c0061264063003806200a80ae8e5839a24384720cf9d6102bc062021c69e003407701d9e961579b35018c08601b802a018808e0b99e9e7999d62194844e11c406300a8002021800e00593b60189742123804a37780aa0e687e224292760088802551406301b8dca0188399021c02a00080164ed97420988182003848e02b85469739a4a035808a82983b201683c22e3a49e81e808502bc02a00080165d082620038e0a1a0808e1ad9df9017c47a0179b35018ce0a1239abe018a43e078a3a900ac00e00a865e02b8e1612b85d502bc00e00a865e0e6809b1e280a900ac00e00a90aa15880ae02680b219da39602a839a81e890e11b9da102cc0ae0269eda00a9e8200390aa158866e02c9b56157831102cdee26a79aa2158a3828e180b20a587520b940b302480d60d18762054409b02b9a9e6a8800e00a90aa1588e0a0ee8452316809a19da3968de8fae03a82d902bc00e00a90aa158a4ca003802a42a856202b809a0c480aa0e682323e980163fb8c623169546041992502bc0ae003802a42a85621419fb204f82ca2aa821902bc00e00a83be42a409b1238e0a3729fae00b83ba1f88399013c0fe551402b13086f619b800f02a8fc20039e5600a9e3a000801602c850e01392166f8861a0269e5202b84e28dd9e4e717811274740af3658141026c00e0139be200a921617980aa7958002005848a02c8e5603c811664c404f02a800e795802a000801602c850e02b809a16380c60468282747804e11d40c7203806d026c09a02bc00e00a80b202b85821f7850502bc00e02c802a00080aa02b877606680c612940af02c802a00080aa0039e56162809e00593b63938e46122850e046818287680ae0e64143467919a469927238e8e2e26a811634e411b78e9e3617a9c5e06e9fc205d411728f8a567fc9e49030c2aa89c406f060a215003c02a000801602c800e48580aa0308582012871a3cd806e0e68fa63fb9a8a1b68c465518aaa654830e967410f32f887a0638f15030c00e02a802a48585e6000848a02c80c216680f300593b63918e4e39580f2129839a1f886927d28b4212040f308980c5030c00e00a800201bc01613c9931003c06e00a800200580b21c680c205082820ac82aa00399267109d9a18fa56e2c9831e64ca57e0e640c302c802a015c00202a871a00584a6030804a3cd839a17c8fa66498fee6a2805631195464a1854e65440c3129819a031800101bc11602a802a000801612280b24ed858a166809e3918e4e01b81ca141a1da0e687e202b828635184f502bc7e202b8d8e47e8f32813a01e1c98bea03c40af3a68ef6030406f02a80b200a859a395858a04582466c7806e2d8828e06e831e1aa8f020e6406f000801664c871a4ed848a1438e463938e5604399268ee8b266d39ece7af8daa0f3806e654839a102996a1f886e2233902a4679e1a7b59fbe6c7a6da02b86320c7411702a819a00a800202c84a616680c71c68cd20058e5664980564a18e1e10783e20f996c263889020e640c306e831d02bde7610d9e79026c02a16680b1018d0563a99b6d017c60e7a4402b026802a7949e5602c850e02b9be20188246141870a15e9b22012a2463f49cc2029839e017811a79289aa7e28f7247640af00a82ee018c09a00a9e5274784763f480a6013da8a3e98399012c8d202a402b02b80b201286e6026802a0a78d4605f9d9d00ac0b201280ae03086e60c78492091809a14380c615e802a7b69c826d586563f49ee2029849e3a69b0e2349ec20138dde1b6870500ac0b2026804a09186e602b80c2031857a14381866c3a2c200a81ce00881d6365824221b8fd21f180a61559c762348062127a2421c79eaa3dc8115090c86e15241d71f1886e7ab41cf4bb8399061c31e1e8817f3f480a61e28399031c506143852e18740c31b9831e0ab828a0af82b61f486ba6bc852271040af02c804a14186e6091809a143831e13090aa15e886214187f242a87ca3f480a62348dde891872e0e7811a26a89c614d9f8a02b8f7226040a704280a30059965012c53a02884b602c804a42a857a026850e14180a602f813d028c0b201290aa15e84a60289c22720824a6d540a302c804a42a857a026850e02880be029c5061bd87f23f4862e171404b026804a05ea2160308505012c09a02c804a720850e7a09eda37b9f8245891ee029857a6d581da28f87d67b081d67b3825a12940a77a09eda19280c61fb82420c7404b02680b215f857a1bd80a202f804a3658241012c57a02881da1bd809e073817e061804a71f9a9a6a584a60969d9e7b284722a288fa2418cbe00887c60299ead15fc09a15f80b1090c50e18b82424a2457f15f86f6365850e18b85061d280c63f4928915fc73e141455721b9c0d152c7c66d0452f141871603187ee37b8fd24a28e2e1b792a28b09ffe21ba0ba1f1881504fdaba1809b2d028db526cb813e6b2409b02c857e02680a214187820bbc2b674740a302c809a14e857e) (ReplayFast.packedGroup 6 0x841912103ac17e02bd63a0018cf294a84a60018c568b3966202b81ee03a807a0098006315a2ce10c8cf23498b0a7c280a64cc964e5878fa60faa5621e390de402900e87e81f669395b103accf2001a52a1298006315a2ce598807a02b802633c80063158d262c29f0a07b901223d80a659380223e9836e1e38c8284240af33c800632195a9009c0ae06183e203a80163f08cf20018c563498b0a8b3a52a7c28d0a22184a6649994265a8c3207b8cea02d80220df8fba23da5621e388de6389116490930232a8ff6009a22e28c903a06687e63aa86860be89522e887c1061c0ae05fc0160018cf232196c103acfc202040b72638c32341836e3e48a964b340af04f9639001c0ae2328c5202d80065348016552400702d80060059545001c00653140b702b88ca31480a602b88ca2faa25a2d68cf202d817e23880b603c80ae2328c523058bee2f9a25a1188b5a7f18cf27c28d0a22188f640488fe96d885a3b68cbe28787c22dd907206185aa7dd9f6203a96ba5a8924231c898e0e34187564852a58b959657d962607e898e3e491422b640b703c80ae2328c5289684622d69fc622187c23d0818625b907202d418741c905a5b3417f08b8a2a3bc9f520a18222935412f599801665240f304b996903bd6ca00595ad02bccf203b8c5234b846a05f818e551890222188de2a680ae526941e23580f102bc902237890e7c281ca03f963a65a98e20088cea0d980ae06141cb2378c52221962663483e68138a9a3cd91de648418f00594ce03b817e33c8c5234b892611a417f063817e2378cf203b8c5234b846a01e801606ed83e23c91e905fc17e063c18e00583da554418f15094d505fccf203b8c5234b846a01e81761298cea314a2ce7c2817e061c01633c8c523498b0a8b39f0a221995264999422318f729978c3603f830229d88d20088f8e389836683f8c7a4c1417f221830e3098b76005996e649994234080fe263815600883663e7a0f9055c0163eb88f23f9815663841770059969055cf368ff40ef33c808203b8b3e34c846a054c90223840ef0509f0a221815205d846a4bc87c2551963a0c380ee520992a65190865b140ef05580ee3699485055c30e055994a64b90865b2417705095460509966020890e29041570d298e1054c142020888623d815211a92f21f0963a55185aa29096c5054c902020414b20298a1050c0a604fd07204bc01659f40773368075034cc3e4b980d2053411b05587e5045d00221340db1eba3c23fa40d303480da7d64113309830e0e9410f0dd845e2eb410733b9c1103cd46a005941903bd42e005941103ad6b60059599031d846962954d02cca4255140af309830e236a095009cfc2009409b21585dd025e40e167858a27a8e0a08f408b5b1802a55240871bd9d7100ac45e00a4077338999901ac25e09a9aad015c2666e0402b315a14d001d072535400302a80020e6800600aa05d001c00200a8006123979e0958055019d96e0059681015c02a1f8400702a80020018e8201540631ce86ad00ecb8a00bcd12413810d001c0060008ed60e68002001802e1a39f66404a16a02a402f0e6806200080063a3849200b803a02aa16a402918500ec06200080063a383125dc8039018c0060e68662026405700a8ec5001c0aa00180020e68dd6344801a85a8c9632e8065012caf6301899e8794007018804a0a48006015828216240630e680aa85a900a0008e86012829200180561ce80622a3871246140633e9879e1a6a36a316a26609f404b001804a1b982e1012c2e219e80aa00b8006000839a1ce81de3e9859600a8fee1cc809500acdce72f40070c480060a4805605e80028e3802a00e8dbe022804a1e587120a090a691f8a021ce839a516805a0dc8e021f885b5015c1ba1aa82e5012c0ce8e981ba0b9403b1449e3a8b99e9500ac51e01a9e39001c00600a812e0b9402b19e80070c182e60c4800671785167154007001800f0058231001c53200182461bf400751f80061df9e267a182ae1219c25001c00251f800e141800600aa18e146402b1ff82ae6f4400f36f82162c08ec9001cac26504003015802a0008016003995a0e6807602a8fa6001856a17c804a5df9a8a3fb8f365518c46654830e25ba14605296c2084a56d001c39a02a8fa600a800e00185e600e905696d900e1a085cd001c0aa0e6800e001803a1a08789001c02a000801602a996a066839a3e98d126568cd233e8056003800638580628e5850223d890e03b80ea63896c212883e63ffa22e65491162dda2c67de925a2c2a1de2878abe8c99941018c00e00a800201580160e680aa65a8086001c19a00597423e9a5b663880ae5f98006038828201840af005890a24480221e496c101dc39a00a800e485826202a88663e9826285aa5b61a0900e24a40570e680aa3e9802a01592160008016003947e01d856a1599a8a11d82d6758407700a839a01585e6003807600ec68a00e407700a839a02a8fa60159216179800e96d86828f74063)) (q (ReplayFast.packedGroup 6 0x4380b103ec0061f68085023c086005808e5b0813201e890e02cc08600580b1023c08600596c2021807a00180fa00a891298e812224387da02381ae129408f8c1845e31580164ed93ae049a3921be80220c7974202384ed03ec07a243808600580fa55141172ad8d75042c01604b8a6264b40fb021801600180fa3d08149040d6de005811d021c08604095ee1fa9639040c07a021883623740272558cd600940870408086898807a04281f682f8b4e7d58c9685a8ed20018c521e788e217288fe2158f0e3578e6290987ae1eca16e533a47a0ac82ca1a9408758e808604081d610a811601e80060508c523e99f5607da0be325a16a04a815a8198b661ec8f02209412b82f8c524bc812a1c8a4263cd81b904ad1b639581de535882256d408700185ca3b3807a04088fe1b08085040c1d610a811601e8102119810a2a6812a063891659f8496533961e59a81ca598418f01e8a9a07581169098f6659fa4263cd818e06ed4ce587966a593815e3fc86d1063c3fe242a052325a16a58793324cd966a0c78ffe0faa1c222d966104ac07a040846623d81b9040c12a075842a045807a11a8c560428fa607d8a9a81983fe3cd8f661e687b207f818e040a16a8058212245a662137a08d084cf0207741034038e264cc933659a964e5099a4e16b810256c418f50a9652588966e06386d20faa1e258441ff075842a11a807a0428fa681987ae0018c561e7821104acc4e075842a045807a0018d0a11a810a3e981f62a6a6361e78e42392a0661eb87b204a81fe085821a1b086fa8de821e9299f1a2658b46323a446174a1b1087c42a08e86c67169c5214595b1086c386077421701e8006084c8fe07686f60ca850507fc07a3e9a0661e681f6075842a4ce933e47e87e23bc8ef607fa37a245a6621f941ff075842a01e800623f85ca1bd823a1b086c671c41df58796622f39425072c15e3ff81c9075d5aa073c15201e41bb58e80221fe94cd068d072029415b7e787b22348fe627fa151055cffe0f9925904dd4ce47a95ed045c00659641071b49f2681c40cf2d78fbd01ec07a005996e001807a13f8016020888603388de041993260f8136055816a94a8fbe2838cee2d78115055c0160f684ca05d4137005993213f815a06b96c20f881ce81c88ee44597e67dea44d047c4b2526410701e80ce2378016020800664c983e0418cb6984846223c88fa06f8f1282f92f265481a20f6996a04883f600c8f4e0a9829a5d083ce64999420479ea61569b65041c07a00580ce221983e001993223784fe020815a06b810698e81220dd8c8611788fa2c28cee9a9995204d831665a8f4e0f399261b4924e494922644a8a5e320842104dc0162d18a9e3a881be1bea28e0239c09041c01623781ba0f640d707f8021033c00601e84fe0058082035813604180ce0558466283a26264c81175b099520f88d02005996a3fe80223e7836e2dd99260459941055c07a0358136033800613f88861f6815606a81cf0f8841e4459f7a609802106ac0165b04117307a48d033c07a0058082001a63a048802a13181168c180ce0a687b21ea8b668e288d208a858624688565eb8ece13941370f6808201e813600581aa07599523dc81cd075c0168148cee65441ab01e81aa221801616a96c106ac0d601e800604d8cb698484624bc83da068c0166548c262dd8d0200580220f399266508f9e0d9a0ae03241370f6800601e801602081aa068813665481cf314800633b832504dc006020807a06a81a2221830e04d8156005821e64941ab0058f363dc80fa65441a3035807a02080162348e5695a415706b815904dc07a005800664c40fb2da925244a830e005888610481aa5eb40d70208c523428fae3fb8fe61e687b2055816a0dfa08e13187e615d80d649d850223b80fa27f81363498c8e15441570f6808201e81563eb8c523f98f3699780162219952005896e5b041570208c5201e88860f6a65e0058156654417f05f94ba1fa94bd05ae52a32384668988c52342a07a05a837e1ef8afd063c16a0df818e1ec81a1045e63a00a811613141cb0fa88a5063cfae3fb8fe63898f3616b417f1fe881257841171ec89fe23440eb06d82fd02bc36e49840972e480160c3838101ce486025402726392d1001ccf2001a52a129807202b80160098006315a2ce10c8cf23498b0a3219f0a65996c24eb992665080ea958900a403803648181f67048e2669399520bd974103ac01665996c264999423e9827501cc00633ca52a12980ea02b802633c80063158d262c2a2ce3219f0a221807103ec16a3eb837e1e687e68fa843d01cc016659996e5b093aa4ec992665098e20f8898e07b900285ea56205f8b3a44d913a44591ca48d8116212832e83987023b78c662898772106841e16f80720b7917e42380fa0da90a2134891e061cfae0df87e503accf2001a52a1298006315a2ce02b801665080ea02b83e200580260019f0a659996e649817e0c788ee008842e307995213e88e905fc052) (ReplayFast.packedGroup 6 0x63881ba0fe810229d405333b8c860229fc62d4992658e818e03c8cea2c28c3e3428052903978225483020598fe64478fa23eaa0961f38222638405333b8c860229fc62d499262cf994206380f258e8d0a3dc8f6206e830a014a0964a798e20f7822202c881a20f405358e911648a805203589065f941b303c963a001819764c824606c850501dc71a01d84a601980ae06596c21fd8231065c0ae5b0808298499263078cb6650898e118a25a64c8a2258e8cde3408b763148d2e03c8c9a3fe838a41081be23e890608398e2008808a0f9836649840af41880f101dc06634184a606582320208c5223280f23fe906201d963a64c83e202b808a05fc17e44ca25d02bcc5223299322dd8d0628380ce05a99426498022288898e3078f9e02b41970208cee94a9fc64bc82ce0ae842a065800631488ca08e9ff2431423b0f2850508cd66a005995106cc8c206c422f11683f216981ee437861680e42273a681d5069c1a61f841030698101088c1a622241270698125087c1a60e5421b069a1c1085c1a647e42130699b6d07fc1a66af41df0699f41075c1a6363405b0698059073c1a699b8ec63618e821f841cb356a2ad071c1a695241bb60f801657b41b328f81b23ab8ece0769c21069d3b60059335067c1c6526418f4eb80164cc41570558a1105fce3e387836229180c905dc3e284da25d058ccea0c58f4e1d5415f3ea8c5a40640b707b80b5012c04a2408139012c04a042c016638404b34688420428d1a012800222a8175056cfaa26641570b18a05042c016042800205c88be22698e5035c0160354153005995622a98d9052c01664e88aa635414322a996904ec016417413333a815500bc69200b403f328803d04ac04a1ee411f005817d009cb0e00940e700180e5043c04a23a410b01288dd041c0060cc41032fe883903ec8aa058403f2e3803d03acfaa81840db33b83b502fc0be51040b31d9a1a5028ce5606940632308001012c04a018409b00595a9022c47e55140630018399012c04a005800608c404b001995a9a48062012837e3ee815202280ea242a0661ec879a8b5a055022cfba00180a23188455012c006656804a5eb80629a4808a3e98c6200183126a2a06623fa5b6067831e19087ae1bb88564ba86b27909e31012c0061ce93b69a48fa60189a8a05489160128dfe9a48fa61968061012e6923e980623188152344800681984fa85a801a3db8cb21d69abe818835608c864618a83e664986060d48b0a012a51d022c00665680061ce93b60228fa601888e223f97ae054800602c84721bd80da03ea5d299b809903ec0623e980da23f86f65eb81523448006395a55603e885640585de40f92ea04040db31887aa03683c5040c3ae2fd8a7d03ecb6e1b2823a71240b3018808a3e99a8a018808a3e980b21eba06502cc08a39588e22158852018813a3e98c6212e88fe40497ae96692ea8198f661eca1c29b5a18a95ba30e2e5a16e0b382b602c8c6e1f1989903ae28601840b37779e621899be5028c7b2819406300180a202c9546018800662688020c44063001995a01880b323d80069a4a65e191862a2439546001888608c80b24459f7a05796c1018c06200180a3028995e2a6994e550888605496be16a9635018c0fa03aa6923e98006626864623fa5b6141846e2148856002810223485f23d98f6e1eb80620fba56e1bd82ea77082be12a410300292ea76387c674b857215a85dd03ec0ea24098e103ae6925518a9a00180ea3cd823222183e6477862903acc2e2a68006221835a626862a08c8366331830e02c83e64c1911e38790924a180ca87d89ba64940b30f990f102ac0fe10040a33f08089023c3663e484e9022c00602a408787c8321001c00623a407b00598466558316042407360e85b2655400701c808601e808e001846694a80ce32580a207da16a90983fe80587b285b40070238c5601c8086005807a0018d0a221808a10a83e20288fa62a6a4260ff8f661f6810e02c949a04093a24e7a0728709116006a16a1f89f7a32ca45681840b39098f360f880161298106649408b0238086005807a022a4261ec84c65b0408b315839201c8086005807a00199364ee94825b193be02281ae1178912243a63a04881268e084da5fa86fa627a30613b9745023c086005807a02380b22a6995102cc08601c80a1023c0860238072005807a22180b25518f5a25b40b300585aa552408f021801607396c101cc0863f080b21f092f27f18cee001856e005808e119a0520b382c601c954620b9741023c0863f080b21f092f233b8c3e7f1808e10a8006221846a0cda15e0d0897e0f4835603e83e2129a07293f911502cc0b2021801603e811e0338fbe2c280f23d0992603a97ad047c0fa0238086001888603c8f4204783e200584a60f3a0727c9a4bd047c0860238886043c3e200584a6169a07265091167c69f7a0798d7502cc086023801622180b200585aa55340b33d0896e551408f3f08086005808e1f096c201e890e))) (q (q (ReplayFast.packedGroup 6 0x68072391856a39581a607f8076179819a0279ef60288b6629c8cbe0f7844200f807e11a805a101a18a23f88720c080b200581ba1b0806a22c823501ac06a04b80ee1e3942902cc6ca02c9c7271a9c6640c874261140b305986c25b08cea0458415028e2ce07440771af8ade00b40730069ff6909401b9098dde06380123148d267d5803a00280063448f723d987b600681d63b48dfe3818e020578cb2476807202e8b062d9806e2ac4073909818e3778f660018c52002803a7d58d2600487b600681d63b4901237f81b23448e0238285e6027846a0de837299884be016401b35b900e03881a6110878604085e6027846a08783d1004c03a90980062e2801a07d8dc20408012141405700d846a1bc83720ea812900ecc523e9a0da073400b002a4263dc80e6141400b31488ca1e780a29098fa6001803a240a6127f284622448cb67d58d36325a16a1e981ca3e180561ed8fee1af8786141800a022405706f815900ecc52232879e028800600e8056485870e01c8c961a4a16901ccc527d582ba349405700e890a23f849631488ca9098f360638fa63448dde01c85a21a4a16a00681a63258ff6814a52a3fb80ea389835601d801606aa1be02283e2015407703786ea1fe847d01ce426377803a2428c52232879e028818e3e9800634485e601c8f661db8fee85a801a0698e460c68c961aa9f560a88d2501cc60a909403b31488ca1e780a2909818e3e9800600e8a0e2d38d263248c9685a8efa3bc821601c89160568c4201d860a179407705682068f686960b48afa302811901cc8f6063803a3148b4e3498c9685a8efa9098ef20858c8e82f88ca1e780a23e980060ffa33e02c80724858182030828614f9f1a0f54073909818e00e8c522d38d26325a16a3be8ef20858fa63fb8a0e32388ca0288d129249b1e3b9a4420b48af2304835604d803a283818e3148b4e3498c9685a8efa9098ef208580165b0801686f913238f8076360807101dc01655a953a5418162553403b31488ca1e780a2909818e3e9800600e816a94a8916326a5b61e981ca3fb834e040870e31081dd015d13236091ca6368152213403b00e80165b0808a05b823100ec08a31488ca028a4263cd800600ea0be3498c96330a16a58e8eda01d95aa07287a63b6879e0d782320c796620158c2695d898a44c8e3e2e889520e881560aa81021794077598964e263805500ec0a231488ca3e980062c28b5e2ba803a7d58c9658e95aa0d780be067965a91a807502fdd6624d9d9500ecb5e31488ca1e780a29098f360638fa60018d220ae92161798dde064803a3d98fee38981020698e46037882220f403b909a58600d803a85a40a331488ca1e78c5207ea0be34982c2325867e02f80a21bb40bf3e981fa7f18c522328aea3498c9619fa16a82f82b60b08fbe091a42606380060ff8fee0d3945e114850642a92ee6c38e9a8bb821604d811e03188c21029e567379b567889ec236e80bd07ecfa631480060af82ce2d78b4e7d58c9685a867e1e981ca3fb834e040845242a405700595aa575965a598835e95d81fa2888055070c01659341bf3a68e821c341b33448912112815a3808dca06940270099641067c0161de86a22ed81fa01d419722788be585414b0529629009d62e58a9632009962505fc19e65441679389969002c00a91e41130f8817d01dc0160448075034ccee03440e340380e102dcb1e02d415b173870d040c49204040fb33a80f904ece0e16e4113255965d02ccc961ca407764780165924013004807617885fe6a340776a085ea6a7406b594801664b40578418ad9007c056007806a02c9ac5015c076015406b01a82f2007406b0bc8069040cdfe08940f72b78a39038cd127cda169032d49a51c895651d40b309782526ad40770968075015db8a09b805502bc0e28a64093024876a133402785d802648b902a1d34083579801660b40770bc9b8a0929c01019c06659d96362259619019c01663788aa658402b00a963a04e808100ac06600a906a01d402b019906a00a8719020c71a01d802b019800602b963a03c81960208c5203c802a01980ae58ea2ce4be99422c2a56244580530c8850500ac06602b96c2020963a0148cde00180b25518c8698e81221178cf22c281e603c993206b802a03da30609c9baa4389032387921e29984c63208b4902ccc5258e80523378b922dd80663408246309830e02c99267c2993204099422c58a220568e562cb80223e78366059910e42490b2044a116032416706b8165056ca222c5963a06b830e337883e056816744792221049f9a299415b309909220081c22ea41037c28c520018d0a2d1a4a61c88bde7c68996323822a111a6163c285c2056a13a39585d61be85e502cc30e3148cde26a80b2650a2ce64c83ce06b89422ca8166320922229740b303f830e3098b762c7898e02c80223eb8fe63cd8b6a4939212492a06d02ccd023e7836645e8a91014d63a019818e342823233b808203c81b201492b222a88be) (ReplayFast.packedGroup 5 0x884d63df812620f403f0038cee321800e00780724bc8462129804e003804a4bc800a22a8066010805a4d9805600392f211884a60178c3e8b3803e7f1404300392f21188cee30f8b8200180d24b98fb2053804201d827a21780d901dcfb6344821207f8a2e1108cbd019c00e00792f2118890e00195462448a42136404b007800e4bc84621299fc62c28cee00288aa33a8ffe0f9800601c89125518c3603f993281c81062079116447912a2f58bd22f684da04c920e443931202aa6b6274401f04f801d002c0f2240804a63f80060029909012c04a2409076585401f0298902001807641d8066007407b001800d01dc01601d9686005800659d4077346800d01cc1c264940370c38d0633aa25e4ae811244c9026153402f30f8cee4bc846a011874630f8cee7f192f200d82ce01c400f141800e58e802e03c4073043823901bc10e6f8406b0439ec5018c10e792405f04399fd016c10e6cd40570439ac900fcb52079802a00180a604f994264981ee5b08122243808a0238021000c10e34d800100ec016598403734982ba34b402f0438061009c01605098e1007c10e000401b1c6804a58e40130018029002d07263840070068006002818e314867e00486fd006c00a1bd8005004cfa6402900e0714007002a4260638fa6314800600e80123258cf285a801a3d98f6e0868fee1af81da179401b909801a7fd8c523e9801a024801233b803a325a16a04e8c8e0028006344802617986927d2802e129801e348824d00bc6922bc818a10340273148fa63fb801233c800a006809e074817a9098cee3108c960018c9a01b8882924a16a3b68f363898ee615a8e5600b8f022428b6665e803600995ee1fa86e900dc01600d805e0329ebd00dc0160528172065807900bc01233b8cf2002801a02781d2109a4263108c960018c9a01b88820668cc200b9fca243803617e81b900dc6c2035808900bc916061846a00b86c205f8016025808a05d96c100bc84617e8081006c03a0048c9685a8cee314813a33c800a9098006485870e06f818291da27207886920569f4a23da442142801a370858a805401b49e859220f401300e8c520018d26004801a485870e060803600f80f600b403f00d803a001801a1c392160048c523498a7200b403700e8006006870e48581820049f56314800a909818e3e9a5b685a900e17689124038fa696d8d1200d821601580e9006cc523e98fee9098dde0049f563148d2600e800a0638fa60018d12)) (q (ReplayFast.packedGroup 4 0x1801e315802e00681f2344800a33f8aba18b80165b08376117890298e8c867c281224bc98e20098b0a03c8c8e21d8bc21f083e63ff80ae28881ae2dd861201b80fa48b864e89b402f007801600b8072650800e2d1a63a003802a007802e01c8c5e00599422d180060298022002862e201883e051911a9108e527c6a2ce7f1820900bc02a26a8002006802201181ea10e913238780f226a80020118052006401f00a800e001802200e8089004c13e00480a5006c4a6002c02a002804600080f2984871a41d8019002c02e03c802a00c808a00d963a00288760038a0e0338202007807208c833a06d850500bc02e03c803700f81a100bc0f258e802e16c81b900bc03608c839210a802e003403f01e802900dd63a03c800a00d887500bccee814802d002c02a0039ada0018cf202280a6002804600f804203c8f4241c963a009896d011c09a5b04043011823100fc02a20d800e6b6808a00a800600ec80a029401f00e9941002ce6a000c01e58e801e65a8002003800600f87c200288aa0f9801e5519f6200cc00e00180a5000c00e001803e1f0800a22a801e34480723158376117890e4eb8c8604889123238cf202b803264c895601880a60008f42149806a) (ReplayFast.packedGroup 2 0x58022011963a00788fe638401f0218505005c02a0018012659890a149800b58e8003000800a00596c2006a53a44c8e1e01480f1000c00204288f600a400b000890e00a40030038022006802a00b8006029800a01c800202d8045002c02e002801e7c28875007c01a08b8505002c02a))))) (q (ReplayFast.packedGroup 1 0xe00a8006029813e00a800a58e800224497e5002c00e004801a005800a5f9401765a802a) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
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
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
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
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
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
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  intro h16 h28 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31788 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk45.2.2.2.2.1.2,bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨bk109.1.1.1.2.2.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u28 Z1421 28),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z160,(zb 9 5 (by decide)),Z160,Z160⟩,⟨Z985,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z985,Z985⟩,⟨(R u95 Z1614 95),(zp true [28,47,59] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z328,(zb 34 4 (by decide)),Z328,Z328⟩,⟨Z1105,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1883,(zp false [3,39] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z459,(zb 61 0 (by decide)),Z459,Z459⟩,⟨Z1254,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1254,Z1254⟩,⟨Z2047,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,(zu 54 1 [62,38,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 62 0 [63,58,54] (by decide)) 64),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u95 Z753 95),(R (zp true [7,21,37] [] 0 0 (by decide)) u86 86),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1466,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 14 5 (by decide)),Z186,Z186⟩,⟨Z1002,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1002,Z1002⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z352,(zb 41 0 (by decide)),Z352,Z352⟩,⟨Z1155,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),Z1155,Z1155⟩,⟨Z1949,(zp false [17,29] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2662,(zp false [18,23,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1308 28),(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2079,(zp false [3,24,29] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 0 [59,61,41] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1517,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk45.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 20 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1031,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1031,Z1031⟩,⟨Z1781,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z380,(zb 47 0 (by decide)),Z380,Z380⟩,⟨(R u95 Z1185 95),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1981,(zp false [23,29] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1324,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u86 86) u126 126),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 3 4 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R Z931 u86 86),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1539,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1539,Z1539⟩,⟨Z2329,(zp false [9,18,29] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z272,(zb 27 5 (by decide)),Z272,Z272⟩,⟨Z1067,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1067,Z1067⟩,⟨Z1852,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1852,Z1852⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z396,(zb 53 4 (by decide)),Z396,Z396⟩,⟨Z1209,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1209,Z1209⟩,⟨Z2006,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [29,33,53] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z609,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z609,Z609⟩,⟨Z1360,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1360,Z1360⟩,⟨Z2205,(zp false [5,17,20] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z692 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u28 Z1425 28),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2241 107),(zp false [5,24,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z164,(zb 11 5 (by decide)),Z164,Z164⟩,⟨Z990,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨(R u95 Z1618 95),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z335,(zb 35 3 (by decide)),Z335,Z335⟩,⟨Z1109,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z1109,Z1109⟩,⟨Z1887,(zp false [6,29] [40] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z475,(zb 61 5 (by decide)),Z475,Z475⟩,⟨Z1276,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1276,Z1276⟩,⟨Z2051,(zp false [3,17,29] [] 0 0 (by decide)),Z2051,Z2051⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u95 (zu 62 1 [58,54,30] (by decide)) 95),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u95 Z767 95),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1493 95),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk107.2.1.2.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z190,(zb 17 3 (by decide)),Z190,Z190⟩,⟨(R u28 Z1006 28),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1731,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z357,(zb 41 5 (by decide)),Z357,Z357⟩,⟨Z1164,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1959,(zp false [18,20] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2670,(zp false [18,29,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1312,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1312,Z1312⟩,⟨Z2086,(zp false [3,29,51] [] 0 0 (by decide)),Z2086,Z2086⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1522,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1522,Z1522⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 22 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1038,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1807,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1807,Z1807⟩,⟨Z2522,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z384,(m.conC 10 (by decide)),Z384,Z384⟩,⟨(R u95 Z1189 95),(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1986,(zp false [23,53] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨bk113.2.2.2.1.1,(zp false [23,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1338,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1338,Z1338⟩,⟨Z2155,(zp false [5,9,29] [] 0 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 5 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z936,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1545,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1545,Z1545⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 28 5 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1091 u86 86),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1859,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1859,Z1859⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z402,(zb 54 5 (by decide)),Z402,Z402⟩,⟨Z1222,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1222,Z1222⟩,⟨Z2020,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [29,39,54] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u95 Z1397 95),(R (R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u86 86) u120 120) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk43.1.2.2.1.1,(zp false [5,17,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u64 (R u28 (zu 59 0 [63,51,27] (by decide)) 28) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 61 0 [60,63,53] (by decide)) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨(R u28 Z1430 28),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z172,(zb 13 3 (by decide)),Z172,Z172⟩,⟨(R u28 Z994 28),(zp true [11,26,59] [] 0 0 (by decide)),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R u95 Z1622 95) u96 96),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨Z2476,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩⟩,⟨⟨Z343,(zb 37 2 (by decide)),Z343,Z343⟩,⟨Z1113,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),Z1113,Z1113⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2626,(zp false [17,29,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z484,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z484,Z484⟩,⟨Z1286,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1286,Z1286⟩,⟨Z2058,(zp false [3,18,29] [] 0 0 (by decide)),Z2058,Z2058⟩,bk113.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z812,(zp true [7,26,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1497,(zp true [25,41,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.2.1.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z194,(zb 18 1 (by decide)),Z194,Z194⟩,⟨Z1016,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1016,Z1016⟩,⟨Z1755,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z1755,Z1755⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z365,(zb 42 4 (by decide)),Z365,Z365⟩,⟨(R u95 Z1176 95),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1966,(zp false [20,24] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2677 u120 120),(zp false [18,39,53] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1316,(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1316,Z1316⟩,⟨(R Z2096 u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 0 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z904,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z904,Z904⟩,⟨Z1527,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1527,Z1527⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z256,(zb 24 0 (by decide)),Z256,Z256⟩,⟨Z1042,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z388,(zb 51 0 (by decide)),Z388,Z388⟩,⟨Z1193,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨Z1990,(zp false [29,53] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,29,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u28 Z581 28),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1342,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1342,Z1342⟩,⟨Z2176,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 7 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z959,(zp true [11,19,25] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(m.conC 5 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1097,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1869,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1869,Z1869⟩,⟨bk113.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z429,(zb 57 2 (by decide)),Z429,Z429⟩,⟨(R Z1227 u56 56),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2028,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2028,Z2028⟩,⟨Z2807,(zp false [29,53,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u95 Z1404 95),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2225 43),(zp false [5,18,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 61 0 [63,53,29] (by decide)) 64),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u28 Z1434 28),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z181,(zb 14 1 (by decide)),Z181,Z181⟩,⟨(R u28 Z998 28),(zp true [11,28,59] [] 0 0 (by decide)),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2485 u128 128),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z348,(zb 38 2 (by decide)),Z348,Z348⟩,⟨Z1149,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1149,Z1149⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2651 u56 56),(zp false [18,20,23] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z499,Z499⟩,⟨Z1304,(zp true [19,26,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2067,(zp false [3,20,39] [] 0 0 (by decide)),Z2067,Z2067⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u95 Z1504 95),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk45.2.1.1.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 18 5 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1022,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1022,Z1022⟩,⟨Z1775,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1775,Z1775⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 44 2 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1180,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1180,Z1180⟩,⟨Z1973,(zp false [20,51] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u28 Z1320 28),(R (zp true [21,22,25] [] 0 0 (by decide)) u86 86),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2102,(zp false [3,39,54] [] 0 0 (by decide)),Z2102,Z2102⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 2 3 (by decide)),Z88,Z88⟩,⟨Z923,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z923,Z923⟩,⟨Z1532,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1532,Z1532⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z263,(zb 24 4 (by decide)),Z263,Z263⟩,⟨Z1057,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1057,Z1057⟩,⟨Z1841,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z392,(zb 51 5 (by decide)),Z392,Z392⟩,⟨Z1202,(zp true [14,28,59] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1994,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,⟨(R Z2755 u56 56),(zp false [24,29,53] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z596,(R (R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u96 96) u120 120),Z596,Z596⟩,⟨Z1352,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1352,Z1352⟩,⟨Z2201,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,bk107.2.2.2.1.1⟩⟩,⟨⟨⟨Z139,(zb 9 0 (by decide)),Z139,Z139⟩,⟨Z970,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z970,Z970⟩,⟨(R u95 Z1610 95),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z310,(zb 33 2 (by decide)),Z310,Z310⟩,⟨Z1101,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1878,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1878,Z1878⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(m.conC 2 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2041,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u28 Z1417 28),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk45.2.2.1.2.2.2,bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z665 u78 78),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u28 Z1422 28),(zp true [22,47,59] [] 0 0 (by decide)),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z161,(zb 11 0 (by decide)),Z161,Z161⟩,⟨Z986,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z986,Z986⟩,⟨(R u95 Z1615 95),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z330,(zb 35 0 (by decide)),Z330,Z330⟩,⟨Z1106,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1884,(zp false [3,39] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z463,(zb 61 1 (by decide)),Z463,Z463⟩,⟨Z1255,(R (zp true [19,21,37] [] 0 0 (by decide)) u86 86),Z1255,Z1255⟩,⟨Z2048,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z755,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z755,Z755⟩,⟨Z1471,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1471,Z1471⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z187,(zb 17 0 (by decide)),Z187,Z187⟩,⟨(R u28 Z1003 28),(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z353,(zb 41 1 (by decide)),Z353,Z353⟩,⟨Z1158,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1158,Z1158⟩,⟨Z1950,(zp false [17,29] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨Z2663,(zp false [18,24,29] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1309 28),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2080,(zp false [3,24,39] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 57 0 [59,61,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1519,(zp true [26,28,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 20 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1034,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1034,Z1034⟩,⟨Z1782,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z381,(zb 47 1 (by decide)),Z381,Z381⟩,⟨Z1186,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1186,Z1186⟩,⟨Z1982,(zp false [23,29] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1325,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u96 96),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 3 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z932 u86 86),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1540,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1540,Z1540⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z273,(zb 28 0 (by decide)),Z273,Z273⟩,⟨Z1068,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1853,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z397,(zb 53 5 (by decide)),Z397,Z397⟩,⟨Z1212,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1212,Z1212⟩,⟨Z2012,(zp false [3,6,23] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(zp false [29,33,57] [] 0 0 (by decide)),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1362 28),(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2206,(zp false [5,17,23] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u28 (zu 59 0 [58,51,27] (by decide)) 28)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk109.2.2.1.2.2.1,bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z693 u16 16),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1426 28),(zp true [25,26,35] [] 0 0 (by decide)),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2242,(zp false [5,29,33] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z165,(zb 13 0 (by decide)),Z165,Z165⟩,⟨(R u28 Z991 28),(zp true [11,25,59] [] 0 0 (by decide)),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R u95 Z1619 95) u96 96),(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z336,(zb 35 5 (by decide)),Z336,Z336⟩,⟨Z1110,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1888,(zp false [9,20] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z478,(zb 62 0 (by decide)),Z478,Z478⟩,⟨Z1278,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2053,(zp false [3,17,39] [] 0 0 (by decide)),Z2053,Z2053⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z772,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z772,Z772⟩,⟨(R u95 Z1494 95),(zp true [25,37,59] [] 0 0 (by decide)),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z191,(zb 17 4 (by decide)),Z191,Z191⟩,⟨(R u28 Z1007 28),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1742,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,(zb 42 0 (by decide)),Z359,Z359⟩,⟨Z1167,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1962,(zp false [18,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2674,(zp false [18,29,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z512,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z512,Z512⟩,⟨Z1313,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1313,Z1313⟩,⟨Z2088,(zp false [3,29,53] [] 0 0 (by decide)),Z2088,Z2088⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1523,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1523,Z1523⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z244,(zb 23 0 (by decide)),Z244,Z244⟩,⟨(R Z1039 u92 92),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z385,(zb 47 5 (by decide)),Z385,Z385⟩,⟨Z1190,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨Z1987,(zp false [29,51] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u28 Z568 28),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1339,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u86 86) u126 126),Z1339,Z1339⟩,⟨Z2170,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2170,Z2170⟩,bk43.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 6 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z941,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z941,Z941⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨bk45.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z296 u86 86),(zb 29 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1093 u86 86),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1862,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1862,Z1862⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z406,(m.conC 9 (by decide)),Z406,Z406⟩,⟨(R Z1223 u56 56),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2021,(zp false [3,9,29] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(zp false [29,39,57] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u95 Z1398 95),(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk43.2.1.1.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 61 0 [60,57,29] (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z697 u16 16),(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1431 28),(zp true [25,26,59] [] 0 0 (by decide)),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨bk43.2.1.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z175,(zb 13 4 (by decide)),Z175,Z175⟩,⟨Z995,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z995,Z995⟩,⟨(R (R u95 Z1623 95) u96 96),(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨(R Z2482 u128 128),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z344,(zb 37 3 (by decide)),Z344,Z344⟩,⟨Z1114,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1114,Z1114⟩,⟨bk45.1.2.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2628,(zp false [17,29,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z485,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z485,Z485⟩,⟨Z1290,(zp true [19,25,59] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2060,(zp false [3,18,39] [] 0 0 (by decide)),Z2060,Z2060⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z821,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z821,Z821⟩,⟨Z1500,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1500,Z1500⟩,⟨bk45.1.2.2.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 18 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1018,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1756,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z366,(zb 42 5 (by decide)),Z366,Z366⟩,⟨Z1177,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1177,Z1177⟩,⟨Z1967,(zp false [20,29] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2679 u120 120),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1317,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨(R Z2098 u120 120),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z905,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z905,Z905⟩,⟨Z1528,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1528,Z1528⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z258,(zb 24 1 (by decide)),Z258,Z258⟩,⟨Z1044,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1833,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1833,Z1833⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z389,(zb 51 1 (by decide)),Z389,Z389⟩,⟨(R u95 Z1194 95),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1991,(zp false [29,57] [40] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2731,(zp false [23,33,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1343,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u96 96),Z1343,Z1343⟩,⟨Z2177,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,bk107.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 7 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z960,(zp true [11,19,35] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z300,(m.conC 11 (by decide)),Z300,Z300⟩,⟨Z1098,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1873,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1873,Z1873⟩,⟨Z2575,(zp false [17,20,23] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1233,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1233,Z1233⟩,⟨Z2029,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2029,Z2029⟩,⟨(R Z2808 u56 56),(zp false [29,54,57] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 61 0 [57,53,29] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z748 u16 16) u31 31),(zp true [7,19,35] [] 0 0 (by decide)),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u28 Z1435 28),(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z182,(zb 14 2 (by decide)),Z182,Z182⟩,⟨Z999,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨(R u64 Z1640 64),(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2486 u128 128),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z349,(zb 38 3 (by decide)),Z349,Z349⟩,⟨Z1151,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1151,Z1151⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2652,(zp false [18,20,29] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z501,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z501,Z501⟩,⟨Z1305,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1305,Z1305⟩,⟨(R Z2070 u56 56),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2070 u56 56),(R Z2070 u56 56)⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R Z829 u78 78) u96 96),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u95 Z1505 95),(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk45.1.2.2.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1025,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1025,Z1025⟩,⟨Z1778,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 44 4 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1181,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),Z1181,Z1181⟩,⟨Z1975,(zp false [20,53] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u28 Z1321 28),(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u96 96),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 3 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z924,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z924,Z924⟩,⟨Z1533,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1533,Z1533⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z267,(zb 24 5 (by decide)),Z267,Z267⟩,⟨Z1063,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),Z1063,Z1063⟩,⟨Z1849,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z393,(zb 53 0 (by decide)),Z393,Z393⟩,⟨Z1203,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z1995,(zp false [3,5,23] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R Z2756 u56 56),(zp false [24,29,54] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z602,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96) u120 120),Z602,Z602⟩,⟨Z1353,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1353,Z1353⟩,⟨Z2202,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,bk107.2.2.2.2.2.2⟩⟩,⟨⟨⟨Z141,(zb 9 2 (by decide)),Z141,Z141⟩,⟨Z980,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z980,Z980⟩,⟨(R u95 Z1611 95),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z318,(zb 33 3 (by decide)),Z318,Z318⟩,⟨Z1102,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1102,Z1102⟩,⟨Z1879,(zp false [20] [40,46] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 8 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2043,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2043,Z2043⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u28 Z1418 28),(zp true [22,38,59] [] 0 0 (by decide)),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk109.2.2.2.2.2.2,bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z676,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z676,Z676⟩,⟨(R u28 Z1423 28),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z162,(zb 11 1 (by decide)),Z162,Z162⟩,⟨Z988,(zp true [11,25,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u95 Z1616 95),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z331,(zb 35 1 (by decide)),Z331,Z331⟩,⟨Z1107,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1885,(zp false [5,20] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z471,(m.conC 7 (by decide)),Z471,Z471⟩,⟨Z1270,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1270,Z1270⟩,⟨Z2049,(zp false [3,17,18] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u95 (zu 62 1 [60,58,30] (by decide)) 95),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u95 Z756 95),(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R Z1489 u31 31),(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z188,(zb 17 1 (by decide)),Z188,Z188⟩,⟨(R u28 Z1004 28),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z354,(zb 41 2 (by decide)),Z354,Z354⟩,⟨Z1160,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1955,(zp false [17,51] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2668,(zp false [18,29,33] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z509,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z509,Z509⟩,⟨(R u28 Z1310 28),(zp true [19,35,37] [] 0 0 (by decide)),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2082,(zp false [3,29,33] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1520,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1520,Z1520⟩,⟨(R u45 Z2312 45),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1036 u92 92),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1784,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1784,Z1784⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z382,(zb 47 2 (by decide)),Z382,Z382⟩,⟨Z1187,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1187,Z1187⟩,⟨Z1984,(zp false [23,51] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1326,(R (zp true [21,25,35] [] 0 0 (by decide)) u86 86),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨Z113,(zb 5 0 (by decide)),Z113,Z113⟩,⟨Z933,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨Z1541,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1541,Z1541⟩,⟨bk45.2.2.1.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z277,(zb 28 1 (by decide)),Z277,Z277⟩,⟨(R Z1089 u86 86),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1856,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z398,(zb 54 0 (by decide)),Z398,Z398⟩,⟨Z1215,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1215,Z1215⟩,⟨Z2017,(zp false [3,6,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z613,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z613,Z613⟩,⟨(R u28 Z1364 28),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (R u28 (zu 59 0 [57,63,27] (by decide)) 28) 64)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,bk109.2.2.1.2.1,bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z694 u16 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 Z1427 28),(zp true [25,26,37] [] 0 0 (by decide)),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z166,(zb 13 1 (by decide)),Z166,Z166⟩,⟨Z992,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨(R (R u95 Z1620 95) u96 96),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨Z2435,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨Z340,(zb 37 0 (by decide)),Z340,Z340⟩,⟨Z1111,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1889,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z480,(m.conC 6 (by decide)),Z480,Z480⟩,⟨Z1279,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1279,Z1279⟩,⟨Z2054,(zp false [3,17,51] [] 0 0 (by decide)),Z2054,Z2054⟩,(m.sepC 56 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 63 0 [62,61,59] (by decide)) 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,(zp true [7,25,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u95 Z1495 95),(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 17 5 (by decide)),Z192,Z192⟩,⟨Z1008,(zp true [11,35,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1752,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1752,Z1752⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 42 2 (by decide)),Z360,Z360⟩,⟨(R Z1173 u31 31),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1964,(zp false [18,29] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2675 u120 120),(zp false [18,29,54] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1314,(zp true [19,41,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2090,(zp false [3,29,54] [] 0 0 (by decide)),Z2090,Z2090⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 0 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z883,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1525,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1525,Z1525⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z247,(zb 23 1 (by decide)),Z247,Z247⟩,⟨(R Z1040 u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z386,(zb 48 0 (by decide)),Z386,Z386⟩,⟨(R u95 Z1191 95),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z1988,(zp false [29,51] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u28 Z573 28),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1340,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z1340,Z1340⟩,⟨Z2172,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2172,Z2172⟩,bk43.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 6 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z957,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z957,Z957⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 29 1 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1094,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1863,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1863,Z1863⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 57 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R Z1224 u56 56),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2022,(zp false [3,9,39] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2787,(zp false [29,51,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1400,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1400,Z1400⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z724,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z724,Z724⟩,⟨(R u28 Z1432 28),(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 13 5 (by decide)),Z176,Z176⟩,⟨Z996,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z996,Z996⟩,⟨(R u95 Z1624 95),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨Z2483,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩⟩,⟨⟨Z346,(zb 38 0 (by decide)),Z346,Z346⟩,⟨Z1115,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1115,Z1115⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2649 u56 56),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z488,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z488,Z488⟩,⟨Z1301,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Z1301,Z1301⟩,⟨Z2062,(zp false [3,18,51] [] 0 0 (by decide)),Z2062,Z2062⟩,bk113.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1501,(zp true [25,47,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk45.2.1.1.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 18 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1019,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1768,(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u96 96) u120 120) u126 126),Z1768,Z1768⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z369,(zb 44 0 (by decide)),Z369,Z369⟩,⟨Z1178,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1178,Z1178⟩,⟨Z1969,(zp false [20,33] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2680 u120 120),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u28 Z1318 28),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R Z2099 u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 11 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z906,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z906,Z906⟩,⟨Z1529,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1529,Z1529⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 24 2 (by decide)),Z261,Z261⟩,⟨Z1045,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1045,Z1045⟩,⟨Z1837,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z390,(zb 51 2 (by decide)),Z390,Z390⟩,⟨Z1197,(zp true [14,26,59] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1992,(zp false [29,57] [46] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2734,(zp false [24,29,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z592,(R (R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u96 96) u120 120),Z592,Z592⟩,⟨Z1350,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1350,Z1350⟩,⟨Z2178,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 7 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z962,(zp true [11,19,41] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨bk45.2.2.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z308,(zb 33 0 (by decide)),Z308,Z308⟩,⟨Z1099,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1099,Z1099⟩,⟨Z1875,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1875,Z1875⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1248 u86 86) u96 96),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2032,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2032,Z2032⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u28 Z1414 28),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zl 61 0 [60,57,53,45,29] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u28 Z1437 28),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z184,(zb 14 3 (by decide)),Z184,Z184⟩,⟨(R u28 Z1000 28),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z350,(zb 38 5 (by decide)),Z350,Z350⟩,⟨Z1152,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96) u120 120),Z1152,Z1152⟩,⟨Z1939,(zp false [17,20] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2653 u56 56),(zp false [18,23,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z505,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),Z505,Z505⟩,⟨Z1306,(zp true [19,28,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2076,(zp false [3,23,39] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 57 0 [56,61,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1506 95),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 20 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1027,(zp true [11,47,59] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1779,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 44 5 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u95 Z1182 95),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1976,(zp false [20,54] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨bk49.2.2.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u28 Z1322 28),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,54,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 3 1 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z929,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1535,(zp true [26,47,59] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z268,(zb 27 0 (by decide)),Z268,Z268⟩,⟨Z1064,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1064,Z1064⟩,⟨Z1850,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1850,Z1850⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z394,(zb 53 1 (by decide)),Z394,Z394⟩,⟨Z1206,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨Z1996,(zp false [3,5,29] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(zp false [24,29,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z604,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z604,Z604⟩,⟨(R Z1354 u92 92),(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2203,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,bk107.2.2.2.2.2.1⟩⟩,⟨⟨⟨Z148,(zb 9 3 (by decide)),Z148,Z148⟩,⟨Z983,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z983,Z983⟩,⟨(R u95 Z1612 95),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z320,(zb 33 4 (by decide)),Z320,Z320⟩,⟨Z1103,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1880,(zp false [3,20] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.1.1.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1252 u96 96) u120 120),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2044,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u28 Z1419 28),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk45.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,bk109.2.2.2.2.2.1,bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z688,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z688,Z688⟩,⟨(R u28 Z1424 28),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z163,(zb 11 2 (by decide)),Z163,Z163⟩,⟨Z989,(zp true [11,25,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u95 Z1617 95),(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z334,(zb 35 2 (by decide)),Z334,Z334⟩,⟨Z1108,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1886,(zp false [6,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z472,(zb 61 2 (by decide)),Z472,Z472⟩,⟨Z1275,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1275,Z1275⟩,⟨Z2050,(zp false [3,17,23] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u95 (zu 62 1 [60,54,30] (by decide)) 95),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u95 Z758 95),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R Z1490 u31 31),(zp true [25,35,59] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(zb 17 2 (by decide)),Z189,Z189⟩,⟨Z1005,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z356,(zb 41 3 (by decide)),Z356,Z356⟩,⟨Z1161,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1956,(zp false [17,53] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2669,(zp false [18,29,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R Z510 u78 78),(zp true [19,26] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1311 28),(zp true [19,35,59] [] 0 0 (by decide)),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2084,(zp false [3,29,39] [] 0 0 (by decide)),Z2084,Z2084⟩,(zu 57 0 [61,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 0 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1521,(zp true [26,28,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 22 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1037 u92 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u113 Z2521 113),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,(zb 47 3 (by decide)),Z383,Z383⟩,⟨(R u95 Z1188 95),(zp true [14,19,59] [] 0 0 (by decide)),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1985,(zp false [23,53] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.1.1.1,(zp false [23,29,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z559,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1327,(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 5 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z934 u86 86),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1542,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1542,Z1542⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 28 4 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1090 u86 86),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1858,(zp true [41,47,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z399,(m.conC 3 (by decide)),Z399,Z399⟩,⟨Z1218,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨Z2018,(zp false [3,6,39] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(zp false [29,39,53] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1369 28),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u28 (zu 59 0 [57,51,27] (by decide)) 28)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z695 u16 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u28 Z1429 28),(zp true [25,26,41] [] 0 0 (by decide)),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z167,(zb 13 2 (by decide)),Z167,Z167⟩,⟨Z993,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨(R (R u95 Z1621 95) u96 96),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨(R Z2457 u16 16),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z341,(zb 37 1 (by decide)),Z341,Z341⟩,⟨Z1112,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1112,Z1112⟩,⟨Z1890,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z483,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z483,Z483⟩,⟨Z1281,(zp true [19,25,35] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2056,(zp false [3,18,23] [] 0 0 (by decide)),Z2056,Z2056⟩,bk49.2.2.2.1.1⟩⟩,⟨⟨⟨Z35,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),Z35,Z35⟩,⟨Z810,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z810,Z810⟩,⟨(R u95 Z1496 95),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z193,(zb 18 0 (by decide)),Z193,Z193⟩,⟨(R u28 Z1009 28),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1754,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z363,(zb 42 3 (by decide)),Z363,Z363⟩,⟨Z1175,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z1965,(zp false [20,23] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2676 u120 120),(zp false [18,29,57] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1315,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1315,Z1315⟩,⟨Z2093,(zp false [3,29,57] [] 0 0 (by decide)),Z2093,Z2093⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z895,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z895,Z895⟩,⟨Z1526,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1526,Z1526⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z249,(zb 23 2 (by decide)),Z249,Z249⟩,⟨(R Z1041 u92 92),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z387,(zb 48 1 (by decide)),Z387,Z387⟩,⟨(R u95 Z1192 95),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z1989,(zp false [29,53] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u28 Z579 28),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1341,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1341,Z1341⟩,⟨Z2175,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 7 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z958,(zp true [11,14,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 29 2 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1096,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1867,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1867,Z1867⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1226 u56 56),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2025,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,⟨Z2801,(zp false [29,51,54] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z618,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨(R u95 Z1403 95),(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,18,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z746 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1433 28),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z178,(zb 14 0 (by decide)),Z178,Z178⟩,⟨(R u28 Z997 28),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u28 Z1636 28),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2484 u128 128),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z347,(zb 38 1 (by decide)),Z347,Z347⟩,⟨Z1148,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1148,Z1148⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2650 u56 56),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z495,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨Z1302,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1302,Z1302⟩,⟨Z2064,(zp false [3,20,29] [] 0 0 (by decide)),Z2064,Z2064⟩,bk113.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u95 Z1503 95),(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 18 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1021,(zp true [11,41,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1774,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1774,Z1774⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z372,(zb 44 1 (by decide)),Z372,Z372⟩,⟨(R u95 Z1179 95),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1970,(zp false [20,39] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2681,(zp false [20,24,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u28 Z1319 28),(zp true [19,59,62] [] 0 0 (by decide)),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R Z2100 u120 120),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 2 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z907,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),Z907,Z907⟩,⟨Z1531,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1531,Z1531⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z262,(zb 24 3 (by decide)),Z262,Z262⟩,⟨Z1050,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1050,Z1050⟩,⟨Z1840,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1840,Z1840⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z391,(zb 51 4 (by decide)),Z391,Z391⟩,⟨Z1201,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1201,Z1201⟩,⟨Z1993,(zp false [3,5,6] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2754,(zp false [24,29,51] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z593,(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96) u120 120),Z593,Z593⟩,⟨Z1351,(R (R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u96 96) u120 120),Z1351,Z1351⟩,⟨Z2200,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 8 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z967,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z967,Z967⟩,⟨(R u95 Z1609 95),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z309,(zb 33 1 (by decide)),Z309,Z309⟩,⟨Z1100,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1100,Z1100⟩,⟨Z1876,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1876,Z1876⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2034,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2034,Z2034⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u28 Z1416 28),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨bk107.2.1.1.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.sepC 62 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z752,(R (zp true [7,21,25] [] 0 0 (by decide)) u86 86),Z752,Z752⟩,⟨(R u28 Z1439 28),(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z185,(zb 14 4 (by decide)),Z185,Z185⟩,⟨Z1001,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1001,Z1001⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z351,(zb 39 2 (by decide)),Z351,Z351⟩,⟨Z1154,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1154,Z1154⟩,⟨Z1943,(zp false [17,23] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R Z2654 u56 56),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1307,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1307,Z1307⟩,⟨Z2077,(zp false [3,23,51] [] 0 0 (by decide)),Z2077,Z2077⟩,(zu 57 0 [56,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1507 95),(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 20 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1028,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1028,Z1028⟩,⟨Z1780,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1780,Z1780⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 4 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u95 Z1183 95),(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1979,(zp false [20,57] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u28 Z1323 28),(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 3 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z930 u86 86),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1538,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1538,Z1538⟩,⟨(R u109 Z2328 109),(zp false [9,17,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z270,(zb 27 3 (by decide)),Z270,Z270⟩,⟨Z1065,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),Z1065,Z1065⟩,⟨Z1851,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1851,Z1851⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z395,(zb 53 2 (by decide)),Z395,Z395⟩,⟨Z1207,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨Z2000,(zp false [3,5,39] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨Z2759,(zp false [29,33,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z606,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z606,Z606⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2204,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z159,(zb 9 4 (by decide)),Z159,Z159⟩,⟨Z984,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z984,Z984⟩,⟨(R u95 Z1613 95),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z323,(zb 33 5 (by decide)),Z323,Z323⟩,⟨Z1104,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1882,(zp false [3,29] [40] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z455,(m.conC 1 (by decide)),Z455,Z455⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2046,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u28 Z1420 28),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk107.1.2.2.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.1.1⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
