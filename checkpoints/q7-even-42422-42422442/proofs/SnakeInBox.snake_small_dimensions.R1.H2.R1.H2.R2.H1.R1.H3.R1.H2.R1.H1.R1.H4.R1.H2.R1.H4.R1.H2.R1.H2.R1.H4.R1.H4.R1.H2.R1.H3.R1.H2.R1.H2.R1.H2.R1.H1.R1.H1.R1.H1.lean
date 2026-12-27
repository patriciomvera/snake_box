import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 8707664920497642422284) (lf 57349)) (node (lf 88255274414891845003001860) (lf 12483584058) (lf 8707746001783609655338) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 86864908582942) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 7600977402648716738632) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3227973) (lf 6125057704176870785044) (lf 110511187435657)) (node (lf 103915460059301) (lf 79168327188496) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 100059182383144) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 846751502306869256) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898505) (lf 3219847) (lf 127554758180906) (lf 44531361898505)) (node (lf 32439284441139) (lf 7379409281792660979736) (lf 32439284441139) (lf 32439284441139)) (node (lf 132506252353743) (lf 819749693805723692) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 5460875831733246869512) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 8560090981101837107236) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 109955994943516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 918834384642424884) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 8781496930589865377800) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3522845) (lf 7010429358823966933006) (lf 1597587)) (node (lf 26940786663461) (lf 1117005968225271886) (lf 9002857881465015205936) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 819741997224280094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 136352864600136) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3440975) (lf 6936741465019331723284) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 900799095143514128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 131948911951912) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 13959323728) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559503) (lf 918841536031588368) (lf 104466221613116) (lf 114910844559503)) (node (lf 33538661720085) (lf 94568200896536) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906933904) (lf 113261241024556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194641) (lf 6936642379230459625480) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876937) (lf 1335336) (lf 9003074047650059616292) (lf 10268876937)) (node (lf 34638576082975) (lf 123151745138716) (lf 34638576082975) (lf 34638576082975)) (node (lf 761883) (lf 1117005965339246644) (lf 761883) (lf 761883)) (node (lf 16712016089) (lf 81373255860236) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 6936741461720796839950) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 1144037463741677664) (lf 8781505966376422457404) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 9150404802561591132190) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 139651667968076) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3391835) (lf 9002857866071852417044) (lf 112711552835717)) (node (lf 25841409253391) (lf 8264979093723850162192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 1144016568389681192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148748914294828) (lf 1004406082137194534) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 130855843250256) (lf 10403094675)) (node (lf 16577388723) (lf 100065759117336) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 1080963973643681838) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 6272631650169745866760) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537050976269) (lf 136350381572142) (lf 8781451911086266007590) (lf 33537050976269)) (node (lf 140200551866527) (lf 1080963973643681820) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 9150503894947532996662) (lf 2056403) (lf 2056403)) (node (lf 140204578824383) (lf 107761535320076) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 8560226076996030562318) (lf 11208351879)) (node (lf 33538124898317) (lf 900799095143366672) (lf 8781713142954398154832) (lf 33538124898317)) (node (lf 42336231399437) (lf 113260301500446) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 131955623329876) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3178861) (lf 134151425392676) (lf 87420906365067)) (node (lf 62125695688745) (lf 8855446040869469945872) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388905489) (lf 1008922871206674472) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856700463) (lf 950367286131720252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 123156241842204) (lf 7010528450110397169700) (lf 117108257235077)) (node (lf 34638576115755) (lf 113259898847256) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 1008922871206674478) (lf 1728711) (lf 1728711)) (node (lf 66528305913909) (lf 7674611221371986198536) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 999903581552459926) (lf 1597492) (lf 7231916403891613597738) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 13690830876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160135106764) (lf 7527172404258653405242) (lf 123160135106764) (lf 123160135106764)) (node (lf 3227907) (lf 6494001588452941152268) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8560136003903971360780) (lf 1138821)) (node (lf 1026915284114751620) (lf 927851487487967304) (lf 9003074050948594499626) (lf 1026915284114751620)) (node (lf 13490512007) (lf 927828389891735582) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 7822347338732888768584) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3408201) (lf 6936714443421567451156) (lf 900803497552822404)) (node (lf 130304812884139) (lf 954842291477217296) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510062301325) (lf 113254932529192) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899593) (lf 936823495659749384) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398541) (lf 3408255) (lf 97868346441776) (lf 44533509398541)) (node (lf 133603213598867) (lf 837753097467265048) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579145) (lf 1008900880973856812) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 6272532570977943535624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 13087522846) (lf 7231970443788607258660) (lf 12282159239)) (node (lf 33539064504365) (lf 136347495235612) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272277) (lf 1080966172666970164) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 8560172030501967134728) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 93468018163726) (lf 1409359877)) (node (lf 57727649128487) (lf 14227767331) (lf 8560226095687728234544) (lf 57727649128487)) (node (lf 114912455614601) (lf 819741997224329246) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 8855365009061525962828) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559941) (lf 3375445) (lf 6936768486617095995412) (lf 15944059559941)) (node (lf 8707709976289488437388) (lf 1080943082922688528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 954863182198259752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 950356289404665892) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 1144021517400522768) (lf 129754989428796) (lf 114910844559497)) (node (lf 11363464594523139899412) (lf 900803493190025240) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728707) (lf 136350985551916) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 91268592222216) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 878304193461829676) (lf 7010528451209908797478) (lf 1269787)) (node (lf 69823216672815) (lf 139646432821276) (lf 69823216672815) (lf 69823216672815)) (node (lf 614427) (lf 1117015860944044084) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 6936642381429482881036) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 7674638246268285353998) (lf 13221666949)) (node (lf 1053944578930204834) (lf 16643981347) (lf 8781532987974186729532) (lf 1053944578930204834)) (node (lf 1663051) (lf 7822257243650597011486) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 8855446074954330406990) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 3318163) (lf 9003056024455457079316) (lf 918828891648401546)) (node (lf 61026049810447) (lf 9150485859658302554128) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 1008916274136809512) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 1071979318270083114) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 6272640672762163413028) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 7600896311467144855576) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 918836583665713198) (lf 974937) (lf 974937)) (node (lf 1085497268139327664) (lf 8707601867903835865096) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478164998020038606860) (lf 100066497314868) (lf 8560136018197622521894) (lf 10478164998020038606860)) (node (lf 12819341489) (lf 918836583665713180) (lf 12819341489) (lf 12819341489)) (node (lf 2056347) (lf 9150512902146787754038) (lf 2056347) (lf 2056347)) (node (lf 1148555359906676926) (lf 130851279847436) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 91269397528596) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 1080943082922541072) (lf 9003083094431732973676) (lf 26941055082509)) (node (lf 51132458639373) (lf 116558836432926) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 9150666047623862812768) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 3342701) (lf 103365233573926) (lf 113810124972175)) (node (lf 62125695672337) (lf 131951059927056) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 1080987063388209192) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567638062) (lf 1062972120223285308) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954846693886673028) (lf 1335324) (lf 8781415881189735350308) (lf 954846693886673028)) (node (lf 103916399648939) (lf 131951596797976) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 1144030862041055278) (lf 2023647) (lf 2023647)) (node (lf 1117027414004498644) (lf 7231916385199915925512) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 303139) (lf 1008913531129298998) (lf 9002803834970951778346) (lf 303139)) (node (lf 125907840344261) (lf 13825064988) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 112162668904506) (lf 778271) (lf 778271)) (node (lf 3318163) (lf 6936741460621285212172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 8707718963693170966540) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 1144024269602144328) (lf 8707664940288851722288) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 1116979577059868702) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 8855392028460266979400) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3342667) (lf 9002749779680795328532) (lf 5033271307)) (node (lf 130304007577765) (lf 9664004112) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 376872) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 1004396184921784334) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389090457605750796) (lf 3244417) (lf 127555160834096) (lf 10035389090457605750796)) (node (lf 1089973376418857106) (lf 1080947480969150488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178579089) (lf 7600896322462261133356) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211049) (lf 7010402333927667777544) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573011789929414664) (lf 107214866432040) (lf 8781496945983028166692) (lf 10330573011789929414664)) (node (lf 11658617006051033448476) (lf 1144008871808172060) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101272265) (lf 1080973869248479284) (lf 15101272265) (lf 15101272265)) (node (lf 8121147497) (lf 9002947931467330224136) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 129751902421006) (lf 4630618117)) (node (lf 57727112224777) (lf 1144030866671910996) (lf 8781713125362212110384) (lf 57727112224777)) (node (lf 128107668906181) (lf 927828389891833886) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 116561923440716) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3490133) (lf 9002803822876323872788) (lf 42334217805837)) (node (lf 61026184060971) (lf 918813493921480720) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644899552838074382) (lf 1144014369366392872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1004406082002976804) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256140) (lf 107212584632344) (lf 127556100358206) (lf 936845489248256140)) (node (lf 34638307680295) (lf 10200924184) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 116553870114862) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 104462731952136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579283) (lf 10939170862) (lf 7674638259462424887334) (lf 10671579283)) (node (lf 12819325111) (lf 113254932578332) (lf 12819325111) (lf 12819325111)) (node (lf 1810643) (lf 16643981364) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 7674692289463813898254) (lf 1006706695)) (node (lf 1417261) (lf 684626310076760080) (lf 8707908141265799938108) (lf 1417261)) (node (lf 13893214411) (lf 9371783745845017919518) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 131955220676686) (lf 1892455) (lf 1892455))) (node (node (lf 43431850270731) (lf 3473761) (lf 97867541135396) (lf 43431850270731)) (node (lf 61027123585039) (lf 8855355968876922372112) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 954875276826345512) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 1044957720908464176) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46731190542357) (lf 10939170844) (lf 7674593222366639472676) (lf 46731190542357)) (node (lf 2039991) (lf 7822320290746845429784) (lf 2039991) (lf 2039991)) (node (lf 581655) (lf 1117002666804314158) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 6936723444023752441864) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960965571011592206) (lf 116561319460916) (lf 8781505954281794551846) (lf 10551960965571011592206)) (node (lf 565315) (lf 1144016568389681180) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 9371900852629469298742) (lf 6510321741) (lf 6510321741)) (node (lf 8523817057) (lf 6493992581253686394892) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 103364025614356) (lf 40134926016521)) (node (lf 59926672416781) (lf 711647908646338576) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 123155906297886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642281) (lf 139653010145376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764490) (lf 3342703) (lf 129753513033766) (lf 927828394321764490)) (node (lf 11216124826914795126800) (lf 83565568294936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 1117024657037197352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735783) (lf 1099000917242314812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 89620801290270) (lf 7010555471708161441828) (lf 2080579607)) (node (lf 105015911276715) (lf 86864103194652) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 1144037459110920238) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 6936777487219280986120) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 7010609518202224869418) (lf 1351843)) (node (lf 125908377247941) (lf 1117015860944044060) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 116560715481146) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 9002776796880513089548) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8707908114877520871436) (lf 1204363)) (node (lf 126456052375714) (lf 13691543628) (lf 7674692308155511570480) (lf 126456052375714)) (node (lf 57729259970569) (lf 7527046288075924013086) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 123158724870216) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3457357) (lf 7010510426915794632724) (lf 10403029131)) (node (lf 130304812884133) (lf 7600833256674315042832) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 112155286732840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 950362885400789012) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 107212047712272) (lf 103366038880306) (lf 97316511015053)) (node (lf 64325524299827) (lf 774702702281457688) (lf 64325524299827) (lf 64325524299827)) (node (lf 132506252353681) (lf 102266124582956) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210993) (lf 8707502788712033533960) (lf 7584210993) (lf 7584210993))) (node (node (lf 1261056275853246472) (lf 123158389325864) (lf 8707908128071660404772) (lf 1261056275853246472)) (node (lf 1564735) (lf 109955994992668) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1117004865827602484) (lf 14564270233) (lf 14564270233)) (node (lf 16712130793) (lf 78074720927756) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 6493992582353198022670) (lf 9463472261)) (node (lf 32438747504683) (lf 1117015860944044099) (lf 9002857882564526833714) (lf 32438747504683)) (node (lf 128107132035209) (lf 1144001175226843166) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 131955086458956) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3424599) (lf 7231970434992514236436) (lf 112709673787531)) (node (lf 34637904994319) (lf 7527091316375616405520) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 1008908577555300392) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 1062972118612672548) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 900827138058944536) (lf 127556503011396) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1080947480969248792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 426030) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 129751499767816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 112163272884270) (lf 7010564480006927826982) (lf 12550627467)) (node (lf 17114325175) (lf 426012) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 102266795671606) (lf 1827019) (lf 1827019)) (node (lf 8523735103) (lf 96766418878476) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 9002866869972572291086) (lf 10134560903)) (node (lf 59926672416811) (lf 9150269686876188377104) (lf 9003083068043453907004) (lf 59926672416811)) (node (lf 13893197963) (lf 8265060166213724373022) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 9150593983432754987092) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 3309923) (lf 114360215797796) (lf 43433863553039)) (node (lf 26941189365801) (lf 9150512881256066826256) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412305) (lf 1144026463994478632) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080994217999302828) (lf 1098994319367241776) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 83418980732527781374738436) (lf 109964249595932) (lf 9002758795676143108132) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 8855355973274968883224) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 954876376337989678) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 8781397851398063046664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 136350381572148) (lf 9003056034351061729318) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1144024264971190300) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 9371954895824997842998) (lf 6241755165) (lf 6241755165)) (node (lf 211114286514272) (lf 8560027917512914272268) (lf 211114286514272) (lf 211114286514272)))) (node (node (node (lf 110511187370119) (lf 3350935) (lf 127553281785876) (lf 110511187370119)) (node (lf 59927477723149) (lf 6862900443329807499280) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323595) (lf 139648580960286) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 950349690455752712) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9346855575561) (lf 3252619) (lf 103365502009386) (lf 9346855575561)) (node (lf 16174686381) (lf 10200776728) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 1144050653250650152) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452495) (lf 6493884492663606050824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 8707655926492527198244) (lf 3691241495)) (node (lf 138001260109995) (lf 1080950779503951900) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 16643981358) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 7231970428395444469768) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 1008908582051905594) (lf 8707709972986590625834) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144046255204073500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 9371954898024021098554) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244301) (lf 7231916387398939181068) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 7010609501709550452748) (lf 90119)) (node (lf 125905692565637) (lf 13087752250) (lf 8707800044979138199594) (lf 125905692565637)) (node (lf 6912860231) (lf 819741997224230942) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 8265060189303468556360) (lf 876647) (lf 876647))) (node (node (lf 684626317392527492) (lf 3293509) (lf 6272631656766815633428) (lf 684626317392527492)) (node (lf 95119232770189) (lf 819734300642836496) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 102258474074152) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 950362884595482632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44533509398543) (lf 3416479) (lf 129753781469226) (lf 44533509398543)) (node (lf 32439150206995) (lf 9150296712871999160344) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709085573265) (lf 837764092583641132) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788341966) (lf 78074452492296) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 8707664933691781955620) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 113254932480028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 1116992771199516724) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 9002857859474782650376) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 9002677718788222386190) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 13825761358) (lf 8781505959779352690736) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 837756396002197534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 9372062992111659581512) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3457359) (lf 8707628896098669903892) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 918813493921431568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 136347495333928) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 15839518828) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 954870333050617872) (lf 107764756545596) (lf 97316510998665)) (node (lf 64325524299813) (lf 83566373748760) (lf 64325524299813) (lf 64325524299813)) (node (lf 8855446076609772716176) (lf 116559775957036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194609) (lf 7674512142180183867400) (lf 7584194609) (lf 7584194609))) (node (node (lf 14563877013) (lf 1597480) (lf 6494019617145101828134) (lf 14563877013)) (node (lf 69823216705583) (lf 131948911902748) (lf 69823216705583) (lf 69823216705583)) (node (lf 680011) (lf 13825065012) (lf 680011) (lf 680011)) (node (lf 1121531563521933528) (lf 6051198665889813790732) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 8707628892800135020558) (lf 11074117765)) (node (lf 102815948431499) (lf 16107724912) (lf 7674728343549600366652) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 100066161770526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 8855392031758801862734) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 3440987) (lf 7674728321559367811092) (lf 774698310208405636)) (node (lf 61026049810471) (lf 102264245534736) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 918844280247222312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 1044926379995062310) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 1080971123154092056) (lf 130857453863016) (lf 12013707411)) (node (lf 12819292327) (lf 9371765728147973521432) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 12214255662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 6493992579054663139336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478020865789331144716) (lf 1335342) (lf 7010609516003201613862) (lf 10478020865789331144716)) (node (lf 140200551833759) (lf 12214255644) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 112162400469046) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 114358605185036) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8781587005880947834894) (lf 13355835527)) (node (lf 59927477723179) (lf 918813493921284112) (lf 8781713156148537688168) (lf 59927477723179)) (node (lf 59928820162629) (lf 8265096195010743402526) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9372026969911710318676) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431691) (lf 3195245) (lf 93469628776486) (lf 113809185431691)) (node (lf 62125695688721) (lf 123154966773776) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1080980466318344232) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 1044951124644003900) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83572884127876) (lf 123158389325852) (lf 7674611236765148987428) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 116558433779736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 1080980466318344238) (lf 2023635) (lf 2023635)) (node (lf 13724904574675183108148) (lf 8707628889501600137224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459918) (lf 139651063988276) (lf 7674638261661448142890) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 1144026463994478620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 8855337977568157040698) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 6936723446222775697420) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 8707709956493916209164) (lf 1204357)) (node (lf 125355399856260) (lf 954873085252239432) (lf 6936777509209513541680) (lf 125355399856260)) (node (lf 15503843527) (lf 954849988058611742) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 8265069196502723313736) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609030) (lf 3424585) (lf 7010501419716539875348) (lf 900803498022609030)) (node (lf 130303739125901) (lf 1008885487810969616) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 123151745138728) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 1044951121154342920) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44533509398537) (lf 3441023) (lf 103365904662576) (lf 44533509398537)) (node (lf 837769598262853778) (lf 900803493189976088) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 11543150636) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211053) (lf 6493893499862860808200) (lf 7584211053) (lf 7584211053))) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 7674692301558441803812) (lf 6715326495144419672198)) (node (lf 33539064504349) (lf 327708) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368585) (lf 12482723892) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 8560226073697495678984) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 96766553096206) (lf 2483101701)) (node (lf 57727112241161) (lf 14228414548) (lf 8707908134668730171440) (lf 57727112241161)) (node (lf 128106595147913) (lf 837756396002246686) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 113263388508236) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3391829) (lf 7231916391796985692180) (lf 24740957921293)) (node (lf 26941189349415) (lf 1116971880478523408) (lf 26941189349415) (lf 26941189349415)) (node (lf 100948774286038799349235726) (lf 1008906378532012072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1004399484933111844) (lf 16846282987) (lf 16846282987))) (node (node (lf 792713258540826760) (lf 107212584484888) (lf 130854501072956) (lf 792713258540826760)) (node (lf 11363716799950764785684) (lf 918817891967942680) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1990867) (lf 139649520484396) (lf 1990867) (lf 1990867)) (node (lf 111225344864161882050265136) (lf 93467615510536) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2080612379) (lf 1080971124496269356) (lf 6567833615037838524454) (lf 2080612379)) (node (lf 69823216672799) (lf 100059182432284) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 15033172020) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 7010429357724455305228) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 6936777490517815869454) (lf 13221798021)) (node (lf 1053936882281627786) (lf 16643981379) (lf 8560226102284798001212) (lf 1053936882281627786)) (node (lf 5302231115) (lf 8855274911780210950174) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 9150593980134220103758) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3375457) (lf 91270471270436) (lf 918828891447050372)) (node (lf 34637770711055) (lf 109960827043856) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1117002666804314152) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 950362887279837232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 107212987154460) (lf 6494001601647080685604) (lf 1220629)) (node (lf 105015642841239) (lf 7822257240352062128152) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 954865381221548078) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 8781388844198808289288) (lf 8255348851) (lf 8255348851))) (node (node (lf 85837127663780156267462668) (lf 107214597963828) (lf 8707709970787567370278) (lf 85837127663780156267462668)) (node (lf 1564849) (lf 1008908577555300380) (lf 1564849) (lf 1564849)) (node (lf 9224371956932425629850) (lf 113261912113206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148553160883421374) (lf 134149814779916) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1122313) (lf 3359035) (lf 93468420816916) (lf 1122313)) (node (lf 59926672416805) (lf 1116971880478375952) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9371900839435329765406) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 131956428636256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 3162479) (lf 104464745218086) (lf 711647915559436422)) (node (lf 62125695639569) (lf 9372026932528314974224) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750363153) (lf 1117015860944044072) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332299202606) (lf 1071972722408276028) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 116558232961156) (lf 1597468) (lf 9002776810074652622884) (lf 116558232961156)) (node (lf 138001394393267) (lf 136349643374616) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 1080987063388209198) (lf 2023623) (lf 2023623)) (node (lf 136355885498596) (lf 7674638242969750470664) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 319523) (lf 1116992774085738550) (lf 6936777505910978658346) (lf 319523)) (node (lf 112713432342661) (lf 1144027563506122780) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 113262180548666) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 7010528436916257636364) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8560172032700990390284) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 927853686511222860) (lf 9002812845468741419056) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 10603528222) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 116561655005256) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3375437) (lf 6494001592850987663380) (lf 2885804043)) (node (lf 103915728511117) (lf 1143993478645350416) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 139646432821288) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117020816129425608) (lf 1004399483456716814) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389090457605750792) (lf 3277185) (lf 129754184122416) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 1116976278524985368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 7822257251347178405932) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 7231763262812585050120) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853262868) (lf 109964249595944) (lf 9002857874867945439268) (lf 1261056275853262868)) (node (lf 1423171020843745308) (lf 3490037788) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 16711950553) (lf 1117002666804314164) (lf 16711950553) (lf 16711950553)) (node (lf 8121131113) (lf 8707908112678497615880) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 130851414065166) (lf 2483200005)) (node (lf 57727649128457) (lf 1080987068958376032) (lf 9003074054247129382960) (lf 57727649128457)) (node (lf 128106595131529) (lf 954849988058710046) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 6936777493816350752788) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 1008885487811067920) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 900822184887795752) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1044951123033391140) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256136) (lf 107212584681496) (lf 129755123646526) (lf 936845489248256136)) (node (lf 11437260579116744491030) (lf 1143997876691910680) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 123151745187886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 107761266884616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 13086654510) (lf 8560081975002093977638) (lf 10671579275)) (node (lf 12819325087) (lf 123151745187868) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 17046683700) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 90169349013516) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8560136005003482988558) (lf 2617319431)) (node (lf 26941055131685) (lf 684626311284719632) (lf 8781695117560772362300) (lf 26941055131685)) (node (lf 15772262603) (lf 8855337962174994251806) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 136353267253326) (lf 7449944167) (lf 7449944167))) (node (node (lf 43431850270727) (lf 3490145) (lf 103365099356196) (lf 43431850270727)) (node (lf 91277957943850287122169894) (lf 9150503874056812068880) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 1008918473160097832) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855504637150434525356) (lf 1062965522348212272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 100066497314844) (lf 8560036937906308562980) (lf 46732801155093)) (node (lf 16711606425) (lf 9150485864056349065240) (lf 16711606425) (lf 16711606425)) (node (lf 974871) (lf 13422362670) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 7010510420318724866056) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 123156241842228) (lf 9002866883166711824422) (lf 10551960982613777399830)) (node (lf 1614019) (lf 1080973869248479260) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 8855446061760190873654) (lf 6510321693) (lf 6510321693)) (node (lf 8523751521) (lf 6567779557548658819084) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 104463537258516) (lf 40134926082057)) (node (lf 33538124849165) (lf 6346391609265000529936) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 9150666011339979096094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129453998121) (lf 136355548954736) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764486) (lf 3441009) (lf 130853024677926) (lf 927828394321764486)) (node (lf 11216124826914795094032) (lf 83565970948120) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858317001) (lf 16107044904) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 5239505895649074839560) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 107212987334686) (lf 7231916400593078714404) (lf 3691192343)) (node (lf 105015911211163) (lf 86864505847836) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1117024657037197358) (lf 1777753) (lf 1777753)) (node (lf 136355885383892) (lf 7674647250169005228040) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1368227) (lf 900827140340645946) (lf 7231970447087142141994) (lf 1368227)) (node (lf 117111747289221) (lf 15033171996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 8855446063959214129210) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 6567833600744187363340) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 8781713105571002810380) (lf 1335435)) (node (lf 126455045701766) (lf 13691805772) (lf 8560136023695180660784) (lf 126455045701766)) (node (lf 57729796874249) (lf 9150359766565317345310) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 9150666034429723279432) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3539277) (lf 8560036929110215540756) (lf 11476770955)) (node (lf 130303739076749) (lf 94567664025616) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 113254932578344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 14966620196) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 107212047761424) (lf 104465550524466) (lf 114908697059469)) (node (lf 29140480991253) (lf 6862963498122637312024) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 8855337969871575646252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194665) (lf 8781289765007005958152) (lf 7584194665) (lf 7584194665))) (node (node (lf 84122774184073) (lf 131952334995496) (lf 8781695104366632828964) (lf 84122774184073)) (node (lf 34638576148527) (lf 112155286683676) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711884953) (lf 13690830900) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238745) (lf 6051171644292049518604) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 6936714440123032567822) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 15033720928) (lf 7674701321951836094524) (lf 90067113590792198824411146)) (node (lf 128107668906121) (lf 6863008537417445982238) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 9372026965513663807564) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3473751) (lf 8560136008302017871892) (lf 95117487743109)) (node (lf 61027123601455) (lf 8264961079325340647440) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 1080966172666970152) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 1099000915631702052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1812111379) (lf 918841536568459288) (lf 129755526299716) (lf 1812111379)) (node (lf 12819292339) (lf 1116976278525083672) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 139646432870446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 130851011411976) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 837756402512576650) (lf 123156241842222) (lf 7674647266661679644710) (lf 837756402512576650)) (node (lf 17114325151) (lf 139646432870428) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 7527172402059630149686) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 97865930522636) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 7674728318260832927758) (lf 11208302727)) (node (lf 33538124898341) (lf 83572547584016) (lf 8781532989073698357310) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 9150503881753393463326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 123159530176596) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 3211625) (lf 127554355527716) (lf 43432789794827)) (node (lf 26941189365777) (lf 113259361976336) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434513) (lf 954876376337989672) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1004406082942500914) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 112163272884252) (lf 6494019616045590200356) (lf 83418980840616371454885892)) (node (lf 34638710399027) (lf 9150503878454858579992) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 1008919572671741998) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 6494019600652427411464) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 136352529055796) (lf 6567833617236861780010) (lf 105014032031887)) (node (lf 46734412161093) (lf 1008918473160097820) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 131953610063926) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8707601870102859120652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432581) (lf 3547567) (lf 129752305074196) (lf 84122371432581)) (node (lf 97318390292645) (lf 9150296708473952649232) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 918828887084204072) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 1004392885984198664) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 26939175854093) (lf 3408249) (lf 104465013653546) (lf 26939175854093)) (node (lf 132503030833297) (lf 1143997876691763224) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 17046683688) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 6936606350433440595976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 8781442902787499622436) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 10603446300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 1144050653250650158) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 7674692286165279014920) (lf 8523800631) (lf 8523800631))) (node (node (lf 29140078370853) (lf 1008913531397734458) (lf 8781496949281563050026) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 16643981340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 131953878499386) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293453) (lf 8560081960708442816524) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 7231970430594467725324) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1144021520219095098) (lf 8781695107665167712298) (lf 94569074278532)) (node (lf 13893181639) (lf 837756396002148382) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 8855355999663247949896) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 6493992585651732906004) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 900799095143464976) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 109955994992680) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 1004406080123928584) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175837705) (lf 3359103) (lf 130853293113386) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 86871619387416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595473) (lf 900814488306352172) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144045712696983758) (lf 6051171642093026263048) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 1116982328389730334) (lf 9002812838871671652388) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 123151745089564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 12214255668) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 7674701293364533772296) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3408159) (lf 90169483231246) (lf 1089541)) (node (lf 57727112241189) (lf 13826023502) (lf 8560172052492199690288) (lf 57727112241189)) (node (lf 128106595147973) (lf 1116979577059917854) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 139651399532616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3539279) (lf 9002776801278559600660) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 927820693310390288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806735) (lf 426024) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 15972810835) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 10939924496) (lf 114361826410556) (lf 114908697043081)) (node (lf 64325524299797) (lf 819738698689396760) (lf 64325524299797) (lf 64325524299797)) (node (lf 696403) (lf 123156845821996) (lf 696403) (lf 696403)) (node (lf 7584161873) (lf 9002677715489687502856) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877001) (lf 139651063988264) (lf 6567806593440074252326) (lf 14563877001)) (node (lf 69823216705567) (lf 136347495284764) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007699) (lf 1144027563506122804) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 6936768483318561112078) (lf 13221601413)) (node (lf 129205167038635) (lf 1144046257687216240) (lf 8560172059089269456956) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 7379535385880762466334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 116562057658446) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 3473755) (lf 8560172037099036901396) (lf 918813498284261508)) (node (lf 34637770743823) (lf 7527172381168909221904) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 927851479636181032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 1044957720237375526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 10939990040) (lf 134155988795496) (lf 12013723795)) (node (lf 12282290327) (lf 7379535382582227583000) (lf 12282290327) (lf 12282290327)) (node (lf 729171) (lf 1144014369366392878) (lf 729171) (lf 729171)) (node (lf 1085498367919390896) (lf 6936714436824497684488) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164980977407000588) (lf 1597486) (lf 7231970444888118886438) (lf 10478164980977407000588)) (node (lf 1144019321196298398) (lf 1144014369366392860) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056395) (lf 7822347328837284118582) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678942) (lf 127552744914956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 8781695092272004923406) (lf 11208417415)) (node (lf 59926403964941) (lf 927820693310242832) (lf 9003074085033454960744) (lf 59926403964941)) (node (lf 44535388872717) (lf 8855392005370522796062) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 136353669906516) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3244397) (lf 96768163708966) (lf 87420906365063)) (node (lf 26941055115281) (lf 9371954874934276915216) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 14227767336) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834670) (lf 1044957721713770556) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954846693886673028) (lf 131954482479132) (lf 8560054952304818077732) (lf 954846693886673028)) (node (lf 94905178124558541550600218) (lf 123155503644696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 1117009263874179118) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 6936768480020026228744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 999903581552427150) (lf 918841538581725238) (lf 8560081977201117233194) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 1080977167783411740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 109963645616186) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 8560036924712169029644) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 8781496932788888633356) (lf 1335429)) (node (lf 1026915284114751620) (lf 1008916280780783688) (lf 7010564485504485965872) (lf 1026915284114751620)) (node (lf 13893165191) (lf 1008893184392364062) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 8855365006862502707272) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609028) (lf 3457353) (lf 8560027921910960783380) (lf 900803498022609028)) (node (lf 103915728511141) (lf 1080943082922639376) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 131948911902760) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 1044957718224109576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035244958226898321416) (lf 3473791) (lf 104465416306736) (lf 10035244958226898321416)) (node (lf 1089973376620322978) (lf 918817891967893528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353741) (lf 8264961094718503436332) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 6567680476157833232392) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 10939170856) (lf 8560136017098110894116) (lf 1253401)) (node (lf 33539064438813) (lf 139646432772124) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711885013) (lf 918844280247222324) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 8707800026287440527368) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 103363622961166) (lf 4630585349)) (node (lf 26940786647049) (lf 14227767363) (lf 8781695110963702595632) (lf 26940786647049)) (node (lf 128107132035269) (lf 900806791724957726) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 8265096220299510841420) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3424597) (lf 8560081965106489327636) (lf 42333143965709)) (node (lf 34637904994347) (lf 9664053264) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465358) (lf 1116992771199516712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1004400584444756004) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 878288798956634136) (lf 134153036005436) (lf 936828446616682632)) (node (lf 11363716799950764670996) (lf 1008889885857529880) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728659) (lf 100059182432302) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 96766150443016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 11544059948) (lf 6936768496512700645414) (lf 3959660571)) (node (lf 69823216607263) (lf 102258474123292) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608356753915930) (lf 1117024657037197364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 7231790286609372577804) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 7010609502809062080526) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 16644595832) (lf 8707800054874742849596) (lf 8633913990596238000266)) (node (lf 7181295691) (lf 9150422816960100646942) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 123159127523406) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 3408225) (lf 93469494558756) (lf 918828891648401540)) (node (lf 61027123585063) (lf 9371846788543219826704) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434573) (lf 13422362664) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1004406082808283184) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15944596496403) (lf 13086556188) (lf 6567788577942053109796) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 8855274908481676066840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 1008908577555300398) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 6272640657369000624136) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020038557708) (lf 109964249595956) (lf 8781496947082539794470) (lf 10478164998020038557708)) (node (lf 1548465) (lf 1080966172666970140) (lf 1548465) (lf 1548465)) (node (lf 1810525) (lf 8265096208204882935862) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 6125057699778824273932) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3391803) (lf 96766955749396) (lf 22541666230281)) (node (lf 33538393350157) (lf 9663905808) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 8855446048566051340318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 136354475212896) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3211631) (lf 114360350015526) (lf 7600770206283894702214)) (node (lf 11216124826914795126824) (lf 136349106503696) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843385361) (lf 15033172008) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1071979319478042684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558434312324) (lf 139651063988252) (lf 6567833613938326896676) (lf 116558434312324)) (node (lf 103916399583387) (lf 9372062965723380514840) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 1117015860944044078) (lf 1630359) (lf 1630359)) (node (lf 136355885498580) (lf 8560081958509419560968) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 352291) (lf 12215148598) (lf 7010564482205951082538) (lf 352291)) (node (lf 125908377215173) (lf 1008922871206674460) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 8265096210403906191418) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 8707745985290935238668) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 954875284275494988) (lf 7010609521500759752752) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1144001175226744862) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 9371900862525073948744) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3391821) (lf 6567788569145960087572) (lf 5033517067)) (node (lf 130304007577741) (lf 774698303832293392) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 100059182432296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465800) (lf 1071979316391034894) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10035389090457605734408) (lf 878285499884830736) (lf 130853695766576) (lf 10035389090457605734408)) (node (lf 33538661834789) (lf 10200875032) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085524113) (lf 8264979109117012951084) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 7674485120582419595272) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 116561319460904) (lf 8707718976887310499876) (lf 10330573011789929414664)) (node (lf 12685107373) (lf 100059182383132) (lf 12685107373) (lf 12685107373)) (node (lf 15101272217) (lf 13422362676) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 8781695088973470040072) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 134149948997646) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 1117015860944044067) (lf 7010609522600271380530) (lf 10920940892388331929608)) (node (lf 128107668971721) (lf 1116979577059967006) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 9150593979034708475980) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 7010564470111323176980) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 1116971880478572560) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 918836583665713192) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1044957720103157796) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248239752) (lf 878301993096364056) (lf 130854635290686) (lf 936845489248239752)) (node (lf 11437512784544503578662) (lf 837753097467363352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762089264516544363790356) (lf 131948911951918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 114358336749576) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550660251) (lf 107214597963822) (lf 9002803832771928522790) (lf 12550660251)) (node (lf 17114325179) (lf 131948911951900) (lf 17114325179) (lf 17114325179)) (node (lf 2056413) (lf 7822257256844736544822) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 91268860657676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 8707709957593427836942) (lf 2617368583)) (node (lf 33538393350187) (lf 7526956208386795044880) (lf 8781713131959281877052) (lf 33538393350187)) (node (lf 13758980235) (lf 9150485867354883948574) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 139651802185806) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3514795) (lf 104464611000356) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 112159850332176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523123217) (lf 1080976068271767592) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218401956012) (lf 1062972119417978928) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190509573) (lf 107214597963804) (lf 8707610890496253411364) (lf 46731190509573)) (node (lf 2039961) (lf 109961363914776) (lf 2039961) (lf 2039961)) (node (lf 103367511432038938879508502) (lf 1008918473160097838) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 7674593206973476683784) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 123158389325876) (lf 8781587019075087368230) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1117002666804314140) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 9150593966940080570422) (lf 6241820749) (lf 6241820749)) (node (lf 8121098337) (lf 6936714439023520940044) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 79791760605864921497911300) (lf 3244349) (lf 107762072190996) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 711647909451644944) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939107644646129676) (lf 131951999451166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500509225) (lf 139654083887216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394254614662) (lf 3482023) (lf 96768432144426) (lf 927828394254614662)) (node (lf 11216124826914660876304) (lf 837753097467166744) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1144046255204073512) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 76974940848136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691175955) (lf 819744752982736926) (lf 7674638258362913259556) (lf 3691175955)) (node (lf 138001528610987) (lf 819741997224149020) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 16107044910) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8707664918298619166728) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 918841538850160698) (lf 7674692304856976687146) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1117024657037197340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 9150593969139103825978) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 6936768482219049484300) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 9003074034455920082956) (lf 1597579)) (node (lf 1035927981061849222) (lf 1144026468625399884) (lf 8707709976285125509168) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 94568603549726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 131954818023496) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3359055) (lf 6494019607249497178132) (lf 13624254603)) (node (lf 130304812884109) (lf 819734300642885648) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 116553870114856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 14966718512) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 878304191582781456) (lf 127555295051826) (lf 97316511015049)) (node (lf 64324987412517) (lf 7379472332187444281368) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 109962706092076) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 9002650693891923230728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893333) (lf 131954482479144) (lf 9003056033251550101540) (lf 10268893333)) (node (lf 34638576148511) (lf 113254932529180) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 1144026463994478644) (lf 761931) (lf 761931)) (node (lf 16712114409) (lf 6936615359831718608908) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 8707601871202370748430) (lf 11074084997)) (node (lf 90068884532267570048622626) (lf 15033983072) (lf 8560145037491505184828) (lf 90068884532267570048622626)) (node (lf 8560262142083443769540) (lf 7527091324072197799966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 136353133035596) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3490135) (lf 8707709960891962720276) (lf 112709673787525)) (node (lf 61026184060943) (lf 9150404794865009737744) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 1116994970222805032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 1004396186532397094) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 127557308317776) (lf 3422724115)) (node (lf 12282388647) (lf 10200973336) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 837769590141796398) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 134149546344456) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 123158389325870) (lf 8560090982201348735014) (lf 15944730714125)) (node (lf 105015911309471) (lf 837769590141796380) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971)) (node (lf 140204578889967) (lf 103363488743436) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 8781532962685419290638) (lf 13355786375)) (node (lf 24741897609229) (lf 79167521783824) (lf 8707908145663846449220) (lf 24741897609229)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 9371954912317672259668) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794823) (lf 3309929) (lf 129753378816036) (lf 43432789794823)) (node (lf 62125695688749) (lf 9371873810140984098832) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 1008919572671741992) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 855781791305809970) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840616371656237060) (lf 116559171977244) (lf 6567806592340562624548) (lf 83418980840616371656237060)) (node (lf 34638710399019) (lf 112160387203096) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 1117005965339246638) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 6936741458422261956616) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014031999119) (lf 426019) (lf 6936768498711723900970) (lf 105014031999119)) (node (lf 42336097181701) (lf 1080976068271767580) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305037) (lf 136351656640566) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 8781388846397831544844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 130851816718356) (lf 110510650499205)) (node (lf 97318390292621) (lf 86871082516496) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 11543085096) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205353373736) (lf 1004393985495842824) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44531361898509) (lf 3449251) (lf 107763548586026) (lf 44531361898509)) (node (lf 16174686353) (lf 711652306692849688) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 927836086473179180) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 7674476113383164837896) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 9002803831672416895012) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 3087335452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 17046683694) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 8560136001704948105224) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139809902597) (lf 1080971125435793466) (lf 9002857878166480322602) (lf 29139809902597)) (node (lf 8412670172895966150788) (lf 17046683676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095056) (lf 136351925076026) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375377) (lf 8707655913298387664908) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1106053) (lf 3227925) (lf 7674692288364302270476) (lf 1106053)) (node (lf 125355869642914) (lf 918844288233209928) (lf 8781713122063677227050) (lf 125355869642914)) (node (lf 15503794375) (lf 900806791724859422) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 112163608428616) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3375433) (lf 6567779561946705330196) (lf 900799099506311300)) (node (lf 103915460059277) (lf 927820693310341136) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 112155286683688) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 936823494854443016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3383707) (lf 134151828045866) (lf 44531361882121)) (node (lf 133603213631667) (lf 83565971046424) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 918828887084269612) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 6124958618387998687240) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 10940039198) (lf 7010609514903689986084) (lf 12282224791)) (node (lf 1548349) (lf 131948911853596) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1144014369366392884) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 7674728314962298044424) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3440927) (lf 91268994875406) (lf 872488965)) (node (lf 26940786663433) (lf 1080980471888609364) (lf 8707746005082144538672) (lf 26940786663433)) (node (lf 128107132035271) (lf 10603577374) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 8265069198701746569292) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3244369) (lf 6567833605142233874452) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1008885487811018768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556295) (lf 837769590141796392) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 1004393987374891044) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559501) (lf 13087408144) (lf 127555966140476) (lf 114910844559501)) (node (lf 64324987297813) (lf 837753097467314200) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 131952938975276) (lf 1745107) (lf 1745107)) (node (lf 7584161841) (lf 90169080578056) (lf 7584161841) (lf 7584161841))) (node (node (lf 972861642219094152) (lf 837764099630121004) (lf 6936741474914936373286) (lf 972861642219094152)) (node (lf 34638307647519) (lf 376860) (lf 34638307647519) (lf 34638307647519)) (node (lf 679963) (lf 14227767348) (lf 679963) (lf 679963)) (node (lf 8523833403) (lf 6493920523659648335884) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 7010555459613533536270) (lf 11074183301)) (node (lf 837764100167843978) (lf 1144046259834699888) (lf 8707746011679214305340) (lf 837764100167843978)) (node (lf 8560262142083443753096) (lf 7527109338470707314718) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 9371900865823608832078) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 9002893894868871446548) (lf 7527046280383705464964)) (node (lf 61027123585067) (lf 7822320286348798918672) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 954873077803057192) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 1004399485335765034) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 13087473688) (lf 130857722298476) (lf 12013756563)) (node (lf 16577388711) (lf 7527109335172172431384) (lf 16577388711) (lf 16577388711)) (node (lf 729159) (lf 900822184887795758) (lf 729159) (lf 729159)) (node (lf 1085498367650955440) (lf 8560027915313891016712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478164998020038606868) (lf 139651063988270) (lf 7674692302657953431590) (lf 10478164998020038606868)) (node (lf 1564861) (lf 900822184887795740) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 8265069186607118663734) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 129751768203276) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 90169885884436) (lf 13356032135)) (node (lf 33538393350181) (lf 1008885487810871312) (lf 9003083092232709718120) (lf 33538393350181)) (node (lf 59928820162573) (lf 9150539910550412492830) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 139652204838996) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3309933) (lf 97867675353126) (lf 113809185431687)) (node (lf 62125695672361) (lf 9150666003643397701648) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 1144030862041055272) (lf 62127843418129) (lf 62127843418129)) (node (lf 110620845065368920025317422) (lf 1062965523153518652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116558434312338) (lf 136350381572124) (lf 8707628904894762926116) (lf 116558434312338)) (node (lf 105016045559979) (lf 9371954879332323426328) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827015) (lf 14227767342) (lf 1827015) (lf 1827015)) (node (lf 136905641205973) (lf 7010555456314998652936) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191210140077751713934) (lf 1008906383028650038) (lf 8707655929791062081578) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 1117005965339246620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 8265060181606887161914) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 6494019602851450667020) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 9002857861673805905932) (lf 1597573)) (node (lf 30239724216359) (lf 13423370312) (lf 7231925414389403238448) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1080950779504033822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 113263120072776) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3539273) (lf 8707601874500905631764) (lf 2885787659)) (node (lf 97318390243469) (lf 1116971880478474256) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 136347495284776) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465828) (lf 14966423564) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 114361021104176) (lf 10035389073414974177288)) (node (lf 1089971177395601554) (lf 954846689523728408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085556881) (lf 100067101294636) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946225) (lf 6936615357632695353352) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261021641035644936) (lf 13086654504) (lf 8707709969688055742500) (lf 1261021641035644936)) (node (lf 33538661785629) (lf 11543085084) (lf 33538661785629) (lf 33538661785629)) (node (lf 14564368537) (lf 954873077803057204) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 8781587002582412951560) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 104463134605326) (lf 2483134469)) (node (lf 57727649128485) (lf 14228676692) (lf 9003056039848619868208) (lf 57727649128485)) (node (lf 114912455598217) (lf 918821190502875166) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 9150539935839179931724) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3473749) (lf 8707655917696434176020) (lf 42334217707533)) (node (lf 26941189349391) (lf 1143993478645399568) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 12214255656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 950362886474530852) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638247921714299016) (lf 107212584583192) (lf 114361960628286) (lf 7674638247921714299016)) (node (lf 1499191) (lf 1080947480969199640) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 112155286732846) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 103363220307976) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 13087637548) (lf 7010555472807673069606) (lf 3959676955)) (node (lf 11732696719070564040734) (lf 112155286732828) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1827037) (lf 16107044916) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 8707529812508821061644) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1105927) (lf 3178801) (lf 7231970431693979353102) (lf 1105927)) (node (lf 1053944578863022218) (lf 17047249022) (lf 8781587031169715273788) (lf 1053944578863022218)) (node (lf 99740291179273090748661770) (lf 102265185058846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9003074085041038983332) (lf 9150666037728258162766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3440993) (lf 96768029491236) (lf 1171471)) (node (lf 61026049777679) (lf 8265060158517142978576) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 1144024264971190312) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152652) (lf 950367285326413872) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 29139004497941) (lf 13086605340) (lf 6936723459416915230756) (lf 29139004497941)) (node (lf 1499289) (lf 102264782405656) (lf 1499289) (lf 1499289)) (node (lf 679959) (lf 12482723886) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 6494001586253917896712) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 112163272884276) (lf 9002857875967457067046) (lf 1302559)) (node (lf 12752224432) (lf 12482723868) (lf 12752224432) (lf 12752224432)) (node (lf 6510321749) (lf 116560447045686) (lf 6510321749) (lf 6510321749)) (node (lf 8523817073) (lf 6272631652368769122316) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 97866467393556) (lf 40133852274697)) (node (lf 59927477755949) (lf 1143993478645252112) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 9150593953745941037086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 9372063005305799114848) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927820697673220230) (lf 3285391) (lf 127554489745446) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 139647641436176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 1144037459110920232) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 1098994320172548156) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 878296495940796446) (lf 6936768495413189017636) (lf 1237015)) (node (lf 138001394393259) (lf 139648178307096) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023575) (lf 15033172014) (lf 2023575) (lf 2023575)) (node (lf 1117027414004498644) (lf 8707655911099364409352) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 417827) (lf 13087719478) (lf 8707664936990316838954) (lf 417827)) (node (lf 117111478853765) (lf 14227767324) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 8855392020763685584954) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 8707628891700623392780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 9002893890470824935436) (lf 1597575)) (node (lf 100066766635142) (lf 1117004868713644108) (lf 7231970450385677025328) (lf 100066766635142)) (node (lf 44535120437257) (lf 774706000816341022) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 8855446071655795523656) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3440973) (lf 6936723450620822208532) (lf 9597722763)) (node (lf 103915460010125) (lf 6862963493724590800912) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 109955995041832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621449416) (lf 950356288330924052) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 79724190736521) (lf 107212047613968) (lf 134152230699056) (lf 79724190736521)) (node (lf 33538661834773) (lf 1143997876691861528) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178546321) (lf 8855274919476792344620) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211025) (lf 8559928836122088685576) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056275853262856) (lf 123156241842216) (lf 8707800041680603316260) (lf 1261056275853262856)) (node (lf 12685099180) (lf 102258474074140) (lf 12685099180) (lf 12685099180)) (node (lf 16711885001) (lf 927853678659469364) (lf 16711885001) (lf 16711885001)) (node (lf 16712130805) (lf 8781713103371979554824) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 6272631653468280750094) (lf 4630814725)) (node (lf 1400875) (lf 1117015863829921888) (lf 8781496953679609561138) (lf 1400875)) (node (lf 119311039013001) (lf 10603626526) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 123158993305676) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3408215) (lf 9002812830075578630164) (lf 95117487743115)) (node (lf 61026184060967) (lf 9664102416) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 927843783054671912) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 1062965521542905892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 878304192119652376) (lf 134153170223166) (lf 1204243)) (node (lf 11437512784544503578646) (lf 918817891967991832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632852) (lf 136347495333934) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 127552476479496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 107214866432046) (lf 6936777503711955402790) (lf 12550627475)) (node (lf 12819292319) (lf 136347495333916) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 8264979114614571089974) (lf 1810587) (lf 1810587)) (node (lf 8523833407) (lf 93467883945996) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 8781496933888400261134) (lf 9597689991)) (node (lf 26941055131661) (lf 7822104113566684741648) (lf 9003074060844199149628) (lf 26941055131661)) (node (lf 15772278987) (lf 109961766567966) (lf 15772278987) (lf 15772278987)) (node (lf 7986864231) (lf 8855446078252865290324) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789811215) (lf 3539297) (lf 107763145932836) (lf 43432789811215)) (node (lf 1450033) (lf 9371864802941729341456) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 13690830888) (lf 62128917192783) (lf 62128917192783)) (node (lf 1067481769849749676) (lf 1071979318672736304) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 107214866432028) (lf 8781397866791225835556) (lf 46732801187861)) (node (lf 16644489368) (lf 9371846792941266337816) (lf 16644489368) (lf 16644489368)) (node (lf 1777875) (lf 13690830894) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 8560036922513145774088) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777367054) (lf 131954482479156) (lf 8781695105466144456742) (lf 10551960982613777367054)) (node (lf 1663171) (lf 13422362652) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 123157516910646) (lf 6241820701) (lf 6241820701)) (node (lf 211114689232992) (lf 7010501415318493364236) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 84122371432583) (lf 3162431) (lf 114359142055956) (lf 84122371432583)) (node (lf 59926403915789) (lf 6715326490739862650896) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 136350046027806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 139654620758136) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 3228021) (lf 97867943788586) (lf 1187857)) (node (lf 11879686289) (lf 918817891967795224) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 16643981352) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 6124949611188743929864) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 8560081973902582349860) (lf 2080563207)) (node (lf 102816351084699) (lf 927828389891653660) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 1144046255204073518) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 7010609499510527197192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1466531) (lf 954870335869190202) (lf 8560136020396645777450) (lf 1466531)) (node (lf 7822338331541218279556) (lf 16107044892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 123157785346106) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 7010555458514021908492) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 81373390077966) (lf 1335443)) (node (lf 1035927981061849222) (lf 954876383787122766) (lf 8781496952580097933360) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 86864908632094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 9372026963314640552008) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3408207) (lf 6567806583544469602324) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 837748699420803088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 123151745187880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 12751364158) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 900827137522073616) (lf 134152364916786) (lf 114908697059465)) (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609906966672) (lf 112161729380396) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695729) (lf 81372987424776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893321) (lf 136350381572136) (lf 8781713118765142343716) (lf 10268893321)) (node (lf 69823216705591) (lf 116553870065692) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 1080977167783411764) (lf 1007709) (lf 1007709)) (node (lf 16712114393) (lf 8707502790911056789516) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 6936723447322287325198) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1144037461594194016) (lf 8707718990081450033212) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 8264961087021922041886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 9372062994310682837068) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3359067) (lf 8781496937186935144468) (lf 112711552868493)) (node (lf 34637770743847) (lf 100065222246416) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 12482723880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429720636300764741676) (lf 1004399485067329574) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 129756331606096) (lf 10134659219)) (node (lf 12282388631) (lf 8264961083723387158552) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 1008906378532012078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 6125057697579801018376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537051025421) (lf 131954482479150) (lf 8707664934791293583398) (lf 33537051025421)) (node (lf 140200551866551) (lf 1008906378532012060) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 8265060179407863906358) (lf 1728715) (lf 1728715)) (node (lf 140204578889919) (lf 104463000387596) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 9002893891570336563214) (lf 10134610055)) (node (lf 59926403964965) (lf 79167924437008) (lf 8707908152260916215888) (lf 59926403964965)) (node (lf 44535388921925) (lf 9150512888952648220702) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 9150666041026793046100) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3342697) (lf 130852890460196) (lf 43433863667727)) (node (lf 26941189333009) (lf 116557896908816) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843418185) (lf 13825065000) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 1099000916571226162) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235091) (lf 116561319460892) (lf 6936741473815424745508) (lf 117108257235091)) (node (lf 33539064487979) (lf 9150512885654113337368) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 13825065006) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 7010528434717234380808) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 999886538786652302) (lf 1335348) (lf 7010555475006696325162) (lf 999886538786652302)) (node (lf 46734143692805) (lf 1117004865827602460) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832804045) (lf 139650191573046) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 9002749775282748817420) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370117) (lf 3195205) (lf 134150351650836) (lf 110511187370117)) (node (lf 130304007577771) (lf 79167924535312) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 3490037800) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 1004399483054063624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 26939175854089) (lf 3187075) (lf 114360618450986) (lf 26939175854089)) (node (lf 131953275011216) (lf 711652307498156056) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858284177) (lf 11543101484) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 8559919828922833928200) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 1008895937332641822) (lf 6936777502612443775012) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 3489988636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 837769590141796404) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 8707709954294892953608) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 1116994973108994106) (lf 8707718980185845383210) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 86864505929758) (lf 1630279) (lf 1630279)) (node (lf 123709958062288) (lf 139650460008506) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440913) (lf 9002803818478277361676) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p38962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0414c92d71ec23e345ac808f08d608fc3fb92ba848308ec1288601042207c432382411ec21f7477e82971ef60d7c3f68f728fbb08ec128864704823d841468f6b0c823e2c7c6871f0c963e445ac82030c4e181c6438f8707a218040f88031011e11ac35e88e111ca1f743f18845110208fc1f292b10a5e14c410d8f23002605aa11dc28d1ed607c410382050c8e010c7c6823b18f51fb61ac835d1f0a0cec186830b0ea6050c7c883251e451b0636087df8fda23a2318c8ff107518060f68f6103e218041208647050a081a300c1ef1ee607b47b081f104a218041024241816a31ec3fd8f9084230a347b581f10422094410382050c8e010c7c6823b84e23bf2108cc871f0e0a347b581f10482191c103820b05320a6c142800b001e00940238f7b1dfa3d84791808f064a0c5c7c88f730ea60c3c19792d7067a08ec7aa8845108e1f743ef883d04221dac114879d1f1509066438f8707a207c47c680b51f2218c45ac8c7b0ff63d84932820b004a010c0238efd1e46023c23592bb0fee0902932c0b51f2231ec3fd8f6116b23e343188c871f0e0a347b581f10c1619047c5871f24ca3bf414b8f7b06320c947b98f2324fe49c447092d70fba211411d5265811e11ac95c8240990f07c402592cc98f702d47c88f8d051a3dac0f892c1040e08147c386070c82001c02180471f163bf424c8f2308d60c7c63d8f73067a087a5acc0b51f223e340f886990d3a3d843fd927b04091fee7c6828d1ed607c414082831ef63bf418c83251ee63c8c023820b0c16190432692711f163e1c24c833d067611ac7aa87fb1f0902d67c6828d1ed607c432582070416002c00780250086012c0238efd1f0e1264791846b0fd202d434c869b0d3a3e3c7b082811ef60c5c7b9875325920c3c3128371067a196c7c28f551f161fee11482b3190d1fa696d8f8c816b3e34319846b07a2192c14681f10d7a239447387e30fd222043fd83e50a5e055c0a980b5011e3d841408f7b062e3dcc3a99265061e1e741a9874916b14b6e3918f6a907f1f8c41f52d98d4a1a9c2e5423b84a20a3411d8f6aa5af3d847b592b1055a0d247c252cf85da4b1e41d88ff109d18060218efd00120a347b581f104da09c47bd8f8d06d24b3a11ec1f10c961d4c106800b061d08ee11d823d1dfa1a7414d8f8c8477023c12b823a84230f4410886010ca2196495d86251f1e11ac3518f8c851b0a3496352d5907a1afe4808846841307c443982090c0e182435f4873800e002410d861104950e460e0808f04c20e4411d87f710e54b4e1e9804b0c9a0fe2968c3d3009619341fd52cf8d5209323fbc8ff10891afe10d849f8022092a24cc49f0b661262146c1f105220a34147827b1f1a3dec77e8f610fee1afc7c392cd8c9a082a965c45509354af647c88808d7f0a3c77e803105223e34235863307a20a347bd827b1ec21fdc047869d03da09440f8820b0c16192c7c886bf11c223943ee87e3108a220412083e506b20d7c2988f73257a3c8a3fbc08f0d3a07b412881f10016009402580471f0e3c8c1e8863308d6070405a87f70ff21f743f18845110209041f2835906be14c47b98f9125931d4c18852c783e24b169608f872586081c0238f2300863bf4012800907a207c430486270c8e192c7c68f9108d614c41f2887d11021f743f188450ff2092c7b081ed0d3a023c1328241016a0d640e083971ef54b0e0f88204a58307c4025864d04114afe472883391f220ca95ec143062131ee63d8f54a5771fdc43e80b502ae0f9263dc22918f54ae635e884511fe238236cc5db0b1217e236ac6d50c121b6295bc1ed00aa0b0410952b58ffa499e483882281e7155441388fd117103c6078801101e549963a9876e9eb7499c7ad870b24c9499e7ad92669f27137c337925e9f133e247c9846b1dfd49a6934908d064a4632934c323064e42ea7a9c7931ea53d7e029865504253d6e38d871124d13d4e38d8e729e9b3d4c7a68f5b05663d7a7a9d2b51ea60ab47a752b5857e0aac7b342b9a56a0ae47af82af1e210ae615c82ad1e114ad67b38f0b058a3d6a629c09f0d52093a34bc697180e31543388c52a56723d444652b19eaa3dac1558f60981f17ac2c885150bf11a5e34b8c110cde303a34bc6730cea31ca34ac6970c0e1a527a3c22904423d1a957c5eb0b2617ea949c5ed25254ab60f581e903da4522218c09b04fa030a212c431084a15c2955c6af0dfd4aa6358824aa54f1ec43d78624888f06cc0114441888e156c22052a587a614e432483fca5471ab435585ca8cfb240c455467b8cfa180433d52a18bae14d40e2929f915a23f440d529d8ba607142fa929b9032240c4665299889611ba3dfc5ef0ae21efc2e552978b2217ac27d92910b6617da94ac5ed080a114427984bea52710142615291880a17ac27d84bea51f1eb43e445078bd6141c2ee85f6a51b114424a528b86aa3042944cf651ea20acc7bb47038d5e093a380c7030c221c02943c197250b208c483880a921f20ac46a890ea50706b41c58362a5031acc2e5437d86da028c126437b86fa17241bd527f8d3a1aea93ec20924f700241255279830606c40f35277836a07824edc301066d27664ed89d90c491c4e389870d24a149d60f081b102c549ce0bc81d2813b026404e85caa4e3050c187526f83d207fa936c041018949ae3198639233d) (ReplayFast.packedGroup 6 0x4e860a881c6a73f4cbc0c9539d8be2061c0da81e6a73706b41c5814f038d4e6605681c4a72f11442e5539582ae175c3b092fca5cb0ec42f592e4a72716d42db837ea63317c498c537b8bd64dea9c8c4b701e14c8e2db85af26454db62f5936ca71f19f447d538d80f601dc011538b8bfa04841e75389835e4e1e19b938586c64e0e4309381920621b29bfc52507b614ca9bec039018d217e483885ea6f716542fd48b5920e22d42aa53798f0a1e2431253778bd6144c2c885f6921b2434451c8f511454dd60378196a6e705440c95371815a3f1a9b7c77913b54db628c85fca6d70eec9b4c5f10f5a4d643e35367a3da0f34155920ca6cb0c0494153638a56172a9b0c50509854d7e2ee850d0bed4d760378190840f190410353578be24d5a9adc57d09d617d29acc5690ade4d5e1d992769ee7149c7b9482d90f620b22fcc5dd0a1e17e29aac827066e218e47e8862a6a7064c9a8c8cf101f23f4407534f8f021df4312534d8aaa202c48388b4a6970c8c86a53498dea12f29a3c5ef077607842e487c6a65305cc1ce9344a64f178c0d785f51196241c0b883a1264d208e9948822a68b16042f181af011a074a9a1c7ab0f5218929a0c04102c64cfe00c80caa67b14ac3d48758a6770b2490f533981d212fa29fc5270bbe14fa99bc5270a7d14ee1f3853aa66b149c29d48d391aa234a999c14306154cc60e3932f90322032996c1ab02e24bcc0e9408da50a064a045c08b000e023297bc68525ed1f8e32d863b0fc54bf629292fca6571bb43788624a653241c46553279046074a992c5f1076e4c8e0c381e0a62b17ac98a5321836603840ef53078af61494983486990f621a298fc6a9049524164838904a63b1a2c3a4531b836a17c493b837f0306061c1875319877a061c93b53178d161d1a98ac58d0bb617ea1dfc3bf25c94c4e2028444a62302b40378ef4a61f108c986c8ab2617240c44448ad91fa22b2984c90312114c1e29b8193260b22ac481880ca6071eb43bf93018bde0ed43e352ff9156240c41252fd8a6e4bee45688fd1036071a97cc65b0f894bde3bf85ef0cfe18943d586ed0f894bd6293876725461892415c8d5105520664818818a5e7071c978c823120e205a36cc5eb0db14bbe2c085f4a5db06cc0f041ff806e07fa975c5df07ce14f241dc45925211fc603a883b11fe1fc2974c6690cce15c2973c6af0df94b963d692e38f161f1a970c62b0f2619da96fcf610ea60084312421d83e619a410e52dd8926032a96dc61d0c22016c10d52d78082032a409c8d510254b3604d80c28a73192429c52c98c761a3a963c27f0d521b42962c2510da14aee3dc87110dc94ae6354809b051609323f6c7ed10614ade32186d6a563028c2e552a58d520922423c09b048d03360fb88468193032400480cca4ff165c2b8449f8cca1abc24f821ea4f71cec31d86610d1d4996324876a9f231a8c1534f8f8f9e324a7c6c69f0592024c11f4f8b8cc21fea7c3c65b0df93e1604982c1047d3dce2ed853e9ed7027c125447f8b96027423f80ca9ec307dc3a9830e910723244414f238c761b3a77ec631105d3a2630586190dad3a1e0658d078902124c2e54c7b82862d66020816291ef197431248e98812008a43ac3d10a620f8a42bc1f70c22186410f80130625212641887ed05d9211e0088019043e184c1894845828605aa40ac69b0d75201e2c585708fc71cb434845398a721dca10ec06704391f6e02492a48ec71a8c368474b837206dc011448d909220fc95b447d87721bf2234c6190df911863ed800487fb0aec17643938c8e1b420eec1dd01d50a3635885ca847723e4472420d83e20832108d2c705e505761e9849107f904ee246847d0b9502d60f880b504a24b1205ac2111ef608ec7c8828d004a010c77e804b1f0e011c05a8f22827323fc42b40b5838202d47448e87072614c431b83d110ea1f8c403888111ee056c0ae83e307ca1d8c09c813b0b0a11a4230874b0b5a231c3f7c1970fde205238fc1f10c8e082a146c28d03e2082c32086471f161d247c6828d1ed61c7c05a8dae8fbb0f4c1fe42998cb61a42120c65b0d1d084611d8f91016a0a347b58c871f0e18dc14c86410c8e3e2c7c6871f040a3bf424c846b1a0e0a047b08211048108160f88043052e0812120c69d03da023c2358240853308ec7c88c871f0e18dc1e881f1040e082c1408297053200940238f6104223bf47c68f2303da023c34e846b0a6208fc1f2884511fe21f211dc1f10c9608ec3ee8f7b0502081a3fdc06104351fb648088508fd3085c10c80110c22093a3eec23b0c020a0c325828503e2082c77e8f8d016a012c0238f8709323c8c23581c1175d1806325839183e2081a11dc64b03e2081c325828d03e208ec1c882a50086082a1c8cf6104763e3434e828d0fd208440f68297190e3bf47c3808f08d618cc120d2b9047d08ee7b0864b03e20a647bd823b06b20d7c7b992c90016082a108cf61051a3dac95882af0422018478a423b85363bf414c8f7b1ec207b432580b503e2082c00380471e460e44108cf61051a3dac0f892b10562086c3328f8e816b07c4300821106b208ec12882410416002c3ee8f91016a4b2414282991ee63d841af8f7a8fbb07c4120820b008e3c8c0218efd004a002c11d8251190e3e1c1e8860104220d641468637063e0c947b98f7b0616)) (q (ReplayFast.packedGroup 6 0x1141fd54418082030a959c55525661082a1fc1b503cd50f600c8162a61b4c34299543b904e22847a35439a6f21f12951c3d9093112e695184b908b550de20284bea86b115424b543382e6065aa18c401095550be01f83f6a85b190c368542b88a6172aa14c0970195509e2c985f6a84b05c40d581d0a8474bc40e844a9921a12a2a10c3db0a6a11b4a0fc899115d4fa62ea83db27d214d2a0ec64907f1506e22884bc8ee71b84257476d8ee6182c3b654198b2617faa0bd26f0fda0bd2a0ac5a90955504e986841ea82320cc937540f8f161f1aa06c63f07f1500e38484a8a77b4c140c848058136032a230c46110094e2e22584a8a6c3174ca04535b80920fe29a4c451097d4cb623c85caa64f1b7425452fd82e64dca97ac5d72812233c96fc80f26e54b7631f83f4a577176c2fd52a5807600fc29e52a180ba15c294ec3f1266949f632186450f4615ac21e5275808e15027c2c46d095222744494f5f8eca4bd27a3c5e52805244e2f5938a8fff13543ff49078bae4bf2481c5e92659240629292a091ff178c94e48fd85ee49f247cc5f124e923d63bd93bc91e3160499348ef83ee4b7a475c6532575238e27e934891bf17b49b048d98bc64d6a0ffc63903fd1fa60fa87e8908f09f442348d583ea4a92464c1eb1f0921ee14e92dc893f07d424f4873844e3d1a182c22b1ebd08fe0fa887283ab17a40ea41ef83de0c12109c1eb042507b60f6823e87c30f441f043e387a20f8a1f2c3d107c912ae2f284aa8a6f149429b45338a4a14ca0ecc5e903b107462f481d083af17a40eb47bb8bce1eea258c5e5096112be2f284ae8953179425444ad8bca12b2100c1e9040121c643d887090bb21ec42e489191aa224240fc8d5103d1f8647c87e08fe723e43f9487f920221fa418c901106122ee48088e2913323d444c480191ea2002421c8f5108522de47e88b690b323f442c48b9920622e244ac903112921e648388ba90d7241c435444f90f2113a463c87911e1231643c88de910b21e444247f591921fd2461c8ef12252026477880888c323fc23048c191fe23aa43bc8ff10ed181646c86048b5b231c2d648bf918a16b245ec8c30b5922ee45f85ac917323042d645559176155245bc8b90aa9224645e85548fd722dc2aa444f9122113a002c7eb00091f963f280048fc31f84002421583d60852a05c17903a717a40e954098b0217d62f185f4867f1d4c0a2833f061d14ee2c585df0a754be62f792f88bf317ac2fc53db8b324f6a976c5f125d94cce0fb93329f1b07b47c64f6b83ea3daa3fdc1f30ff5314e0fa8c52a80f199495552a983ea4aa2947c5ef251d1c0e0fa8702841707c410543f587a60fd21fdc3d307f51d66295875886fb07d41be41498a5a052210fc1f3043d091e0fa82468bfb17ac2fe45fb8bd617ea2fbc5eb0bed086e0f9821a843307cc10c421783e6085a2a1c5270a8514f6293853c8a83149c2a0445b87ae116a1fbc3d307ed4e7604c926c87f30f4c1fc44bf8bda12fa2ffc5eb0bfd103e1ea840e849f07d4127424983ea0922126c1f50499092e0fa824a898317b426044bd8bda12f2261c5ed098513162f684c48f9b17bc3e647c58bde1f123e4c5ef0f910c460fb8310862707dc189430f83ee0c3a185c1f706150c360fb830ca4e307dc93841e58be207920efc5f103bd49de2f8927683c317c40f041e38be2078a3e3c5ef0f8d1f2e2f787ca877b0ef49ce533d8f0a4cf295cc1f525713e2e0f98f8a841309ec10445078b22141a93cc5f124f150160bd81a683cf17c40f3540383a216a42555401802605a29ffc17325df16042f1819726a24bba9fec45109354d160b89344a7f71a2c3d153f98072020a9fbc6130d1d4be63c492f8a7eb197434953f38bda10142b853f19df63f8c1159008a7df083c87453218be24c829f6c42b0ae13b662988ed891031af411dc23b1101223644688f51022063a455c8ab120620340c7535f8bd64d7a985c4012532107c9858894a7d7190434853e9a61a10729f3d38f0f294f9607080e500454f8e998818ea7c311449efc5dd09ea12529eec5e902e2074a103c1f1040d222e47e888a904321ec41053db82fa02040d353d990364c26407818e90db4c2443653d78f4e0e7c9b24fc3815a3f0a3ffc0710ffd4ce62f8840509fe4ce29eac2df041e4392971c5f107864b8a9e9c0bd004514d62928534a7a302b40e4530782e2053c2eb8761260d4f3e03881148fff4ebc089888b11fa1ffa68dc6710cea346a9e6c40108414e662ec9398a5fb055c97e53cb82ae071a19cc82710c60ce23f3c00511921f9a9e4c63b0c494f1e0b88192a78b020428b8132a78701b40cb52738bd20eac93943bf8bde0efa9e0c5e9074e49ca9a4c40526914efe2cc8081026a04cc04b80cb008a010421f8f598ada069a458c8d51161200e43d88029e973e547a582251eb12276483889c963b01b40388b1ca63f00e4061419983ea4c7a0c7c1990a96063a9dec3a927494eee0398f4ca7731e8c99e92f6a76f16ac2cf81c6a76b152c2a48338a76714942bc81570ec2175c29b453b8a4e14ea9d8c0ad099e0442975c52725d54ebe33a858300e2100426a8420a75b1e0433f87a2a75717bc3bf87c69ecf3d9c8d7822322e14ea610791aea6e715ec9b953a78752083c16f91aea74b083c19c53a389fa4a4a426c8f51099) (q (ReplayFast.packedGroup 6 0x92c35786a90e89571e15782bd2209571615a90f2ab870ea425455c18082011429e44a98dc6100422584a90f754f96ad393e4a8c70e04a31837aa7cb4f94223d5a703ca078c0c28446ab7f4de43e5552f808654ba82cc3a720b156f604b80eea5df13ac97755bb89fa1bd43a355b98dea368a980c7ad260156de4628838ab6b0ecc1e755b381c21c0aad8c5c5092956be0da81e2ab5b157c2b68442ab57103407384beaaab56acaaa831b062e434aad5d06f22320c8486855a9864a44daad3c1b103060782ad2c399079d0cde18c8336910b22141f055a38a2e04d2ad0c39d02f24dbc0d7959f90ce20ac0ec559d8766078aacdc18326ad54c69d9953126dd56662ba85d3104a499c40c867d1196071429a84650be9565e365874886571d849d9815707160c04195559596820c045a755938cf201d446ec7f511b9504617a86352822214a9cfc14f0ba64e7c9cd559180720312ac7c44b095956363ea8b68ab174dbcaad947097771f3c5dd5589836e0c3aa10c757061d4c9e26f844b08024c9aa01c4df0896500ca105587876656161ca83ceaabf1774aaf5583815a3e82ac0c1510af606ac046557f815a5282abec301073a4e149b7557b8a0617f2abcc17908020e9caac55778af2160c5a84b7582e605c45ba55759c8e1b846b45573aade17ecab8c55d0abe4d1aab6d56d15dd55be2db85b507765174ab5556d8f9e2ba2ab5c3bb0f8d2b762f385e515b955a636d87c4aacf222c3c9841caa2f1774a8b55658b22558e28a85fea567179420092b2a7cf15e49f38536aac306ac9ee555f8a1e17f2a19c58700de50caaaec30b20dd4dbe0bc936e9123219c2008890aab720ac433555981be53bea7781d8aaaf0c048375555a0e20c54833536f873a4dbaaa9c0df1acd02360bc808d281551862009460aaa31f546d7485b8a6e0cae42d832aaa9f16d43e3554d8ef21ddc6ef554b8abe17eaaa4cdff0fa237daaa1d5432a9655248ee82731fcd552e129826904ce3fa2aa4c25b04ba3fd2aa1d54322de3f44130915aaa87550c7e7826d22bd551e129826b04ce47e2aa2c25b04be4872aa1c25704aa3f52a00d2211ffe09848f44c51800e500261dc0470c960832610cc21075a0e8c61d4c2198420e9469e4c2398a20e7c1d58c2298a30e9c1cd83a918a1312e62887cf189555061ce911aaa7f05c404693dcaa7b01243ee52ef80de4bbaa9dc5d508964fa438d9420a8c301bca3055398baa14daa9bc435084e15c2a9ac65f0cba15c2a99c5cf0a6d3bc626f930e9dbf0c0455d4ebb9de23aec18c8edeaa5f191ca97553190d222caa97c29b041954b60b981929de344b4778911eaa57373c63483ab1ccd54a61ed8534aa4f1d8455b55258eee1de46ec552381ae543aa90caef0fa22b8aa8fc37f25520deaa8ec0090495546e6d595198fa236ca778c31521c13b7e19190d09d773aec88c4edb8a0217f275dc31d21a53ab67568ef11d620c7476d4ead9d763b7c1918eac9d770c6418a8eba91630a2c0cc485b9162216aa8bc50d0bf954563b08b62aa27157c0f0551182e64e0e180839f0ef64f5c9c183368d7f1afc428550f9f323c0c082902aaa1b15fc47f54e3a9c610f2a85c14f0325540e0b8950328cd542640f886eaa0f208ca6c416d80da063a0b3c16d0016059aa82c4e5015a23faa81d2df104d54062cb868b087953fe1f486c709294bfe0e992ff0a6d53f697e928524e553eea688816a9f3010c06154f7813e008aa7ac2e3022553ce357824aa9e31aa41c954efa88a12baa76c09b049553ae42f880aa9d313dc26054e780b64fe2a72d32b0f89538e01f87dca9c30f5c2e554dda9ba3492a6fc64b0ed1537669587d11a51536e06f81d0a9930eb4a6454d98b9e17d2a6bc6f50979535693388cb11b1534e2ad84bca9a3499ca3854cf8cb64d0aa66c56f03cd532e1d394c981aa075aa63d3430f8953160d794c387420752a60c043041952fe3518624a97b01b497746058c0a220c1f054bb8f161be4a5954b98f5a0dfaa37c0d728de12b2a5bc0d7021d52d606b81d0a9670ee49a187c6a8cf06bca3353ff80da4ffa442c88510711bde37c86f70c4952c632283f8a95f1de43ca54ad87b6055c48054ab82ae4fa2939c1ab24e552a640b81c6a94f06ac0e954a5881e15c2a51c0d7286152862ea9299283e14caa4fc8791125527640b9267113a51cea3981d0a7634ec43878472a937184c3b554998c920fd23a8c7510ed5525e04b80c2a92b101425e54938356071aa48c6f50f89523e2258878a91b1df43ac548b8aba15bc0d35489808a0fdaa43c5c70935521606b81d4a90710049c5548187f6191424d547f80c2087a946c4f7251951f641185f4889f1dfc3e24307860e1d62002c44f0009193632687dca8f713942fa547991462342a3bc5370cfa51d646685f4a8e715442555471873a06bca05546f8b52074295dc589257551b62c885130bfd51ae40c81c4a8d317749575351a6a24d821e1c3c303c14c3e1ed85d5261e14d2a33c3a527b9519602283f8a8c71d5c938546182e2035c0c8945f901e50eaa2ec56f03c1516e20080d72876222c21054598b2217eaa2bc5c5093951562c5876707da4cd2a29c899103951460a8818ea89f0f04a25544d8026058aa25c7ad0f8d51264858173116d511e3e387c507321b6c0eb84ad288b228c4145443892a) (ReplayFast.packedGroup 6 0x99c13a8ed49d573aac1378eb882bb0114322815cadcf001cb72c00901e935ee6bd96e51ada1f3c6b556e58fa21f4c6b956e39386271431256e18d5e3daab69c24704920024b6956df81b23182b4bd69719f522c604d88b0adbb07dc0fa8382860b1d6431241eb83d60c12a73c12329cd39fe02d80829cf739ec73f56db8c22092ab6cd5b70ced5b5e0fa824d0c36008ab6acee91d9a09ac75856d38c120832b68c09b048d5b3e32094c09d473a6c751826b1d395b361a196cb8cc20862b64c1af27b95b1e32096c5807a0832b61c6110da51afe12b86be9d6b3a141168eb09d1b1f445fe4e7b9cf63a341168eb49cf708bc73d56c18cca087ab5fc43905315af621c8086ad7729ac53787d114cd5ae6aa48dfc9da3293c3e88a3c9cff3aac73f82311da11d36330821e83df1d3409e81eead6f1984b5ac05b043d5ace5fd8bfd0fa22fcaa90d52115d95ac607d81c114bd39ee1198e7aad5f1b746af56ad8dc63942b55c66504315aa66be8d6f2d4f1f446bc56a59bba375c3e88dde9d7f0eac6a14d7b9af635dc3ea8d709d4f018410b4e7d9cfa3afc73f82231d5539f673e8221044e39ea73ece7d045a3a9ab51c69b0d793b067588ecd04423b02b50c6612d295a7e02d821a9d2b016c10b4e919d223a52b4ec66104353b16b4e969f1d4e08bc762569f8452088475a569d9d563b441128ebead3717acb4d969799ee1f446765679ad2e59e2601cc03182a0e9c6584c03875a0ea4601569b8bde33eab4cc90f0f755a5e2f685f11813036406a8c08ad2b086c00b8624ad27014cb4356918cca086ab47c2c5012607b2764c05304293a5676482af1d295a3602b80f4ad17015c07747158e2a3af632986789d2317b42f882b1056e0af475e8e9100c2025c07a568980aa0b3cb43c65904255a163e88e6aad071abc3328704ad0317b42f786af0cb61c12b3fc09f0e0559f60d585d3038959ee46594d98aea5362b3cc5ed0be22ffc06b8c888fe71fcc4295677918a2102b3ac4cb19ad0cd633287fa86670cd42a98332ace7165c2cd8088ace300ac937566f80ce018425f566d8d5209fc7b546bf811e1afa017c02f24dd59ae21792d28d7f1a7c15882ef0d7e07b2b34c5950bf157be20084d1095538a601c81172bdd38367068e0509a238a21a5c14506960c3a700c4e31c01380e26684d31c05380626b84e91c01383626584dd1c19599e35186ce833701640cd964eaccb1bcc20584bcacc7177c22884f70d8e0fc424a5661886618fc01f83faa96f133ca5b565f8c76190c3d1565d857a0b3c8d855df80c2577ab2dc187076e07923cac7790cea1e528f6c58f00f605840d351db9fea45bc13b921ca34b0924127809b0551287e01f863f08660fe24cac2830086032a491c2852c051ffe4ca897d1246282c3ff8a1e927b24bc496893d127224543ffc0d70ffd0ab60fa81f303ee0ab48f691a50566476a4cdc7d513355966006801b0185595e5e98671170159565c3866f17015866650866f192d3cfeb0c822f045208cc79f5619ac3208c41128f4eac3358647a151e5a2fa09cc7ff5165a2ca47dc8c68253243545968f2825504ce45928f2d17704b64792b29c6af29d95946b28918d201209a490d5651aca23fec1338fd8aca309cc1369176a1df3cdc877822321b5593e01d8088ac9b12fc37f564b8f264382b17d64b2c5e3fa412f8fd4ac5f0994b17564ba016463c12e91f8ac935924130827322cd59267f7825b1fb5591e1d39580ac8b046409384beac870894114916eac831cb4964563f803a003c0655011ac7e59048ff82612021590613182791fd558fe91f91f104ca400ab1ec03d2c77191c10654778aea51dab1cc2f7079d58de40188d6aa0f15d4a8356358716241a08ac0ad022958ce27a85f6ac3f1d84b0f56319f6e096c7d94ab9816202ac55c562f84ee457ab16c043258546a6107839b047246a2b15c0fb021258a6a3e81d0983f0e741cd8c1eac4f1a8caffc6472bfe0832b12c09d2881588e40688190385588694d81c8a73f15fc0b8939ea8eb2064a3a561fa766055c8d0c8b310ba0cb28b5d16b234209648be561d9fbe4684138917cac371abc1244bcd8faa2f32b0cc22b2295585e1cd820f21d558562e994fb2925584e17381fb219d36a66d48df506023752b08c173241b16049cf515da2ba483490882532305483612c825f22d947be00c816aa2bb47bc8ed826b22b90ab690682ad057e46aa906d20d055646e2b07c5d3029e4f8ab06c09d2b82030a6a0cd410faa34fab05d33502d558262bc9394ac0f19c49f356058ec24f9ab01c64707215806020816aabff00340079378a8ff176405881ca839b1994a3f41c3838616840e655fd8cba1e32afdc4ad2bf316742fa551b8776546aafbc7c90f961e249a155f5a6f24d0cab555f387764f92af8c0452bdf025c06255ed81360312af5c749096e1d0aaf4c0470a85579e023804b0a79579630a861b0dfd578e307800d0c42058c3b59336abc3182437f55df843e1e2433287ccabbb13ec6d145a39052228c41385e901ae100445b85a3095551ae41280ad0bb251aaaedc58703255766321876aaba74cd4ae99336abaf0c343ab87550f8d19263b586490a79575699b93350286574e0248162aba316d42db8380ab9f02b4270810eab9b15b40c284bf08b2008a975c58b25d5572e2c58444ab93)))) (q (q (ReplayFast.packedGroup 6 0x5f8630386fe9ee716247b957c7af8e36babefc591080a13ec21f48e987aa23a2b98c1111006226aa71c4fb080a1644a719730afbb0f6c6f857db89ce02bc35b8472afb34ad4088572f8bd25cbabebc78b0f895cbe22580d7099e5cbc0e8854d11722092beac5032b554d5631d868c8fe307ac02987f08f9b1e243e6408d82e20234a05831726a95cd626680df2e695f4e26680df03b25114b9a57d1914622ba9c5c44b113a21e42a6938aaf9f183c310876aaf9b1824364824f0545526e303949aaf97499c0e957c98c1a187c3b557c78ec23982be2d2e9043d5f0e30686150d1d5f062b897710f1a5e163039784af7f185430f878d2cad454e30f861b07ae454abdec60d0c2a1a327cac61507aa186c1eb8f94af770354ad057b980e2138433a930eaf6f183c30b868eaf6b181ca9e57b3800e031abd8c0972b455ebe13f86d4ab47015c0754b0f8102568a52bcb0f00e2295abd6c3ad205d5eae078902a8c9b012c32657a988961004bd3c8b711795e9630486110d1d5e8e023820aaf4310e434a579f808e58eabcec09701d55e6e2ac9334af33050c1885797aa6a4b22bcac2170432019497457938d6e0ba40578ffcaf230294127459d8812201a23bc6a9049911c6238859d08ed5d1e1da97470bf55e3e3388cc6af1b01ac439578b8e0e19c4b0c540d885a5032bc4c6a90d9d5e1e31e949b0d1d5e1630886ceaf07182430c876aaf03015c041540f8772503abbfc7790eee32c2bbec6090c321da2bbdc2e724555de60b894b4aeef1e2c3e557758ab2172abb9c6430c8a150abb8c60b0c321b3abb7c0e702655db604d80c6aed721641965769990e1102bb3c60704155d96325820aaec7190c3b454398dea50e2bb0c827101e5512bafc40d09895d762f68405100d5d6e1dc83ceaeb31384babc4012e5d5d561da83cea873238cadd85c508ae1a1ca1c5753876a4a3aba8c4cb2531500e1ce9402ae9f0e84b64574daa2a2cf2ba5c6c50c495d260ae8440ae8f1574a255745880a038aba1c05b010d5d06b208872ae7f130426284050a455cf63b08536ae770e24b9cc23906c95cde95281a6ae6b1b84ac75733800e002407557318b2213ec98955698eea55a2b97c44b01ae0744a2284aaae5b45e4a6591e6a087415481e825b2085595e1ea85290ae15956b2b86752ca95cae05b80bb004550162c7815f28095ca6964863b2d8545ae8b5972904d6094c9045729a466097c8f451a1a34254e2b93cfff0a623e9a900d72704e2095c9005727a44e09948f057258c121844349414982f60522b91d21722e609d4913572182fe01a2b81d217244214c48544f598ab63d62b7fc40900d14c3604097032dfd25de222843f0c7e1f724afc0570072021a4aec5250baa22e24aac95d12be008a4a9c95512a6008a20ed30d083925d64ba897700455c7e4c3898900455c760bf8079034d552e0f181e50b6e552ab8dc4ff286d5c663c58785061d5c5e2ad85f6ae2b054c9f457138a0617dc2ad855f097e5c462e381deaa531754a944b0b8ce219bc585569583e65a52b50c1f32d4155f60d7957ca7a317649e8550b82e6542aaa2c58727853bc62bb8ef0814316cc050530f8aee4c3a9f4c57727d149f631d927c91fb07d447e4e0d9c023832701c4d71c0551de2e79476a997094caa24c2382f2532a610cc210f6a308aa49c5d329255c1e2f79706ac83196cb2056338bba58cab87c17d03c1265604d8994ae1b00f496155778b0e55da1e1c1870785238e2f788e283ff07a40ff484783ea211ab85c17d26ad3a4e2c48e92ae131e243c2934326561f22403c527100d12e62e580a1814212e27c2c44b1f0953d603794f4abdf112caf757078a520f542cd877f0ae15c164d78a1b0d6e290ab81c6150c1a1a4c7ab868ea7bf0f4c1eb93deae0316242ed9334a2af0f4c1eb85dd0a1e12527b6c3d307aa185430685910a2a1a3c21e4f4b9eda3d2c115823122ad5bee2ee85faa3af0f4c30f860d0b1e1dac99a51538f66172a7cac6fd09893db67ca91d70446466a7abc5172df521ce79f8f6d10e6454c1168f56adff0f4c1ea8599088507e60fc962f04ea59221b9c3730b955bf641081caa9a3469415052ff8bae4bfaa42c5ef0a520f543c594d094270e94a424a099426132c26e8a089427284c2688a06adf70f4c1ea96f98102166421f56f78a0a46caa83d0170f26404a8d9c3d707aa535a7b6cf3f1eda45dc11191b2aa030f4c1ea9500a80706bca83506fa806189422c906eadeb163429e55578b3614a41ea878329a306042b8506f8fa6003c294802107aa29344f08a4f12d61dfc98185ef0ba60c44501838b035a41bc2c685712aae052c0b181c7030205f440b89ef29a22622aabc77f00424c0c1888a0312d641bc2c689e107a614f4aab814f2de70d544a3506f92d62784007802102d628bc0ab906f06020d444f755578b6a1f1c1dc955713dd5bc61c581ad038d5bbe9b0929b27355bb60b8920cadd7054c0a7895eaa0f541c0e952ff82ae06ac97f56e99e3e088c83356d5a0de0c748335403947a189276bd0a7210e088484a44598faa28f2071c0e308b212fa76ad6670d9e1a943e24ec7880217642c283db02a214d49f488a9113a500a749c5db0a7933f606c8a72952b2a5467e80d515312a5606f80d715293a467488ec71dae0b247494eb99d6a3b32755d6d51d56) (q (ReplayFast.packedGroup 6 0x21fcc588200b1af635c1548c53053d635e023871f04160a9430498d5813e093ac69d3b302ae22cc41081c2b137015c04294cd801203ba15dc2b3057647528edd1db313512e625c94cc8843152c2a88420b1a31ac412658cf89de51dac66c389060207ec8bf46498b1e177c324853e85ab083c16a440d897a130420680eab197004410d58c98ee25bd43b558c7807a082ac62c22f005d630e02a82b50425476ec6191db04ce09a480551dbb1863ff413991dab18709d413b826b1fe9626ec61989b1fa209e48ed589b84de626ac61d1791fb609b48c758c1a1c2419c29890d6b17f1ac41244461829e240a0acc46102b162f62f285d1291d62ee0a08162b173149c2958770a9eb13b4a7a58b789ca51f4611454d8ef24e92253c54d094e22e2c5ac77f255e50642da87370f895c4e1df878b049e1ac43e2490d81d25c4c2d985b7097e16962b681de8aa71d14258c63b0d2503ce2d585a501e607620ebc1d703aa15442a985a90b5612c448687baa763112c26780d70bb202b40d581d1306e2094414889510024ec28e8c3a9041e4742c59c7ad0f89526e3ce863d29361a4ac58c15307c562be013862908d662b620c83e0b1570dc438158a982ae0e3c7d45635835a58d2c53c51928311ace359824ab0db0544a9f537181924dc2c32c15112055e46344868326855c7644e926730d9151e41498651146151c257546f81ae499c44e988107321f2c36d946ea53b1d9c2c6929c8f2b160c3ca40a18b8e028293ec59724f954ce2ba95328a6715d429943078f0e0c1aa94c5772a51257e08b895e90af1664b8e43498d665e42066c34906e2033442b824eac1b149cb0655e3803e578aa9dc4d32a75168e26a85a28953132425455c38ef6570aae6c1832b9952ae2bb94aaa95b15dca5654b38f1652ca985c4c926154c6ec1f931a9d8f13347635833b066125ac51c7530ee1357606b80d51ab959ee26c98a32cf560de06b9837095962963d6844eb1471364c4058a18d06101c21e589f8d8e1d22afcd2eb1c413d1e26c80d70afa236420088cb2bf222747a3589d854a1c7c14f589b84e23f52544ca8900de331ac4cc0470419625e547806f19956256296852b061d624e6d987d31b5d62465b4988f8fa62dbac46c7d31cc1622e72887d31ca9622673987d31ced5d7e228975eb10f135c06f86e130ca075ac42c58d0a7d620e00b801d07aa03ac25f5881913a499c06b941583ae07542a894148b9f15fc2e7574589fe5d12c3dc68730f561fe2af834cb0fb0b7c089587b8d021892c3cc7611a71538629494e0afff4bac5aa54e98dea53a2b9ed7ff1c8916763ba859c8b9f173cb9e58779b9e1d846c245338b9e14cac3ac45109ee126ab32c6db0e8d53a622894e8acc7149c2f6845109ee5994b3153978bda4e5a1f9c3f30a7961ce06f8adab0e31f445b7586f90fe236ac36c0d728df51bc2a884aeb0d70354a7a54c3835e530a279c45109e65252afcc82924ce228c46595f9095561a62f6966526c55fa626c85d10bea232c933889d28e551ee2e8947aacc7598cbf453638c4a4a9c9b158678f160ee43e554738896035ca3958659052499c45188cb2bf5535e22884f729ad530e06a94c2b0c7114447158618a0a535ac2fccaf0ce2376ac2ec38f28fd243e48781d8b0b754d43475859a67a4caa29bc1510a6d611e0539846b0af003400f8162b03b0e34c0e5709ae121f1ac2ac6450fb9614e12f90f8b0a3050c023816ab09f09dc8894841918e2102a0ec53d283a4cdac26c047258523b645d88ecb09704ac09a84ff01e94a962cc8161254961260fb81f30699611e0958135019e131c25558458356053ca9f5843844e5a4ac20c0cf252960fe0fb81f506f560562859814b07b1b2c17d82a8883f1004264841ea74b05e41d393a4b07719143219334867305e41d393c1041e0ce2c1cc04102c960de452882d03a160d61d097d2b05f134c20080df305d60ce32286d0a69313e49a458318c221b42209c41311690df6354837cb05f0e8437094ee8ee710043b9582d82e24a1c0e8582b8a160f9c24b58298a2e10fac13c511026960962608dcab04705c40bc8b40b0432fbc5eb83db17c15f766f297dd1bd1607e56f8acb07b62b52a40d481092d44e634a9145224e41e40e085311f8a44e42429488b03b176405881c8b037357c06b8aacafb35f640ea58198a221262c0bc5110261284e0d78a12afa302ac0e455e780c203aaae0c3db2fa23812952c3ef254a5704af3804ca9073b6c37a85010b6616d425e856b0f893816264948299ab605c702867519a9605e338866f1985605605f8134ae2f177427a97172835604e28a86d8b0231d2c2e5580f87e25c02c06c097026960263b685c50b6a1d441f89808b01717142da853b07ce1d44c04c6430929499629e9265266d601e0b881d0b00b145c3a4549d81ae112ca4e81c8b00714642ff57ff8ec2368abc7c66f2f1d5f9e0bc84012fcd5f46be897feb0030f6cbff4de3996619c46f157ff8af2175429957fdafea36aabf3c0d708965f9abfdc64507e95fe617d8b0eafef101427f8976afeb1d8472d57f38a021b62b98c4e7015e5cc4bed57f18d6e3f1abf3c1d7288a5f9abf7c3812fdb1acc22d57eb899e4a62bf4d2a70b95490e921846b200d5f7e03597deafcf133c25554a389c2112ca5157e58ac61f12bf1c6b71535) (ReplayFast.packedGroup 6 0x182430382f7302a039cbfb930d0b421904343863f02d6004c00c852d0282087c22d85670f7e109c09989510266116c2f985e10b9621a43d94951ae1603d2434d5f301e91efe2cc81a7028214b40a5834f0be610fc26385712bfa17842e587bf0f4a569c1e783870c2e1a065e68bfa8c2f174c30b8c770356524c7298817103223342fa94d90a8a62f47174617a8ea63e22b3ce7d2d3502860408599034e039c17b98152a7a082c05084070886198434085670a5a05aa2b3d5350bde39f4c7885668143082c04082f7302a16640d380e72fee05ac009801901420f1cad3861701ea4f12430c1792705185e04082f7302a039c1a7821f0b32069ca9e814b0d1e21cc22084c710c2029cc254567b1e633c2050c20b05ee0284150930d0b4202042cc81a701ce05ac0a08143302a54f4296834f029617cc2f0876d0ace145c36284410c4a19b499e86171d1a2fea30bc5d30c2e1f44a8c954d2c0a399a30bc76d1d7636c22b3c68f0d9e110c35386a50ace172a050c08105ee60542cc81a701ce05ac00c852d0282185c1a78013043e082c98685f30b420a2c4348517278a25dc2b385e10e8a1abc0509363049d21a6053808105ee60542cc81a701ce54f40a5868f10e61104263811b03be218640e8cf731f206aca86481d97121f545c346178416020417b98152ff20aa4bc4989c8b43039c04082f7302a16643078617001a007c3ee83ef02d6069a1f7c0810b3215b4ad698290d1d039e2d082f707de4f1406797f9014e145c04080e7302660541a7881d10c221a44b889c9131a25440d58779067226c2434c96110d227b24b0c62103e2183c0fb876b1d7521a61ca89872b422802430c6210c3a07c430b860f03ee27ac4ec898512ce06ac0bc85d303a23704412814b103255541c381c8903b0d3c310861d03e6185c30781f72e1603a440e89eb13b227fc4cf8a171442270418084cb041e46ea40ec0e905ee546cb85834f0c4218740f986170c1e20744f68a0114322684b718a2312d2132c107838b238d2076b85834f078e28044f686210c3a185c3078301055a5b8a2d0c2f707de4f1406780e703e607dcc098a37132e25841a789d313ce16844bf970b13f226ec1c58301041e0ab41e391b68b4307d40fb95a1035605e44fc839506f60ed41cc8a3f03b226ecaad88f487df020417b80e730260fbc0f881f30c2e183c4cb868f10e50fbe07381f103e6185c307808105ee1a3c439899b133d039e986808105ee50141f7972b0b420d3c42b814b017602dc47480a730266054073886117ce21a440e8bf29137176471b481d85ee0204c0a83ef014e5014b95885702960d3c0738861017602dc47485a117ce21a4c09808105ee605471b81ab01020bdc2d0834f10ae052c05398130bb2071440b881d24ce22646eb81792782074406797211ab6029c1a7929907b263bc303821890d315fc43481ab11fd21a65f08bc30ba202042cc8bcd0a2e10fc1ec8ba717d22e2c94c854d10d2226a5f3c86101ce020417b940507de5cac2d08857069e052c0539813302a131c09980cf17ce37246e081791b96132c6e14dc997c2132c5f44dc18356508cb3e4be79ade375c6768bf3074e15340bc81ab2b3d2186073808105ee50141f7972b0b42166405d80b711d25e1c1a798130a4e6054945886118e231842658c5c90c30204c7d8517278a01846218c271826083c7aa45a189fe5dba073c599010250141f7972b017602dc474978705ee6054073459d88e6514c0e540e7869e149c04085992516454407397950432198473d8cf681cf05fc05380810b325bfc067811b01ce10fc36c83d919ee218473e859d0b4121866e08dd51b92132c86c910f045a3cd22d0cd7902f20e9c9d2886110ce225441581d90b4206ac5f38bf12ea22f7a945c5f101ca5e54b90515182fe0d3c29380810b324a2c6208c5b184a083c8a891b1af2a08643308e7aa2a35bfc08d80e70db2317c63784cb1eab3d548a8822d23610fbe040940505ee60542cc97f9025604d4263851509fe0fbcc7b83c727ca58a463b834f1bba020417b813509fe5fe4c0a817931fd58a61a780cf2c5263eac80d797054563dec4e809f11d25e1c15486a90d9e0fb4bc292c908855e1e643820b0c82110ab14d6292f0e60d63ea8dd6af0f05e4bc356299bb639ac0bc9628af0f58a45f981ab320158a65d88bcd8faa2fda5e0c16f02f2069c0a58dd728ea1f545e043ef810216641f791ed02c21504bc395ac975f60d45d781ab32022ec60d5857f0ba658a25d7c1cf31ee2f340d795a1183e2ed45c98baf2fa62ec2c80cd6f074e39ac72697d31c6d51d62bf85d328ea524ac1acd411b962f0c6e18db91bb606acc1a58ff9bba35e41d38e5317f638f473998fd83565f4ac7dcc7131f31f5463a58f7976656845e558f599de33c467598f38fa633e2677d8f119de1f3c67458f18fa21f5467a57979cfa5e5c43958ef8102166421f84430a2e046c34786612e4163b6b1b8110b1d70f040da944b251e15bcb7081e6b1d31c7c15292c2b1cf55cca8d98e2b1cb05f43bf9346b1c70d546d858dd807a5e2e320820aaa375e2c1a7951b1b0a5c2c65298dd1a71638602397ccb1bf0e5c1e758ddac2e362ac6dc09f048d5e2e1a78ea6ac3314b4293816a9b235e2cb0c86751b215cde2c781612e6d63660d78179073a0762c58c6391062))) (q (ReplayFast.packedGroup 6 0x162ca3249f993f22a24039806d158d27e652b8b5093d7118c20b83e093b316542ff49d38c764b124e4c2510da5270630c86d089e31c3425284f0932f1cfca9b8694868b157c1a2899693770c6c18f90e0936319841a8821886c3267c890835b06c243e24cfc35b06be43ea4cdc6cb0931265e10e821f00ca15c24c6c1ab06712616219884492ff25fc88a95c5206525fe4bf82bd059e43924bfd02b056e409a4bbc9770e2e1c848a34977a2821c2c89f497180220024043496792ce41b4833822120d1259e4b390d303823eca4b3c95103823ee41108fb492a3442c11090e8862b259c4a8896106460c5485b496792ce25c48c9831f22fd25c618b83252309259e8439089063242424b0c95121660c748604951864e0c8418d9238921b61c45b548e98022002404148c3ac5e592413c82631f9d218638796a290b3069421d808a90af1e8421a86948007084c00181ec81430bf405093be908b18fc34947e58b0a4dd203cc59911d2008c03c843e8fbb174427294088faf22e448487ba839754240e547bf80ae56f230bc1b103bd168645595288ac3227493381ab28e51166281890c884f02042cc85df07ce4bac28592a5087e057c47480b92869102619d830a87df2b0476f8ab2848b101c22141fd803a003c06340e78b2e164c29140db8026006407740b781020bdc07380db2e160e5405b812b01ba0ca4c2540dd80121efa05bc0db05ee0e541e783b5073255940fe80dd2e164c341a780a10b42039c04098150b3202ec05b897f2fee05ac194819d084e03d42968141278a1c0420482450eda0fbc38f820b0c8211646378dd51c9638d45f88d6d1cd205e4c7e4459affa3d6c73543efaf2e0a82122c24506ea265422d85e107dd10266778cea87df172c3b68eac8653001c009816b10ad07f606d8395261a0d3c2d080e701020bdcc0a859903fa0ca442b81a702f60c3c30586130c320fbc64387dd053e00242b0432981020bdc07385a1261a07f409a84ff02565fe406d970b069e60542cc814324e2182c309868f2a7a110c20496e502d507f605d884512fd036e06d80dd814255946d540db8b32020417b981501ce0d3c2d0930d08b225fc05d816b0026109c0a580a1014e254430b956501b64f941e380dd12e237546fa8da917e225846b640dd9b7e2f6c6f389671aa9036eab2834f0142039c04082f7302a036c71a8dbf17b631646f395311c59036eab284590176039c2d0930d12fe05ac09b814b05ee0204c0a80a1014e25442cc97f7069e25dc6378dd5146a392c51c8df51b5239645f88861035e17541c587b50396205c40d926710b263643eb832901ba036c46181fd0fc925deab2814b014e25dc6318dcd17da37b40d7936f0bb20e2c0e5881f10cd25de04082f7302a02ec0a580b712ed25fe040859910ae069c0bd972a92ef1d842bc95390cfa23ec454889d10be559404085992fee05ac00980f5278a25dc33894af187e371cb9a8d4092ef31b46f9936f1ba525c62cc80810c2e4f6c0be95f302d654940098141084e077c08d89710baa1d849f3866d2ed23cfa4b8cdcd17da37b46b08967860225861c5820f236d21866ea8df51cde21845f849518b32558c6708cd319d62e1464f8cb90baa055c9d9838b035a2076b7e88b28c2f0c2c9998145034d116604082f7026a145409580cf2ff24c341a780a10b4260542cc861727b6215c7ac81a702f6116440e97870012612a40ec81d042e21ca40ec42d103a0134a7b82a288b3303422c8cea8c2f020417b81350a2a04acbfc930d069e02842d080e7302a16640ce861701ca038421398d7078e4f94b8780470b862544c808cec92a31db4144824f0e061824308868f10e633a467597fd1eb5185e30b808105ee635c0954869903a0aa2213c21f2f6a109a30bc08105ee04d427f8515098e04ac06797f9069e0284c0a8599070e39b46388bc1175d11666558c9f2b4232e20c0c459146502862d080e701020bdc98680a102f605fcb9597f9025604d4263816f0ade05f40c080cf0c2e622463b93011bfa3774a018e648c2f1f5463a8bb117ed0286073808105ee60542cc81a7069e052c05080070012002c05d804700925fe4095813509fe109c30b89510616159c79f88690faa5f1c71c8e611bb617443bc93e690d337f47398ddd1b6238f4180886923063dd411191be90d31c8c7f9846b241d185e04080a105ee02ecbfc98150c2e2076bc292c88c2f1664040834f0142001c0d38049084e0bdc05d97f9008e21cc2b3ccf70faa33ca2b0c08130965c2c1274427843a087c330844281430d3c073808105ee60542cc80a1084e159c30b98550e3e1b242218561043a5e5c40e47bf813e627230bc567084e0bdcc0286808acf109c05086090c0e020417b98150b32039cbfb81a702960d3c98685a102d6004c00c852d0282087c22d85670f7e21a4c0285f30bc231dcc448cf7035617bc43985cb190e1e9422084c70c2e0e1c1e783993096029cb3e88ff102e152cbe548698e3e1b24bcb8cf68f7f02040738599034e0284213816b0c0e0d3c009821f0a5a0bdcc0a97f702961f543df871f0d925e5c67947bf8faa0bdcc0a98051c72394473097c7099651da2b3c14105ee566c9f281df0ace0f1cc6b811b2e91159e0a0801905ee566c9f281df078e635c127811b2ed20a82213c34f010216640d380a10c16) (q (ReplayFast.packedGroup 6 0x54c2e74b1daec2532254cc06d27c52a562eb96049227059c78f42b999fe0d3c5908d2919fa244cacf834f18fa161c6908c1d17224b943c583b9281e31643e585b505722a646888a952bf50ae637a82ff18fa4aec2fe85fb28b21db425b88570116346c15c9145163a327a5c8c1710b0e31f454d806d01aa5514c16880b0356499ca648b909a430edc98c83971a424c8c1e78edb05fd244eacf89131a52307495d8d0b1a464c1c5c74cfd99fa34a4acf95652abe4aecb168c7c92270edcb2d931926460e5c489562d9a16348c68e8d1f02a601cc33a84c9261d33f6acf834f1a5258bcb1680df19f958be2508c7d2ae60edc0c39319072e552c97693230bfa51641e780ef01160bfc39f800700c21cdc9618f4b0dc634aab16c4a101e258b4b1755fb80da57eab17c58718fa2a6c0368d192bf63072b16c3b1077e3074bd68d2aab3f0d3ca6e878b077e0ee43e385c92b3d57ee0d7982cab3f34945908d0b1a320f0c60e81712b3d23462c0806d05be136406c81130ffa200444e88d12bf558a628686d8abfb175cc324f3f8bb23cfa2d0c06f0b414e261809388abe3131c3a3540d835e5032af4c1ab2a7d57160b88a88ab5b1b8c91c559fa41a2e3aacec549270d558e3b2932aaa3717442fa540d811a4e1a9dcc63b0e5a1b42206c40d01e14406242940c88ff011423f50fd8c7e51926c7c127090a032243ec571068e5f1243ac58f266904e643a813904ca0964a8d887d219e08147dc4c9d86865aaa43ec3cd10eb1ad4a8d94f728a60cf602181ef84a24b0a09cd51b0d6a094486681392c5a514a09cd56321fa363ca8d90cd04a25274883863308224b0c1028391000e002c023803d1f6e181c305864120d63cac23591010a6221d443e863102724ee48838c9d0456438c10f832f067a07bc87b4c9d993214ec64e4875806a21d2ab1d51b219a556612892c09b1f546c86682511b1e081c8804d8faa364334128984d2ab23caca8d90cd04a24b0487e841920d658b47db846b315e21f431892c3001618041c891070c1614c46c793b9863e43dc187832f067a438c0298655045608526c7cd8f1b1a177c9dc5559aa364334a9ec2512e1954e602c819f010554c600880c2aa4f0274061423b84761ae2a8dc6b529de09ac12f83cd21e9514ea298fbd1f6e098c7e354f7a19a437413190d2a9df53bc13a9852a9df440c12d9128a99719546df4ad195a202c453454798f461e0c3be830ea7b74f6ca3c94b7a96e433413990f8a96f098412e90d2a7b750149ed4a51a96e02bc0588a50a96f29540558af6a7b74f6c1e69452a93b192ca0ac25107212f7ea0a80ab015e2f7aa3cc3cd27b551ce128984ca8a7514c88182612251514e13c826521f150d60588ad4a82b2b4c0588a6aa7b7500ca0a942304a2580c9ed5423a8463edc1298fb2a84709a412b90cca82b500c9ed90f51f720974867940584a2580a33dd86f0cf5500e12880c8a7b709449ec80c9279d4f669ec827104ca43d29ecd10304ae444a9e7cfb91f8e09647db4ead835e3ab29e5c89f104a505291cd2392a514ee602595e8a5c70f0c2e492e2a70701bc26a810ea6eb1004225984725314dbe20084d5095d4d8e2e0844ea66731b469b530d8efe4ee296fc7a71b154a960a88534a5170e8c52b523991522274702520f8efe512a8dfc1b50b9514de2eb8536a377053c8dbd3d9038546164558536a2ff02b42b087fd296d454601c80852283004406250b78bae05440e25087836a5672832c6e30f7541862ec80ad2fd541763bf944ea0b70b949e74f7581aa3d561d681d49e7f06ac05684cf29393c6e2b088169dbf530c272947c9d9309c47bf410d819e0432756c1532a7d2f9e0b88be69d1b18fc3d14e6f8c0e196c3b887a29c97392c97584273175396696f881a9c97171c2db850b07d602f424b4e358f4e0e8c3dd4e2f87461b8c3d387ba9c5b114494a8405092e045c21f4df38b2e11126f6c4852be1305625b8700980b30141d083a31829301660283ad1981379e320985a9bab192cbd14dd38efe553c9574dcd8fa633b26e4c62d3159000e32c869f0586000a6dfc2132cee19da6d4c1ab01ae60b26b6c4d51b521cdc6b690609b53419482e84191e3535b678a841920b51f3610c96ab0f9935862ef83e709290b5616f82d49ab703e40c840998132031200dc015003603ba6aaccf1186d30ce0fb81f5070930b661683db186535066d086e11a6d33c663b876118d133be7dc80f91e5933ae0bf92a0997332e48674ce184ca456a669c607306132e687a825d1f71327e576952715bd31bebe38e7298db61e46b34c638852021a62cc3bf317e586c3e24a3f9c0a15f42e88a3e8cbb1974a9a842507f6163434a4c3f8d221a3c3c1927e8e2730fc389924b0e12493261fd24f24a61c7492a4c0d981a551ca6591dc981b45bc8c7825922bd2fc62bd81ab02ae54fa5f6c0e92cb52f9e036857b250e5b225edc5ef07721e2c2b885c10f8d2f063779494975f100426a80d729dd2e2603b8081033e52925c2c5d727952d4626d971c958f00ac7648efd24dd1b9e15b86e695131004aac4a57835a0e34b9c4a3fa8f217d2079c5e90802037c07984a8947350ac3124a3780ce086a51ac6130ee128862c9877f0f45232636386248b43054c2d0460587a21812246c48d1191285e3bf87ca93ff5dcc2a193370922) (ReplayFast.packedGroup 6 0x2402594cb29160e01bc6424b2980da01c45944b259a7e4bdc6b847eb8fd60eecb5447eb87761fac5928d33165a2ea2699cb2507662e5a596c355164a2bcc2aa8b2514be0edc5928b950ef62cb46948b7c965b0e64405885f13b62e4a592c3b3076e0eec1aa8d431a8a2cc23f5c7eb06aa2cb23f5c3b31a9a0edc69f8d3307764a6c6b8441f8bca107a2aac3bb1afa2c949978d6e883f132420085250baa0f6c3f588b50aaa225444388a3083d4cbe2f3932f076e116495d95652abe350c6af8d671aa6355c0b9877b0a4a15ec2ea840107b61fac33e92a5174d4cbe9978b30964b4cbc5988b2507660eec6a28ba6a67f1f443ea8d769a8b34e46a795111af92c961db83bb1a8a1f4c6ed82fd076634f49978d2d078e32045928b95071606b42e9960f22165bbc0358227098e04cc75390e8a65f0d541d98d4f076e350c9b18d3707764cfc9978ba4a6c734e499f832b174d4cfe1dd933f06aa4d76b538d7ca67f35bc99ed2bb1acd4cbe6908d7ca61b1b2c3a252f7965a34cc94dd51117414a1e7a28227229d4a06a8f824b0c320c3a8dbc401295546ae3d384a8896712cc38049db82e6276a8bfc4cf22fd11ce4498472a30b010499f81649ebf14042ff441f883e01ac9ba488d82a2175c2c1888d279a1e4c8c24f1b8bae1614a0992a4916f1dec1d484a88b4f168c45b85a729693ab628094189b9306ac78d93989a4f16149ae4d25815a46da682c8b5115260023f2c0d709aa10040b8945f0fc907660b880d51a0a0762691c55d0f89347e2ee937a9a3b02b47cc4d198a06276268bc06f28b534562eb93a0883b15dc1ed84c908021072689c0f726e12c6e0d580d5163534460d5949325e2074a687d29b27a121b63bd87a727ae21b43dd4d0da5020e12685d32f032134260b988f49a0b4ad4a7a4d03874a1182680d2bf03fd33fe2e898b6983b174c0d5947d2781305eab388a0964300b46e44b1b85c602b4bec4b1987725ddc37894b28d0f1a1cc4f49a982c614f2489c0170042062cb2b48ab83a2232c2a585f485731dfc50b94cf0f8d051615c8913028a26a467f8c7d06aa4c0cab98d0f1642342c60e8d19041e0e9c4554a9ba35a411416091dc93530d4415c414585720d4448982b918fa05144d48cfe952f0f6c98549a98b3616342cb8573260655c44d48d0f1a3230746918b2107363ab24d4cb191a02340c60f8c171a4e34140d78073250e4f720a2c2b91226269c0a28cfe934f17bcb5593632f29051615c89130efe4c040a2839912260ae41aa83bb1a1e31f41078d191642342c60e88ab86025b241afd55b066505160a28913057231f490795d706be34246868a9b1a290d7e90795d706aa1dfc3e387a90b9216d450b86db0bde0d7c4d489a71a2e2c6c68186f50de24bdc995930d1a223d7c325875b11a2344c54b88ab05fa5e321afd20f2bae0d7a5c7c2fd079d23be107962e86bf343c54d8d0a828b244c2f782b918fa4c0c1a88cff1a1605142e087a9317e0c341af879f2f2a23bc6878d191537083cb2448ef878e0f2c54d435f85720d444899303028a1ea418698bf0b82342c67f83550bde0d7c50b83c707962a6cbca82170b1a001c62892c306290d7e15c83511226051467f96ab0f820ae41a88913260631f468796171a31051667f82b90e0e0d4448993030efe31f422787c7193a586c1e383cb1536182c309852b0c320e4437f835f11de0c2c009800b028a2e3cb3987a110e52e3e3d193f30d210d7e15c8a9b0c160e446858c7d05c20d44489930306aa4cf43ad879d0eca21cc0358b8f1a1a0d7c68a4b8f964222ac6914a9b857231f4170835112264c0c1868d0f1a320d7e10791a3235a0d7c8d548ab82a622aca99404980920fda489c2b906a234941aa8a9b0b2631f468e8b8f1642343c68580730b0a05cc0a78195101a19f448985f92576347ca948d2292272e3c5908d0b029e347463e807301164aec4894a9b9a4a0ae41aa93150a0e059cab280c91a3e2e3c5908d0b1536053cac1540d835615ecc364d2b87561dec0b987a706025032692cd2505720d546958b2105720d446878c7d02e6598ca6e8866acc723d467f54dd90262e3c68591b98b02542a694c58119fb05cc9e14b918bbe598a4d6d5a7061646e23c8d3a52ab6308a15cccfd05725372050c51701410ae663e82b91a1e26b4b4d8d190f2230741dd8cff2cee585a3c8cd290572343cb4d8d1919fe06bc5c88c7d0572343c3c88338ad3731f43d6936b076a1f3467f8c1d041e0e9c8755385a70a0cca333c2192d56199c3e54b9197222e3a415c82b28e12e4615c8cfd1a1e53745c883bb19fe307463e81ab06721de46944b918572343c5c88cff18fa083c60e83a721d65b2c8984b91935a569c5c8567d83ca078c2b785c92ad559de10c8ea7042e18540038446972333f4a6e936b1722348c29385ef05720d5c1cb858f2f2a5374b8785c90f9205f497681e5079e55bc63e91d72e6e008c96195f300ae0bfc39a90eeac930c04b17c39b237158b63bd898cac0b13f4a4a4b918572343c5c88d28ab3f1de44c654c98ef22a52987c38b2729349e6808179182d34869eb81ad071621bc40f8b849a3701cc0a8930e99fb2e3c95d82b91a5233f468d8d0f1722348a68dd46d18fa19d468e4cfd9a522e3c95d82b918fa343c6918b910ce2349a5c8c7791a162a560ab8a948b9f))))) (q (q (q (ReplayFast.packedGroup 6 0xd544b283bb06a227a44a0800f003a005c0428a0d00de03bc4de80d907363c424b2c9410efe17bc4c081af01ae05c40e88827101e259436d9867122615cc9e1899892cb0d444a0898102e206bc4f48913073a165c5d78a0c92c706b42e9936101560e34b104953928e25360378a0e925344844cf911a8a7b28940dd8355047214f4494894113aa258ca88835113d124a651281bb06aa08e426c89e1128e289cb77896a8a7b252452084d912da174c4a6423986aa06ec5128239144e14f44a48929148225b44a1894dadde278a4a1c4d109ae28449978a468a7b27840dd8355124e14f44a68a3c8a7b00841ac861f0622003c0b1853d06a2186c311801d0c2a183400b8935127e24ac180815720de250c17e824f043e24c4853909f055642524a6c02106aa003c0b1853d06a206ec49396eb12ca00841ac861f0622003c30d8623003a1854306801712a60c04994894b20de0eec10f894d041626ac76b453d8efe17bc1e9858d0a7a16d43e3956b0772244a4b2ca250376289cb7784d726e1129e465933c8473129c11c896492df0d444ba496586a226d2253d6f3131e25bc11c894f0376183430a86230c3e186c51287a70b021dec1cf8a2720de25940b985e5035a4d8ca0488cb119a24143dd84a7116a28c43eb8e9e92cb2594a8889d6931f08e40dd89bc92df5bcc0dd8a3d074a06bc0dd861b0c3e188c30a860d0b024f749338a2720de232c9b885f484731ed41aa8a250c361854382892704720d4437183590c3e008430a8017062624d410f898f12de47024c7c20f125d25be180893284731ed430a861b0e0a007451281bb002e263c07a86e3131e186c1ac801d049e4414819823901be571c4b782f72229263e37183a31396263c0b989ee93970edc89a498f801e008400e8017131e27a44e5920d12a5263e1d1877b1c5e242c43189db11ea263a8d4d06f148d3f5e8378964930741bc4c148c3828a07e60fc88c29a6734cc8b8916104ae3f5a8a9c39d073e262a68ec5d1089613642f281af01ae4f2cbf48545117126fea3e94a693570cbc30a8017043e0d6430d801d05fa0bdc4ce824f137e46a44d54a31801e008400e80172e3d289e51e89098ba625aa0ddc355037522f606b8d1c83774bdc51781bb001e008400e80172e3e28940dd8a27146225ac2c99573277a35242ea8525089617940d6815112ba22f448488ad2a52454c5218a4f13de1b741cf877b0f75454e99f8a0e9463112c97b85930bca24fc495892d0a4a17540d695731a924ef44a489350b5a0e7c43893651265289ea348a1a83772894a2d8947144e17ac0dd81cf0b2617aca0941bb803a00840e78359037606bc29493bd22a61734a2f8926944f4bdc0e792af314e55942da946b277a251c5138a30a8d7164c2f5877f281e244a518c96d1462291c7638a10944f112c0d785e528ce2094414895d1146289c9938a0aa8bf05c4b97545b839e0d6450d85dd0b2617ac2948021003a06ec8a994138efe0d444894a33a0de28ca9dec7a7149d4e860be9706a6e3290c9b1ca2509a2131ca808a0ea67f144ca8049a987a6003c010858d0bbe26a299ec4cb2a354cc62c9935ea65f145ca8052f787a6003c01081631d254afe0d59331278d3fde2c7853c9fd717c40da94e09e07176c8eb4d6581563ef26a8d4ef29ed35263c185f1030e595a6a3c1ab28d6529a6a2c5c10b7615c269fc07d026934f634d86350d764afcb384d339a6609a412e91de9a673fdc1298fea8dd763b42fa46e9871a5f42301c6e90c061baa5cfc5d32ddd2c9e1ca86d491d71b24ba5484b91d6231c4254a9f8462324a54ec64b31451fae99f8d6a8faf02643f545559ade1f4c6be409981320eec2aa8d7d0f9e35d22aac5550fae177428392af1aa11f5e3eb8a9d2576359254ed3151acd1f5e1dd8099153a15546be83b7073214946a1877b1aea35e43d385e7255e50645d385cd1aa6355c27d81ad1abe1b7422587d68aab0eec6be80990aaa35d2480c355165d155654e933d0aaa1f3c5568d79255e2e9c2ee8d5712022cc41aa8d78953b0ecc6a7409981321fac2aa83b319062a746998b26953b15541d98099153e1faca368d4700e24aec6a595171a920edc69e8173153a2e662bb93bd2a512a760a88b9681331fac2aa83b71a660264280941906ad02663f5946d0aaa34cc04583c707964aeca8b83b3076e0eec5cc85b7036606c40ed85fb1a7e15cc54e80991e5a3c0c9ce8b9b81f63bd204ccd3f0116351404c8007042e2e7a5ccc7eb28da155469983c707964aeca8b83b3076e0eec2f88b9903be157c2b2856f03065e5469f8167173e00241ab8b9b25375e2c628d7650f452e7e69f808b173e314263fc1531e41314677a8f2d1e5e3c7cb588f02973f34fc06280431737022c1858f2d2aaa3ca4793822118fd2e663f5946d0aaa34cc04583c72576545c1db83bb1a7e2e7c5cd8009012e0fdc5cc4b9b973603ba5cfc0db18a253340b24b9ba576001c1fb808b18a2031469f8b999e663bd47978f1f03822e645cd83db173d351677a8f2f1e3e07045d34d3f965227e4529857b153934ce95d946d02fa27649bd85950a0216dc0ef80db15ba069c596c16b000e533256ec05712e203ba552c0972f6656f254eca9d155e297c5298adf15422a8c56e8aa502e61e9c3bd81ad0a4a175cbd44901835a16141ed80ad02a2) (q (ReplayFast.packedGroup 6 0x289449384d90be6003c00b8d49077a555c2cb80cf0a36021479a894d127657bc49c42bb86fe0d4418741d781be1b8c1d6854703ad060652682bb124e29341aa818092ab14f44b5491d8dba290a0c0c947149a06041a88a25135224744ab89ef0b0213642f98a270bea233c40788cb0bca003c010801d002e05cc4be895512b21494200905d116a1dec4b6497d8b0254b40a88a2e830329344ab8581144a13642f98597134a352451385f5119e203c0c08ddb02e64f0c4ce4957857617cc512861b0c3e188c30a860d144e26a44ab89a51306160426c85f3144e17d446592670c36187c31186150c1a05c4a5a81ab1fad255e2c084d90bea232c933800f0042059400b808512ae05c4a5a8f47035625624abc979129625f403789aa923b17cc0b4861b0c3e188c30a860d133e0aec0b489a513e624744ab49a58a12540248ec9a5123926ae0a88f1e934b26941aa8936934b174c46c88cf101e063403789a928a227da15dc1690576280a4cfd06f13f9262e06f8f54930319cc9e649438bbe5bd215dc2bb144a0f4c30d801d0c2a005c07a93030e0a26044c9851105fa05144cf8943138e262c4d280df05b241224c0c5f32606185430d87050c3e188c306906f05762604523499f8c3e188c30685f30c3618548378981803a005c07a8a250c36187c30a860d13125b8c52180df0dc614449b190628577289430d8615002e4c6410f905d0e0a0ecc4f7861f0c4618342f9861b0c2a41bc4c08943138e291c28882fd225e0aec8874981adc60ea43719134927b0f4c1eb850f0bba125a490c20f20d1247e28c89d8922f05c40d594da915716040a793c68a7b174c0d584d901ae151cb8e88aa8303186c30f86230c2a18342f9906e82d305a4526853d030224562f98964830314f40b48181122a25ac95d800f0042059430f860d128e1da4517815120fe1e4cbe19078922b165495d8a430f9e25ac5178a4f290a27bc19589e0830314f40c047ff817e1b4229ec53d147a1ffc512896b122a251c2e981ad0afe0f4c1ea891f28124cf43e884c709a2286c5278a0f1326245c49081c727c6206c035880f087e4f1c2ae855f268e2622490c14b02a24bac517491f8ba6233440c939b13c1245e1c689ae922b249c4b587ff144a174c26c89472dde27823ffc96b122a1ffc0b48a25122e247c2e9857f1eae0d3c3e8898b142227c4a3884d128f9247e1a787ff02fa17c45128169122a245c17e8f572f7e005c30a821f001e18340d28693041621cc3e889a4922f0d3c48b83bb2ade59f48eb98e7145e0cac4f749179eae27bc4c485d30afe51c4ac59267139a232c26885f4922b14f451e47ff8a7a28f451289270ffe245448b894b0742253a48bc91509b215fc2e985f51196245c4c4839d28de1e2c4f74917922a454c3e8834f13e1245626c857f12d6174c2fa88cb310226223ffc9270ffe24541ac8a250c36007430a80170fae0edc06c821f049e03bc382902720520b0c819491582fa007400b80ef03c91ffe00e80170ffd22361dd970e8fff0eec077967c8a7b003c00e853d13b2545c28c80c50ffe16542f58169069e22344c4957313552236512801d002e073c076896b117a249a3ffd2bb142a256c1a789e50656273a29eca25001e008429e95650a324aec0b28947133e28bc50783d309920f6c861815112d514f63ff8a250bca260411c888d125624b449d8939122a06b42ec95730896252495d87a7127e14941ed853c911b26040078239003a0314512888d001e005c04283d30042007495d8165123e25644aa891707b601bc799491f923e2b7c9888a0a923f0f4c0a890751f420f6c056891e911b256c503892100de135495d888d14291ffe0d781cf06b22894007861b00420074a8b946d257605944e889d505ae0bf417c824d0ffe24f40b889e302a225644ad9759122d278e7d093db028927564e8800f00424aec0b2946d2a2e073c51283d3003a005c4ea80ed010a548c48b89151242247c56f83db13af054483a49d593a251b400780170a32022409a49d1801e51b4a8b81cf003a58fc062851905f2003c00e8017011203d409949cba3ea478c1339162936b35440a2498187a6003c1ea80170b22144c4c049ab82fa5efa4cfd55f1435266e03793e2925f253449749938a2202fc4cd498f8bbe475a4c0c083087d25d628486cb1ac125062c395fa926b037ca6249339d2630ecb804909835e60ba29ed49f20c108e61e9800f07ae00742ee935f0a0e14342c49481092a1b2c06141bb81b261f20b4ca250472250426c80f706aa06ec1ac83d3001e186c00e8615002e25d40428169127224bc038824f01de086c49880d905be3c547848f071e161484161873f1ad905a61ac8355047214f44ba89090efe17bcb2b858d01ee003c00b8085144a0f4c30f8021003a18344a680ef06a21e7c18989c5041605a406c8f051e023c4c7868f1d063a14c44e8490982de08e41aa801712ea28944a084d90a7a1dfc2f783590c3e14a4010861506a20d14189818b077624244c0892f126a24cc18088ef12612606a5e92ef132525d629e877f0bde165cb2b823901ee25d40dd89658c36187c31186150c1a41bc52149418a7a1dfc11c80f706aa06ec512861b0c3e188c1ea86150c1a2594ab589410b2e351451989758b2e0f4c00783d50d1654e42214941837608e407b853d144a) (ReplayFast.packedGroup 6 0x2eac7ed82531fdd2eae12c826b1f9d2dfe32198b89637181c30486fc956b005c00e80ea948f15dc9bf48239046530a520c56b0f8612f251fc4e7163525be5db896f1b5a366469b8ab5163630d24bdc6fd25ce3e42453cda707b636520f6c1ff12f6491a047c69f0586023cb4992d503d90dce1ba837289e327ac20b92bd114e13c247bd00d232209dc92a47878f0e23da519d7271ff128c6a118cb8929b2534916871b2461289e0da94b8944b606c06a9872894f0fd4a4c8e8c85d30ba425343e388320f8a1a2c56f0689287601998b081bb025c06e49cf8802273a442c03711090a0614096d2942b161ca96441d8baa107249bc585126d21b61cf886c94230eecb3e4a0d8af64a92505c78b18b127ae31989ea941309a4c6243e58c720f92503c28529e1281635193b893fb046c6f649fb822e5ec229bc57b0a6d115e22b8bc09137174c44d49bf87ae26fa4fbcf9501d927d601e976486fb0a241be40a5814a5fb2359c0a50d6527ce2ef929c93e346cc07649e9adee03b24f2d3df01d9278e3fd86111ed5275e2c3953e93ab0ba4b9849d18bca4e2a4e7c5772a752736a5d9866938f02fcc1e49bfb10603b24dec5df30550f9601b83e493734bc49e849b7b1ba04d24d9c509263926be2e989be935705e468849a5878e0792183c7af060d26768ed899c933f427412e8fa6933b0aa40a249918072026c09280c2910b18e444281fe9307016cb48497d8fae0f120aec04502ba1244ae594b092f718d493749799a8236b24b9c26b04e23eca4b7cd991b5a139c55a43f38bbe0fca28ec51d2df614824b6c5b72a25257635492b692b742147d1908f04e205124acc1f50012007404f844692af636c12381b303c5255631a9670847718cc11d83e4929b444c38491109297252c4a7894d0289253e8a5917b059e40e24a6c2711f9a0adc7ee494ba2f2455415a903c927f24fc87982b121c524fe15b82ab220924f65bf820f1755246e6ed820f19e51ffe874910b056e44aa3f0c60b27ed167e1d980e92b5d0716ad3830b223505a61c58301073a06bc0bc84612bd2167cace4155843223ba054c5d7015205540e240ed8ffe05a44b581ab129a03b476893010eea0efc30d861f0c2a18344f796e30672268a0a6c14d0fc11ffe30f860d01da1e3c3b5896b129a05a4076878f144a1ffca368f6d124e246ca368a4325ca141c4f78a1b02f24ec23ffc3d32e0228bc4b58a2501da05a43ff834f0bca14942bc8a0f080227bc3bc8179116a22a49d989e08fff283c1e99701127a1ffc0eb8a1a8fff55dc007802102ca1e3c52197bd0cde134c4a58a15127e05c43ff8d1715bd1ffe30d860d0ffd252e4a3815120f124f61e99701001e00840b283d3145e0f6c4eb8946927715e429285e50802341249bc4d528c124be7d48fa704ce3e8a253c0ab022105a64a684a702d228f2253c4a7131255cc48dc0ed149e1f3c52144a79236157cc0184a71311247639e85fe92374d5c4c449198b6e4dea0b4c169131108e61e9800f0042058cbe4854082d305a450180ed0fa24dac52741d78bba4db411c41bd9c0a227c44a85d9089617941ed923912ba06f423740ed81da075c4c440ed81da25345269303149d0606497891881db060449d800f003a177448e80c5002e075c0768a4d0f6a289449e86e3126e246c45e894e927b289449e903301ae037c48d493d8c361854382491d8302293449d85dd0f6a075c512861b0c3e007430a860d002e629c37d86cf123a451cb8282f7222a03d4b4a872312fe35d249dc181255e29323ffd1570ffe24f249bc91d266226e2498c1ab03a924561d5877b2d3249ca455c1392225075e0eb81691406129e00e801701de421a0c0c1811479075e0c08a4d02d2289430d8615002e075c4fd81b507664c0c9928a4113d226f4382821f0dc647444cc41d783ae55cc52741d78b2617e4c538169144a186c30a87b50df6286cc5384a7123a27140eb8a02894f131ca0c41d78b2635240eb85152831075e4f783d30752283cae187a51fd6176c1d98a2f07b6496a0c0ca4d144a186c30a818103ae129c4558915126224dc82e87052632185400b821f20ba1744265932f142215f44e3861b003a28fc2fa88cb113a57bc06782c9059e25fc87182fb049524de498905d0be6186c30f86230c2a18348d4493182d2003c00b8a05274224dc1dd8a172cfa56cc1a881cd132226dcaf2932f05fa27cc04493ba922b05a450184a7144a24c448a931913dd24c637189c4922b0cbc30d86150f6a005c382821f138a0ecc8e889a2915705a44fa88ab20ba2872455c16913ea289430d86150f6a1c144dc86e307664c6489a89b907522792253c91503ae06045268a25001e008400e8017265e129c4bd89790afa4cf4467880f12de0d5449689732372252a253ca25149a06040eb932f14124cbc253857d12764cf446588cf113a203caf780df11560d5449848ab929e22ac4d9493b8afa24ea253ca070ba2129a49dc5f306aa289c4ad893b139e17d449cc8cf101e22aa253c35512722734a0488cf101e22ac4ac437f8afa381444e84a683af29340b48a25124e0dfc0eb86db144a25544c441d789b2186c30f86150c1a262450198a5149e075cb71437f949a060450d894d2e16251c512892709b21744a0488cb119e2274407837f13de27848dc896a929b05a4501437f8be2))) (q (ReplayFast.packedGroup 6 0x1134b08920d02e21b34074860598ea1f5430246cd95d213a43ea8acb0b2e2bb2302cc4306a231da226cdfb09d237942cb84038faa37f2174c0cf26c22e7c4658ac324ce03a4a128c4e8223033c2c087bd0f521eb42da81d30dea12dc25d8d4508064d845cf88d7140628046a78dfb10061bdc17182e90222051405380ad0d9a37a2201c4eb09de37ec70e838b035a5d742cb8e61272a39ca0e9c6db0f5217142da80ed03a6131c27584d909ca13bc7288e0f144638ac0ecd4ff2655074e2c0814f0f5a4d845cf88cb119e37ac44e880f095e15440c940a98f5a17243d285ef1b1627745dc81ad14ae074c61b970f2ae62cf46d585d303b22adc481878b030e079c0678a150db6258c6ca83511b6227346d184d926c2232c466889d13a2206433e84af095a0ffc201844d100e369c0548537141a1d743af8604939b2ee452b81d3186e076448185c92e1e2cf4ab98dab156e061c0f38a1512c636541a88db10b8a238caa849638db6033c4ef89e10f5a362c2da806f20c613ac46588d712c62274401814526de573c0878da31b36029c4e684b70d9b1b349fe4a15b0ce240e55b85c92e1e2cf4ab98dab0ba61ea42da8d8502e6438c50b890325de203c6ca88cf0fba50246cd84d909e6368a481cdb12866285497e89031b29438e6c28ab70f5a362c871839b1a71438eab98dab0ba61724b878b3d1b0a05cc3d687a9061a55cc6d589df13c2362c0f1967f039a24a487592ef1b2a0d5c1e68ca52f224434114913083b3295c2e481d3186e1eb46c587a90f560f0c69c81e31b0a0c34c6a839b125243ec1cb82f7221a0ac41559135039a43aa0e9ca5717721eb46c585c50b6a074c6ca81d921c62cf40b8858521e636141ce905d1b5626bc27484d11b5e368cc3086f50ad61f2a879c7a50b6a5ddc36d90f31b564aecabd955f0bfa369c6d18d9b098e06f2879d77721e613a426895b91b5d43ce2e987ad1b1623c469c50e38f5a362c5dc81ad069e0d546528d851b621de4814c3391a7107660e98d9517721eb46c585b5156e07649bd8dab20c640a4465509f8016021a0eccb3d02e22adc0e98d95177207646d585d325dd07660e98d95167a2adc0ec90758fca368a0eccb3d156e074c6ca87ad1b162ee40d694831b5e34e41d081d88bef0e8451f41d38f5a362c5dc81ad0f4a16d40e985070b22303c9bd8d9b0bee2adc59e85d928be5772481c14b1b4e162c93241d38f5a362c0e983a11a71074e5dc8dab0ba6295c3d68d8b0b8a074c4818ab720ea209c4318d3901aa427c36d87bd0a7a368c4718daf09de438c4788b3ca1c717042cc93f306aa05bc5d88db0a13f619c50b8d851b6242562a68ca4a0eb5b24a388b3d069e3612814d267298634e2481c7ad1b16240c0a2838d2241240e4ef89e10f5a362c3d485b520ea2cf4b6481710b0257a4a06882724ce26bc0a58da7101e232c26392eb0b16065c6cd926500d64cf4bc893131b45074e5dc85d314ae1eb46c581ad13be27843d487a50b6a0e1c1cb81d3156e0bdc83a8b3d2d9205c42c095fd120620944d78da7029620649c084c70b164bac0e4836524ca4cdc0538237142e5e44a2a8fdd2052599c151507586aa02da0e9c7ad1b1606b42e285c10b6a41d4b6494711262074c59e8d8501ae05bc2cc878b27e6368a83ac5d3104a499c40c88cb27a20724a498d9b014e052c9758da729b2131c277849b0d9636ba52bcbb9078e295a830cdab209736bc3ea8db094af0eec61b8d39077236143e0839913be27843d68d8b0f521eac3d285b520c236bc82582fd26da36ac2e99471104a499c9c088cb14ae051483a8d950a2e61ec3a350758afa17d426384dd0e8a1b2c6cd504ba0c236bc1dd8c37077236140bc8d390f820e643d68d8b0b6a2adca6180d50796209c4149267101e200446590751b2a418c6d5937b29062cf46d180f11a4e13549c181c12096414283ac9df13c21eb46c587a90f5617143d285b526ee5814c3d8dab1b461d1c68e85091b3541861dd8c3707721f041cc87ad0b6a4182831c5d311b1418669c8d8b20c24dec6d587d531c541866c28179167a41746d585d30b0223c4c4384e909c6368c6ca84f31b3541769578356a0971434a418d9b1e7e368a824c2510d7936fe02a8655056a36fa7aacf55239140ce9c681a6a0531ea42da932b2ee61d22813c58924c93fe62c792649fd716d42fd4fdd990e192cc644fdb9bb655f46fd4fd785820b248e64fcfa35a0b3c90f4fcd853e550c0a24f95854230340a24f91b0661b527b6d04b31aa47aa415c82b10dd3d5e7b2822b24353d56118914e9e8f13d4228944327f90d8ea8483629e2b324c1d58bfe885f10bca174ee3857a0bba759c743170d1c3e387869b08d61af2294c1f50a5614a478a4e8b9d5e08bc7714e799cf208bc1168e8a9cf339e41198eb29e2b1aa49e44f1384523c1a788c665319653ca786c3431d4d3c2e2e097e49e1300f4c744f078caa630a33cc62f044a195433c4f058c761ce43484f01856e610a6f6c65b1bd93b5e31f843e9d1b0d0c74a4ded8a5614a431d94be9adb1cc46a4c6a30dfd350602880ff00e9345e15181449a0b0104b0c4cb98b7e149c2d8948107ed31662ab977489e3040423184f0978309548054baf975e2f047f382631fe92f0613c826523b92ebe7fe91e704c248725d5cbab04d209c412b91669757) (q (ReplayFast.packedGroup 6 0x12b46fb8c7102d2619c6eb44ad8222619c2da905c878704441e14239822202a411c8b0507870eec2e4945d0f9508e63d68b4f0f4a619c5a081d5873a20ac9b2411181521eb42e287a50db6044411c84ad169e2d941c581ad0a722dac2bf83c3160a4e545b1860516c22cc406f83a103aa20942a3938109a2135c265973b16aa2da45ae89750289181637a958c87871eb43d485c90c0a0f0c1864605895a04443de87c101521eb42e4834d16825654302434d830e0d3419a81e68c0b12b4088853916d61eb45a781ad01520e2c3e085c90f4a1de40f0816f0c0a4e1a29cc0a902221eb42568b4f0f821ea41a8830d168214e4302c39b166114e65a78b412b2a55040e28b04895b0d543e085c92e1e08e405487a90f5a1e942da834f05d214e46218ddd1b7206ac2bf838b272a373c7fc814b2926205c93387d51fb61bd46a18935095914e63d687c10b925c3c29c8c4f1bfa06ac2a7c7791a9e0ce465f45398f5a02a43e085c92e1e0d3c3d4830d0602550488d839b184d0ba66fb8c711cda0ba46eb44e79c8a1bd473044db8afe15d473244d3b1f231da256cdeb1ca6372c63082e9871655f211cc5b5255e16d4088937b2ae62c143d68b4f035a02a41c587a916d612b459882e914b6530c4128819170a4f440e18b6316ba029c2c486d909ea08e2256c14b02ae409c5b142e9a6f64aec6078b632aee4e520e9c5b5255d04460e987ad022237dcab98c4f015216d417484ad06a237f2256d307257637c2174c18d20b9074e08881d301521f042568c710c0a35ba11cc7bd0f5217142da85ef24ca08e4c1d82e90a721272256c7ad0b920f0c6b78dd706020fb61cd81c485d3181c2e085b52ba64cd4009813f07da529211cc5b52bc608e43de87a90ed64d0cae98663027e35120e9d2bb03a507661a88dca83a716d40ec8c0f031a059c0e981ad01520e2c0a786db0f4a17f4957955f0a32140c3b68695095a41fc269907918de19bc73241d983a602a42da85fd255e17ecab881d905d215ec56f41d9835a0e2c0a786db0f4a0764256850709f6134c7228c691b9238c2269c5d70af64e545c28e531c7a12be4e88816895b06b41c58e131c4215ec9ca41d9835a0e2c2c281d918d24e5463b41d9835a0e2c0a781711a4e202c406926710325d3c5c28d6683a7076425080ed03a6131c054838b0222053c3de87ab0b8a16d42fe8e6b1476134c26d84cd1c322b8c71b84af1cb6175c2bd84ad1cda5e441a885971bae1e8c180875b10b512be4de8d610a7602fca1641d983a6044405487a903b239ac51e8a3b1c9a1bdc6b7854f09ce2b8c30284ae89cf131c2da84ed09ce386471b9455301518160a7817102d25d3c6eb882706a2203caed8e6c8a9f06b4054838b1cb615ec2568e6d170a206c407950b06a2375a257cc7101d22842256c57b089b06b498741d9898e16d42fe41d3898e0444054814f031a1f042da86f503a639346af957326da1b6463080f1144a059c1d0902083a7131c05481110b6a074c2c284d509920764a1386d926da0ba60d6838b15da4e5456f41d993e21ea42e285b514762b8c71b932b05fa1b1c3a4863f0929074e26389f10de204443e080a90f521eac3d681d3147638640ec987b099e2b8c17e980511d6637a0e9c4c70b6a55cc9bb94270db2074c71093071c2507664f887a90b8a16d451d8e3703b238620e9c5b518e24ddc9b68c5709aa29f2088c7c101521ea43d685c90b8a1e942da85d302220ba4076844d03a605bc2a7817103ce261c6308c4f26564e6c0d68b9f102e62f426384d118ba53fc62b41d3815204442268707241a0ba407687c10f5a17246f58d4f0c0a074c25684c709a2132c257460581be078c627444d85d216040a787c10f5a18149068deb1bf6135c22646058f5a17240b7817103ce31d462786cd173d0ba63e085c90dea0ba40b7817302e2079c30242e9a41a1d7c37a87c10f5a17242e28dfb1a9e0ba40f38c4f01aa2b0cb8d8de509d224e49b0475f8dea1f043d685c90b8a48346fd82e903ce313c0d581d10faa209c6fe880f23720fa61a88db885d316040a7856d097e131c22641118f5a04440b783e905d21d769068a0087d305bc3d6920d14050ba6067875f096e1bd40b785d30f521eb437b83e9173e0ba4a5e8cbe87d305bc2af87ad07d2483456184ef1bf50fa606787ad0b6a1d7427484e3241a37946f483e91c591d7e0b787a90f5a03b40e984ad0d9a1d744038deb15b6288cb08932b0ebe372a403c1d302de12b436684c701da1344265920d095f1ea43d68a01158637ec6f28de926560bf434344ad8b02053c226d35326c1044606786db0f5a1724226811126c22e7c46588cf1bd6499c44e880f095e12b48dc85510b5236e40e883c3189d044607681110f5217142da84c70d9a201c4928adb15d24cac26884cb159653fc56a48078d9a131c07680cf0f521eb43ae8807140237ac99582fd09a2132c6f286871bd1201e06786cd0eba131c07687a92c22201c6e589ed05fa1344265932b1b7a1a1c6e14807819e1b343ae80ed0f7a1f043d4984926561d7e2e9939b102e06b426385e30b921e9417e83c3241a153c0b8887918c2112c2688c5d0d0e315a3aec5d30f5a17246fd939b035a584440b8ddb24ce0f0cc038c748d9b1eb426b8deb2c22372c1a887d51ca5113608887bd0f5a1bd425d8d4505d2) (ReplayFast.packedGroup 6 0xbdc1909155226a09ec13e824321aa3efc11182251e6244c4bd0912f26d603f4ad1902ea26b4c0c89a95d12e8e454c107983512354556556820f157d454e6b787d51ae944d66bc820f1bb94466277907ca21f43bc112822b1e4d44165988d43184e359cac08ba69a47348cbca507d82e216044d74c0780de301a83cd07b20fa1c2483c50f780ae03c407781b32e1e23a2879cb1b048242d63808b1b29c5416e679866f19993fe654687cf15253e3e0bc97d29ba705e40ab8d46995b4aec0b54cab8fa6376a640c6df10d911a6309846892530deca1083809057304c64883ad19f50d86305820a86bb24a41b0882b06ba43da608ccf30f9e33da602d05b19490c8617b82f9079a0f2c1908c0518220d446e992af180632042db81e1030a552cad385b50b265064ae89393263627847b094790c16184c27d86909823301419083cb079a0bdc17c8c1106ae41746538cfb07460eb46099319197d329e6468f8f191d30461a789d926f624642da8c030f8e1f243c4878519063fe46088cad074e323a641d5d127264aac187927109f6004c00580872915301617c90b5180932066538c8119060e7c6494c0586420f2c17c8cab192243cc602910521920d5a882c2f921c543ce6608c0321c70d4478a4cc1877e4c0c1ab4cab99220c8417c8cc126d64c6465583a919f532ae6ed8cab0fa632c2660c32121c643cc1a88ca7994e0e8c1cd8cb0994f329c1d48cc0a1e70be478a50e395064b8c1ab4a8387964322538ca71074e2a0a190c2f906420d4478a832106a20d3c1e583cd257644840b3876d20e644dc1928ca4a0bb02a4a07432187960f3482e90e3257624640b39121194a41cc19095a892332464b8750e385f242d41e582f906ae42cc864c77f01521f1a859ccf31b9b373467d505d98260be482e90b3216b0d5478a50b3a0ba0bdc17c8cf319da2c545488c91195e2e2c2c084ef18390c860b3907306420c5c85a90d4a0bb0f341e5912125764174859816720e632941908325062e435489b90b5953a446a859c35519ed417695d83cd079644843c7835726f63fe43b695d1194a44dc13d934a9e2b159c6764c0398063c546404ce98ace33a2668c5c50f821312663c5df0b1a4cd24dcc9b924e532a66058ca915be331c6688cdb02f25d5a101d72b04065f32584c3551611416e5c58cbf19da32bcb08902786aa2c52810ccf71ff3329465f8c132b1632ba7eec3f90a813f6e3d697089edb0104b29874b1b913d563a287490de22612487c4bd097e1b6c067890f0f752cb606d8b2c9e4b0bf4c134ed78156416a716c7d72e1d37263d683849a5b2eac8bc91e704ba3ff2693c24b0d6609240dc85ca98534f649e74c1fa196435419890d08973158c25c4a998b2e1dfc9fd4a57ae024d6c7b94a27a53e54a2511c3c1144d2856319803107c1278604f80ee93bb18bc118926e8fe3181cb61402784560b0c01387f0939b0464ade430583ea62ac18249ad82723f1c881825d21b9258e2ef9396927316342b841dd80be077249ac6410d1d24962cb843e9207574c0b347bd86020e6c3de90b291a3307c3af8c2890b73b5c34a482b86c24462411c7a90f564cacadf4807a92e001cade47bd878e42d231ec3010c791d7e1ce83a11a591bde003944c8d9b03544a04681829e2a6231ec39b041e4e12302c82320c5162e0d692f32985153e6ea8fdc8a8f3d547a843f18462434a1a6c00928790ba61ea80ed13d22ad437a84c484730e6c91a9367135904461a88dda815302a4088823915f2151c2a78bfb17160ba45eb858b17e60d344b4896b0b8a16d43ea8bf71632619c5d386db0dea2fa41bf88d117c229b436383f10a2212522c5c1110a9e0ba411c80a90b6a4aec5c58bfb17ae19d457c807302ce1db45f781530ec23c94864808b26da1a52174c111015208e457c854f17f60ba41a6c1670eda2fbc0a9876120fd0ba6088854704722be42a78bfb05d21eb43d485b50b164994bcc92bb17e60d345f0853b301214245e6434d8f161eb45e785c90b8a17443ea8bf711c6619c5d38be9069a132c4788b7a8a9f0d442a3c2e902221eb405487a9061a1eb45e78bc306021eb42a38bce8a971a045f94547a2360e6c5d343c3ab162dea174c11101521eb45e7823915f20e641dc8bc3174e0eec5bd81af06024f7441388630666083c5c5423982220d542e4888d16f602a43d6834f17f62f3cac58bc28223172411c888d0472044405483c30f5a1e942da986726f60d5417443c3822202a43d487ab0f5a0f0c627838b0a8e0ee41868c43184e0c042a583c7246e482c15882bd1ed9152e1e491188a8f02a43d683c3189e26244c3823902221ea43d585b5142e31dc1a7830d18860cac634858f1ff20584adf983b0faa31d4256874305f205141cb92c3319a304a256c63f0c7a4cd21e1c239022202a4c33854703561eb42e287a5095a205c93383c30a9607541d08d428a9736e49e08d4e895b1eb42da87a50f52285c25645478f521eb42e287a50b6a0e641dc83c306aa12b60d584ad071637f429cc54f1b7112b60d59493170a052c7fc8e651be255f46e743c38356174c40b881924ce233449894a72816033c2a58d430bea037c2639824847312b41e18239022202a42c0814f0f5a619c29c81712bd248346dc83a71a9d14e662784d7ac22310a256c3c3015208e40a781110f5a)))) (q (q (ReplayFast.packedGroup 6 0x373ca388c688dd306b43745367873a41f29b1c7a71ccd4d4e9a9905d25ed4d7e1c58da6a6b76234733535391ae4d2e9a58da6a63b1b2c98e534b9b9e58445b1533f9b9e54446d353398152113a46bc8d71be11dce06f8772a66f0ee48644f75a9aa3dd2464c6c311914cd64c98c87138d4cae3bd8338a653131407648d791ae4cac9949331877e4bca995c35126535c2c1aa92f318d24c46240930f9b9e0e9c6b346878a121a1a46bcdf111ae4bf61df92f786a24bce73387d11cc9126e05e849aa5ab02e49e952b5872a63aa46bc8d7254a37c49b58e66a54b37c46e783b317de2d8c0b38da7029e41cc1d48d66a53b02ac0e148d791ae3b5a909ce610faa399276bce6706ae4c0c6f848d78f6a31a4c11952b1b9e2fbc5b194a7104e203c8dc8da6811b1dec1d5808d08c1200e46b88031dad48361dd90c889731eb425c520981563e8225cc1b50be20f04a2784b9251d13b627680d530d64ad4a12505ba0b633da80cccf30d6e335a7ecd0192412463413c8fd8a41309d413b9008a03340648cc827324a147960528372930316140398980a37f46fc72a86e11af946fe36f96aea32702942e54c7d8d6e5dea4d2c3910c8218043d148df8b2a05f40d347bd9d26121436c476baa5e3c24097475d8be20c3c18598950eae46fa379c30f06291bbeaa1829f18f9169601e989c88b7010cbc5412d8de603a428285a508b61ef417d873129e626d4b8680430259116e46f86f301d23fbc282875d08b6058c30786210ed607c40fb89a488b7141407486f323ca15b48ab85c51fde1d742e381870b4a0bf409884510b6615bc2b2816f0abe005437788df08b217c48c9868b08b61e8a8f2c50501d23fbc3ae88df03be171c99c80152327022417e813291bf1bcc0748fef0a0a05f40ef85c722ae237c3ae82fd026606840f886210c1e07dc1aa876b134b0c544ef48df80f647b409696011eb11ef6099803902611bce0748fef0a0a0bf4099813100721d7437985a581d2141426088df0b8e16923aec0e900465734b8895aa8de703a4379817d13491bce28280e905fa04c4099803902c61bbc3798bed0b3e0c2c1c389690c42183c4a296e313da277c500814f0f79116e2e5845b1ec214148c991e505fa04cc01c802312d2251451d875d13bd47961c196dd2e56092a8c9c0ed0bda53827efcfdf2326099c134900ea32747949104fdfa32645f41368fdea20f441c8708253222d460e842832522f9272e4e5918304b648228c1d20d23152e260d28b889cf339e47545083864e484a7d1cfa3210642127e9cfd322da09c48c1526f87161182932cea71d2a04aa800d01d063e4002783c2b504223c1a10fc21f24b7001c00880ca9b7f014c32a95928c5718ac3c98dbea46f47ec15e90409fdf0f5c7f752359eba47ec918cf01234d48b677d900d1e023f8a906c9cb04aa45d2904d1f504a648628fcd1ef23f2096c13390f4a3f3433c12a90cca3df434c87c8253221547ae1ea83d7097a03b28b3c145181b30348f591ef04aa09bc8b351efa2f2098c8ad51eb981a551c13a972ca3d32ebc0a251e787aa0f5c076850523ad44c604d9130a3c7026c12651d7897a5b8435984bea3a325cc0a24a478baa291a8d1c587308945263a2865b0e913fee8a4914b04aa453a7f8cff1234e094c8d64ff184ce096c8d14fef87aa455c0764fe5829e0e94af44fe1835605c472c90b69dff13744d74ef9a8023be4807825723f93be613682551fe13bde77b8229044e3bfa77bcef704663f925e0cef91fc208ac7fd4baf975e47447f7825717813fbe8e891f904da3fba8e8c26f04e209647f451c18032002c065508fa11e42128d9c2b5234d46a632086472bd545ee10292c3007a04aa8abc505097d05a60a78168a2ab145c9df51538026001c0b55135ac7a28c2899cce1013625ca40ec1570bae20749d94b4b82ae053c5a5506ba0da094c8354ce1827234c46709112a26300e406551038e86145cb924d318272440a670c25321b925ce670897321ba09a47e34ce1a19e613c7dc4b239a622e4c0a88b2297572eac670512faed6206a890d09d04e23e92887d1e91fe209c49044fe79fce095c13290ae9fcf3e9c12c8fae9fa30e94afe4f8782a24f8a743c039259934b6351872d1f0d33866968e8704ee3382743cfd104be3f9a59ac1511669051e00581471d0d423e7988259211d43ee00c800b018543ae00491eea107095c841430d861a0c2c30c801904993d4e12f90ae9e63428c84e826b210523f61ca8144890323f41ca83b509020f3a47ec1451e620ed447e913304a24c04b1397529e630ed486a8f5321f6094c12d8f309ea70ed486a88fd226622c47df826904e63cc688683cd224123f612883b5027223f486a82771f7e594cba948fd876a3cc4886813904a20f34890827911f93cc609c825104d609c486a88fd9f7e026c12586092981120698087890ad644bc1df9753076a1eb43e690eb11fa43ec798814505fe04e489986a31ada1204aff90d48903096c12e91211f7e2c9c2458119090212fa798c3bf076a3cc247ed12f260215ac1df9753076a43ac98186af255623f479882ff29e65d1407186950a0604a48878f1491fb09ec49a8a0705fe44c489988fd1ea6192c89b512faea60ed417c8731028a44cc09c94f32ca600247df827725864352817d40d18253cc61ca930305f2) (q (ReplayFast.packedGroup 6 0x3b5c04c849b1c6217640e78adf08e64d8c6348e671cb617a41d284e51a3a391497b8dcf26e205e448a882d135e1b6c2a2857d0b5a384c224960488e7073c56f8ed701321c1c24d8e310bb2023472d835509ca31a426d97e90bea139c465986724ce4dc20e7c08d039e4dfc72d41cf81320bf4046849b1c620d3c6348e5b1456373c6b38c1d06aa136a04cc08d0132073c23995730ae511ce25c98e508e512e69098e5a8133023404c81cf86aa1ed48104099893638c4046809915be073c6f78c491a9628fc1d3834f1b69073e73084b91c6102666f8808d1dae126c71880991cc631ac6b483a126b63974ab28e1509be40844ec83510a0637440e78e4702f22a2204cc08d0bde02646328d630bd21ba472b85952aca0d549bd8e111cbe16c44ec834f19c61a542c197950a06376c33a820f0a9a390c0bc87791d86224204cc08d1dae126c718809913b20d3c2818c691ace4c3c6e78f8f1c8915ce1aa9020813302640464473a6b6397204cc6e91cb502365f78b63011a11cc04c849b1c6215cc0da83b3210e0784a36855f030a17fc28c850115be02b4ade989b13f23bd22b9c57308e60234a36849b15be38c470984e100de1e9428087728ae7243c04684730a3217fc2ad936d0b6622948ab80cf0132221c1d884bd2faa5b042b982fd28da126c7188d6712122444714964f011200f44b38c0b035660b2488c1351e5a3cd4794948905563ccc795846311623ce2487c473011a51b4709807319c924261e38886914b02644438399011a11cc28c85ff0ae63304a368c6902e25584413880f032e126c7188d671c2601cc6738cdb18161b8c26481ab2b89221e04684730a3217fc2b9809905fa330424d8e310bb20f3c1c3839518d2399c0a281ab0162072440b881b24ce203cab093c7075a053c5914879880e1c122b0ce3115be158460581ab19511dce722917f18d1158626784e11c1113b6003914088e7398424d8e3108e62b7c05684ed013202341d992770abe421cab98561072a17ec2ff83cf2ba23054bd7827d1f8e1c2c7e4456195be38c405692a488e7026404684ed093655cc22c8701039e0ecc93b855f210e38c42ff8121023656d41ca8b27028a02c41ee901a86b302b42ec844b0ac211ca0e7c359039e390c36f8d5889db2d8c730849b1c621dcc56f84ed011a31a470981710b224ec472287fd89f617fa3ecc3a7147d13b624d8e310ee62b7c05684e100de13b46328d6301aa043ca1244ed89da31a23b9c08d0ee655947094773811a026424d8e310bb233048109419098e140c72287010bca112c3b981cf1d4a381444f88a5105a31a40d593dd0f6e22e23b9cc6b1cc635a448b94450ee50f7635b8e6081e70eb40794359aaea398a087c8291002043a0e7c6e30dba358a0a6c38b1a05026624d8e310bb202342f983592ae628a45168b631be2399c0d69363039e1c1ca368e130b0a21e456f80ad09c201bc3d285011c8a026498588870ffa205c1ee87d927064e6448880d101a60532443d57326c606b473385d90132221c9d78ce490f34db42db8878839f55cc73381cf26a64abc2db9325267d21e69928dcf2ae6399c22c95651c8a384c45b8d668133179c22589d110f21ee437180991d3d1e967e191511e690d6624d8e310bb2023476b8b631be231a40b883591212629c56f87a51c8a520c89e47a582e2112ca2f84cf306e1e949b186db089d24260b885d91cca161c4848adf121e3914a418e6728ce209c407954519c9243e73280d712823392484d36d0a3255942d985b50bfe384c2ad855d12123914a418e670eee243a484c5e9089610042648ea11212399c9b187772f4d2426aa9944686b3126c718890906b144f673383a51a8e053c6d349098bb20d449b8882510324e6c6d343599cc231a40b8849b1c6224241ac8ade92133994730849b1c62559470984df0cde242472285030d2a44f2484cc691212359a4e8c4cf13a14a9636a80c92fe205127aac77f1dab597c76a4ed7835606b462444b998d20d662fb8d66811b2fbc5b18f550936178404684b907660d64ad793191d4e059c6d392a51b9e053c6b4892119cd023672d8581093638c42ec8f5506b24bf46348dcf03563b5c0468da6a5fb396c97e8f54a717396c909930326b54d2eb9f851e922f35a448b8e469eab2fbc6f88e5b1eaa0d449a54f5597de37c47aa934b1cb528ae5158a2f09ba132c70994391c8933f667e94eb1a113d5672d905d25e537160d6981c8937117424d8dc51a3e396a6e2cb631b8a545ca348f5526a54e1e0458f1ea70b0264aa5535398d255cc8104f559b8a557c56f85dd0bfa13d42838f551c2540867328e610f9e399a7aac7e51c89243e0d787a7074a243a6e2c45d0936396a276c4ed1acd216e0679424888b216c222482390465c2246bd8bf089d126e5f7935311ae38c424d86e986aa484a24dd37f0dd205f41dd888d142255c49a3956f0b8e28ac2b587850f12535c07688c9093643dc59681a68937144424d95f28dd34dfc054940f06aa0d649bf8c6926e2209440c80a926be174c8108f5515be371437481449b8b0be49af8359270a0f1caeb87c90db61bd429e8dc52a820c046d15385a2160b7c6b34f5585fa3d5405f80bd2da205141cb92c323dd3d5617e851102623c947aa814531b65c345184f5585fa14443658f5513254dfe1aa92f2a6e3) (ReplayFast.packedGroup 6 0x1c5243ec73f0872382a21bd539010e10a421b887c9dc700e409296bc90833c0442086e69d7b03fc77147098e123af2212c799084949d632382912d89484e08f80869c4f196c9f54e0b8252148a701c64528c937e60578bdc9ae3297c53286e314dd319e5c5807117ad107e2bb841e989319f45234c45896e4aaa4c0c0392f011ff637a89808b2316443fe41df82fa077a358c6b131a9301e7018e0b09be389a5c0cdf91bb20e6c6b84b0197022c040388afc95432a840398a7e970703545944b8180da301a578ca5d15e22e0c3f28b80973b035406b8b9c96a3316c5a88c6697d7311462446e197f22ea43708beaa3a72f8c1ed8bd8a36f4ac41274ed58efe039c76a517f98ae0f6c634516797ee051435b8be086930a84a688349051908e673582391c6d423e05594349f833e847e085311f953d4e836906704d641ea4e0c60b13811ece35887b29e63423c79882531ea5454687d9838a28304e4894445388a6092a89ec26921a5336e8948cdb21a544e61288396a26f180468b92c2a23707ec17290ce81e7376c71c8e1d1ca235d40bc877b0aee03ca88bcb690d6e2d721f9d51516d5050e0a1960080f30fcc03c5101875a2fc26a6c2fb017e605a592cb251a99435617b9586a06705445134d9f8dbe1b8c6cf502b95de1164c5395651caa39d47638e24a043203ca854fdd814e4a8a7e7c7611ced3f0e89582c321f13d1e7f0808c9e6b3d9490c8417242d3cce07680e91fde27da34fcf6501f24112109c69f00a61964161821310821b92794c0c90bbe583260bd5c1182e3812199c20f06653bc617d80bf304d3b7e2eb85d91c613b5ea17804911bd079e0a881e6933706b44cd41df83be4dea761c3bf06ad2c5e0378071162d2b1e2e88ede8dcf19643734a1584462b1a0afc0b902bd13c601684f087c718b41f143458aca0d121e0c7ad0781277601589dc92bb11ac50a428985122572506c5d7141927ae01689ea941318bc50443f38b1e0fca752c0452201115e27e84569d431bc437686f501da189274fc1212721399e29791389cc713249ba4e5f873a4e2232ec6070cb906f626481bc9cbb1e3c6aa4cef8ce2416a5cdd50f19de03fc5cd4933a58224ca6aecd5d184b309406c8c5e8d1b12b43464e5b95da38f479f8e52839f1b8c0e74d6191b257e203cc50900f235820afc511259501e622a92eb07ce14240af80789c13112c7044e5982fa4c848194e5787aa0f5c9944e438efe1d9c3b28e429c8f62147ee4e458d6a11b2721c77f0152539270ad13721aa0c7488d4e13a212445c18e90ce95331dfc99c8a990ece558a708c0ed0a0a47aa3b3c58d0ece1a143d14e09899250c26f7c89b08c137462be84e9135d0fce0b083f29b9f0decac483809b6b21ac9eb4d69ad5a35d2692c14f1a49359e06d92789473149c4f985df254e28e26b1c781269e4a9ca15412d81c604b26acd6010255352e6ab8dc3041e335a68ec4bf01d9345e96092749a27142cc504befa5b21b420f3c5d717dd06fe05694ac821b06a40df810d03cd339e0ab8ce58dba48e22f2c5e5291d185e30b812c989b06ac0d68c4c99c759ec6f5477d8f021df44754a27815a289a66dc2771f7933064c98144995315dc1ed81572532507c29a4a27944e070a64cd24b231608948e3418f831e01b46574c8388f60322514c52f14512ce60ab81511671311662283db188d30b66168c2e98d7064408390b698cb17747a34a378ae24ba451b4c0b8ce646da5b1cc7518ba304c5b18c5697df4beca944b638ce63bc25a8c3db18a92b7620084c927d12a262eb9373260a2832516c24b00120832515c05713c128a60ab8b22942741c48918531225927e694a86ce93a3196caf08240930333443e24941a08a4cec8ee49179f9e41121e0c3c1036a0e121accc011502326464d84cf06b12446872911104563cb2487c03912e20312484c47b0912172a452c2a108b60a92448c01302f65292447c2a122cd221e5d58d16905b083c7f147ef919a2064b7842e987ae0ba23d2c4d118ad1dce39092188dd346947ca457382ae273a2b0d343089d077e2db81de8a9b2c145988a5b147e2d722a2cb512951139e6f58de5247237a226dc0e92691126e0b881ab02a2175c72c81c6839f03649b74099930201cc3f7888e811b2fbc0e7808d01325c2c63441cf811a0d540468099039e126c98892f289370d5499841cf839e023472d946d13b2140428c834f011a0264b858c69093638c456f80ad011a0264b8580f11ace03547cc80c905f240ac16f85608973083c8e941cf811a0d540e7902088e757b415043ddb01a04ca11cc6b70289073e0e78e5b01325d1c3d683b5011a1f1cba987850f1227641ee8c83093638c456f8099072a2c9c11c43dd811a276404c95650a060f7495595d087bb026424d8e31072a2c9c1e686951cc239940a28ce52f1e31f211cc14507ba344a0e7d02101324b949c540999be202341aa8099011a073c11c92f28133023404c81cf02fa396ca3689d926f614042db81df0a322cb456e88de847305f444683bb069e17240d881b3268e28443e487030f0a577c189935f31ce373c18082391acd073e6f88099011a126c71881cf28da276428c850115be11cc6348e671c263914a519445142511ce04689d90a322b7c28085950bf616d4a36849b1c62503c6348e131c8a373c98797e6839f))) (q (ReplayFast.packedGroup 6 0x34602d808303fe0d3cb5b40cd828a267402880bf004a04f41468f8b019a46447a2903b01fe5b348c387b914de02a43e440cd9f1619b422e92fb03d208b47bf8f811d023c3c34d86350d7a0ff415e96cd11c2239447387df098e12147bb887711824af442a8f790f720f941e880370c061b9417883e101a6034406b86570aee1f9c1d781752565014602890d325f600947ca899d013608bc11084252392472c50f91c5019a1d148e3846317b910964ce802525f638a4117803900b649e43a1925320a63a2c7729251084a492c2528bdd17ca118c26184c1252649142ad85b32912382ca0e442580b600e4092843680a300940289191045a3e02028c025027a0a343308f8b1d6a4bec4ce80510e8a0ff4757918f23163d1481d84f123120d1431f90fd084a1a3a1fecf8b045a3c3c7bd82bd02061294b668f770f72180c41782f0851b0a347a2823323190a36117822d1ef9014601292fb133a0a341fe918f1e8a40ec34d823301fe0af48c68ea5231218cc02843fd87fa0a3401292fb045a3c3c15e8ba287fb0a3497d899d0e863a941fe918f1e8a462481d869b0c6603fc15e805185e2014442843fd804a08b4797428d804a04f497d899d02363e2c0ffc74303db29a416f8ba2827b4a1c11682211ea10096885802526a5014645d86ba804b4bec4ce802508ba1214028925523224c3c924863503fe1b0441c4051933a01447ca813d04a207b44c88f4483db09444ce8f9504d626447bf41db8c7200dc1f0986f0cf104f64ce8025091211ec242845d25f601447ca809b028a02fc09e8eb11d5e463c7a291890d3618cc35e87df10aa0ff48c3837303b640ec15e82ec83b7076cad1413d804a4bec028813d170d056e15b9686827b11744ce8485027a4bec3a185091a82257c32c90e90fea1c3442488e103fe18c4b44904e827b3dfc7bc8d010e1900960288f95133a026c0128f81019b00e409280c4804b01444ce8025024a3cba012d2fb00a23e544ce809b108209440628025008200e40228f451efe3c847bc81ed0c6a20d441c883110121f7c46288510e1a0ff47bb828d1ea203347b8831b027a056c1ed87090c5a3df2420c1452eda00e441bcf4504d63dfa417c8c710a9196615b82bd207d194e329865923911fd682a92470d335a2477e81fe8c5b3a946a08f7903fe20c442883fd2d9a3dda146c2b705d901468859353221601444ce848908f6121434c87f5028a0a34987882f231a4624316903a905f09ac97992510c5a491a3fac99d091211ec242845d04a202fc1a492532322492420c88848d334bec028899d091211ec34c828d25ee40ec07f8a5d0a222e1a146c1451d564bec7ca899d0136046c4178eaf051a1fd48a7482f828a3aac97d8f95133a026c1358ee7051a472c3fac8410942201a146d8db1ed6579c0da828c8d334bec028899d091211ec242845d1f2a026c12880bf069249548c8863512aa20e441887df10a21af434c87ed239a3e2c9748a5c8fdb3bac77692fd24820dcc127434984a24bec7ca899d01361fb47588eaf231e462434d86330d7a23843ef863110aa3c0475e83fd229e40ec1a491868fdb094497d8f95133a026c01581ed105e20e441886310fbe21447808ebd07fa2df43868ee71dd2472c91f8349abce0dcc0edc1db06911c3631a886080a3014499d462d883218b2177c02b282d0146028825105de45bc90e921f129a34f2177d2fb1d6601467ca899d01361fb43a2805105de4cfc90c921d243e1c349ad4075a49a463c085802b00ea104420b90fd248d0bbe4ce825105de48648b7921d243e1c3469e42ef80a64bec1779255249e4644085802b12aa20dc44187f513d601d4924841121f90bbe78082b7107a18c4418884f05de042c8c58955249901464ce87ed0e8a3e5404d933f243245bc90e921f235a1c34028825126b7032c5ee804508c6485a028c02b2432255441b88830fea27ac90b90fd08223e2c8228051020201d29a9c74525f62e1a9a3c10b01fe414299fd2fb133a1fb43a28b86a6533a949829328a61f495413591908fdb1fb4987933ba652442a998c1f5254e6342994d129028a09ac8694841828a3e54994925510821a64125532984d64644988c69b10814c3e752910b260b0944985872326094c2e92a918f1e0200ac77e81eca60b094498291911e020adc967530584a200ac0f6882f0c623c0489552fd85660bb23f6c7ed25fa487490f870b170d4bf697d87ed170d205640a914ea5f71c8c38c92548fdb434c3f6910b25ef05141359128a5e741141359054902b46b413591ca8fdb1c1c12892f7102a1fb2974c02b03da20e43ef8b7d01fe485c90e921f0c725a8a5bed04f208a415c82a863910c11fb68d6914f2396473481f89550fda3af240ac81522de464481d82bd16f92056128870700564bec313967125e620e43ef92e910294beeb6583470cc2086c032806704a21c1c97992fb25fa0d4434952fd8a2e2a4297dc0ff2cf23b2ca9b85710f421a4a40ad21d102a487a97bcf8b21d14bce82b8d3d20a94ba607f9416a5b309ec17f52cb8e6e04a425b8e9f182a0eec87b49fb824600e402b895f13f65e041e58ee3139a10ccb8784510b6e1252952c6af254709f4a7652798cc25a7a93bc3550115484e02b92129c170684b274d4180b63b8a46ec88116411c5621692d28c5b00b43168d4111ba) (q (ReplayFast.packedGroup 6 0x12360218995019203148ee8251012e1a74246904495cf2fdc5fd87cf17f90096012910a94d32e2c5348ba695a715045694ad78f3a1e84bd18c8724421504854921715a714c4046404b809613f43824acf84463d92546c71b24351a7e34f8ff495171bd407686f10dda4de49a18b192ad65aac0788a9a94d3083c5e14a5d8f2633da50fc101208927ae7ae82ab1ea126de0f881f51f292536b3f88410b3520e62819418804b00945d38b8b05c22fda33cd303081220e498186af049e0024bc544099f2a1abc37441758cb64b9a012c175004a102433c483988b618b2404c0110012022233cc839129a00945d389b70e926014282851125a62f8433c862d02360f3c64e87ea8cf32e2c35788412d061c1440482f10c0e082c01e8678936f2e9c5c582d9028a22940128733129a20e442089b692bb11ac7f1483982ea25341aa80251f2a2674357809b2ca602ec3748b8b079e0dd41d896ab027a23143e1c6af0cb61a143458089002e1e743cc83048ecf1bd43bf86ed0bde43243e088390c961d9c3d185570f8520e686487c103e21bd437685ef1d42082c29580090f861d9441c47c3908260642f087c292ab18b408d87ea8f8702948f291b68a1b2bc45b844098dda4c0c37483512d562e2c3fe8207081222920bac0250a1a05d4120884917ed05d62868025129a05d428c874928da0ff20bac94d0a1a0094b598b8b0bde1bb437a86f1174e0b640a289550c5a0f3c3e183b52cfe093c09581311a9a004400489f52cd6145c0448e0b171206942a0817501192556420975b2d561fac08d845b0e91254682e8356929b2e2c476cba705be29b232bc69b0cad1436286802511cb3e5435797550dd121162ef84ac8a1b00947ca86af2d6614345fb884910ee196c62286fb252e1a52286c0252d662e2c7ca86af133a594c286936d0a3202ec4ec85b30e924524a3683cf0e0a5b34bea808902791436012899d1f2a5acc5c5809b0d5e14343a491490e0a239406285070bba211494648e5800e00e410d813c8a1b14342898501121e5a0c09e8b8a918f07d40548838918b23141108229231923168a7822f239123063098e6e910b0ed4b3f488184a2092243bc7230e52493242accf31aea0b7c57442418c820902424c7230e4e4942204c6f501da07c434288230de24d0c3ce883930b2006412184088097165c424804b10a921861a896aa90ab165c122803d1091213e8a0814490935d949d648418506594a41cc6f501da1bc43769379060a208a41ac011049520be078944f2cfd202680482291fc51ff6893822921d11fd6bc3859906ad1fae1579041055640fa3f3c6070e090abe15791b28d37042c082900687fb196c3208692875f4d1c7bd81031e1d0346068902c804b0ebc90e921f0e1600945fb423b807a39fa012c3af243a487c34d870b004a1d0c1fe823b0e2b321c90b423b8c821e74bd1845b244242a411d8ff487fb00943a186410e8a0ebc90f81f107fa143427b85090a2203b43498661235a5acc41183bb01e24114167870f96e62e7452f43fd8e861d141d7921d004a1c5490b845b1fea11ac5f043af87fa0ebc01287450e861444320870f14da1e743d097a306aa14fc5dc98dd08b62be404686c118fd1c3e01287430c820ebc3a285110a1213dc28681f10d26198407696b310465acc1dd80f10c062e9a384d56d15cd1b9e34992f92a411b963e88c788d6305e472f4425a01a0adc7f143af875e1092335d3432fad19662ad855d0c6719aca6344a1813e579a1d7c02531ba0ff425080250c820ebc3a285170a324b4c319835515f22f84bd1879d0f4218c42a08bb902a60232319c6410d265acc05492f88c6342f47d4846b2171180e32c91cd056a415a250d2fb0942180c216874517ed180e2508411075e4bec37286c10c0618c43458ae88c63009432083af25f607c4318868f151a198431946318e8a144c27e96bb01da208a301d6cd0c0512860128641075e18b497d92d32f4618c43ce87a106a21504bc580070e9a128438486038c662972250c59b0c0612844f04631804a1904bd192d3075e18b40f886950d264fd43a286130c2a197c33086310d62146c7498adf29be1c34384822714b91ac628086b10fbe18cc77d8f7f1ef211ac5678ad30fa22b5a319c2271fc6472c8e2846b14c518c696992fb0c06128428d8e9329be1b0477d8f7f1f023de47908f830d3608ee23580310a6208ea301c6311df63dfc7c086031ef23d4434d86330dce23b438747df951e2a4c3e88a8a8e1b473c8e28531212d1c26c0f8f788dcb3bec7bf8f810c063de44ae869b08d618cc44046c1820a3ef2358c8230f8a1ff4c5986b08d773bec33ccf7f08d63de232bcefb021202d2318c105201a402c9888fe28b37166c77d80fb1e1d18b615291e88c073b2477d459b81fe04147ce44c38fd635ca21bc0870116166c67543afa5f60ebc3a18bf6884b1d0c1fed2fb17ed0ebe22d802485e308cc11391c885db2b8457387d115d50af673996851ce907fe085912483d301bc66641759dde3b842988e9880073d747c08f5105560bb4429884f107e1fdc00140d181fe3cba060d04d01fe3dda028d23705620abc82b4025a216009402880c121a6088406892791029034611780cd84d64942060c051004a20dc11690d280a34bec012899d028a014405f80c1019a0344069c95121a5) (ReplayFast.packedGroup 6 0x39c649851f217221f47b897a10d2a1c8421984991dc921f61a783bf105b23a4381451f9cfe115c6498ae917ee3dc47de97a10d2a02b4219851e8d5b00f43bf8355239e3142291d7a10482220a28fc4991c7105d61dd80f081cf324c4bd82bd01ce0d441aa81750252022c21c912921d2449c38d891b1ae905d65b982bd216605d4221c6ad21d105d664386410f3a5e8c6638af081cf324c15e90b312f6115c1a8882d01ce21f487e8b1b318e3dc2073c2bd21660d4441688f705ee148c28f80e702ea101464397870886011c3ce854115e3284c04648f782ea0e441038b1b21f905d6153854702ea23da416caf1028a0bdc4164af195e23ef2416cd751c5220b46ed4e2997ee38e40568ae895e32fdc0588e3892f7324c22b8e2912f63b8c578872108ae324c714897b057a0d446438ee588c6352a390d1cb0e42471a578cc931c52115c4bd8af11dc7321c24c4af19c72321c231497b95e2239c441865b12f52bc615e90b315e235d2714cc9308ae38a4960849908c638e410388e69c53336c0a24d778f7235da6f9d5212d525acc0558ba299270be46498df31c170e4496186092a3937ce22b82f92365324e17c814508ae336a622c5b528ad27ee2db94868d5b449c1158f2e88af1ab413e8457108e27ec09192a30c1253045b949fb8d5a211c22b90b30d5a10c401c809b04fa53e473f46ad8d5a213e17b884e8d5b213c1478c450d5a38a419089fb1ee11ab6622884f08ae1ab41e582c11aea432464246ad851e0f2c1608d750d5a3dc464846ad8d5a220c21c8fd71dc51ab658d96bf0d593116427828f1cfe0c825b9ce7f216526d61608c93191a1f4c64542bda2920af222bc2fd136a026c13e92a5019253e4061803908ae1d042a384f72da2201c5488c91079656bc7054457936a09f404d80c9018600e40228007288243ec952873f108e4a8cb6886b3255218243088619092a16dc2ef808d16e6278422b82bb0d252dce30c8b7305770f2c15d4b73aa425aa4bbe8b7d188a3b945b98531217d26d64da828f109d21e62cb8df3262621e24dac2f9136947a60328c3e8b7f3f5c21695370b6216fc8f2c49d26953f5e290975f0a45230e461961b2dc23f5a49ad0fd0f961e2449a50b9a17243f28dbc6652d5646dc10d51cf8b2e022a8e1c98330ce3a528dbc011077e1c0a8d9d45302893f5e1da8fd704ed2bc61a88af091875d4cc6d88c2908f4a94ba98846a31362445b25149a292622473651498f9e1f5473850fda0ae43f2776cee90e163bb287ed2510e16494a85cc8832f4223da84bc0532995415e388871b24a9348ec338d22886b63d474c8347ad3a5b2c21a8065068e28da3c5c6ad0d57199419a96ab04360ee43c580670f8e1714355964ca0a735d474c8cf2a09b0af47c6c3cb0f7d3a661e58aa09d17048c01c97428d5b196c38086fd16361ab4a1b82989cff43a4797822321a5331657687d515c532166bc87d51add2bc69f78dda91ef23dc385918f2396088c7bf48f7a39a46441118f8091cf239c926871b2495239e390872524a1220e441924f0e164932441c7170e42495235cc2a72d0623dc35c82772d520b441a18e988d7301844f0441b88a259ba20ace8b1f1a1174383874109ee1214578841b1cfe2c8420c888311ce1ae411884148d73321466280d9150910568c7915f0d3a1ae2162c415058935067ae8d411f01097e8c8825f23f53b9692491c5059e413a758c60704352ca67bd8efb01fa3c3a550ceb124a6414c168923c94a72ca45508a529cbf397c7c04af180c227324aecee51e89106e5789246858b106c7bc42c1858a0b0205ac44112ba381c20a80b52495105620a84171ef902d605a822b238d3f5e1658e9888cf119c7eb80fd20a6089481d4fd79faa08948044fc39f3a40fc829802f207534f669e90e89f1b18a4317918e9d173a2c9284f71a1a643a411291269dfb19544ee42c5858a40fc15f9040858b0b2c16291a69ddf3d147bf8ee584be3d72160d04d23860b048f84995932a4932770c2d1058a47ea764d25323ee0b248294ebda3e2461c12f923e9d6740347f482c91f39340610c82170c0e001c1064ba3a01a3f8c1618fe892bb3404759895d2395118e231924d1746402a75ad247200a09948f94eb39a021aec115925108d64022758ceb104623e0478782d11eed3ac68c8903b05a2461a69ecfbd21a600be32a862f0cee56dc01745479a7a151a13bd0551f3a09dc81d4e99a30e48fc13b90029713085c10c80112db5230e4618b8904ee495416790549d271f14c5998be91af629446b4b87970e472a745d18d04be47da69ecd3d044a08ac7a24e81944a309a73fd0551cdf40ec12f904093bb18bc11896d913b9334628d808700ba334272fcf5d1f1a3c3a705cc09205935ce7ae8f8105923c3a6a0c2c31ea134f68c68f7d0446472249cc527127134069228f790456471263fcfc321d10b1e63f82c7239a0afc8fd4c7fa3e2490416191c28f7f3c2c2f797770f961574bca42cd92be13f43df42c7859a0b1c8d34c45a4b22dcc8e74ba388ca491a5c4d191059e40ea5c3cfe304ee453a461d00d059e3e72153c2a71185119e7f180fd207d118e921846708c640125bed1c71ea2040481f4b73859e40b25b8cb71239a469c164903e96e32dc47eb82c320ad2dc68fd82cf20812bc68c4825f23e526568fa825f2315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc90e4025800202d401280ff0e921d0c02581250a221414316899d2cd61abc3b3803d0fce082a025c0b501fe1d0c012800100961ab4472404b816a03fc3a18749004a0004120820119220854357804b24ed085631682cd03fd08064ce8f9501360b04ac840ff816a000401280ff31ba0d544ce8f95081200e404d83cf06ea1f0a0ffc7eb153503fe0128001016a1d14060812531ba2672060c68b24ed00a63018916804b000412080b5136e009406087490e86131c01486f501da3244472803d01fe57cc1e780db1826037c66f40ff816a03043a487430052009412086f51922131c54883cf0776302406d40c18002090405a89b7004a030432d8733130a00a42f786f50dda27c464888e5007a1904b6383fd1d42208c9bc842b087614ac1dd8571182605bca9c8cf719da337c06f8bb1132659d2060c001016a1d1421c972500525d4cc6e86e880530904b4b4001848202d40008029006733cc016c849151a4872014c1ff0002090405a87070e9203043c780ff01ee6014288802d04023244014895523963d448e4803310824b4c7f191c5083211ac6614201a606014e1a88c04805302d4120800103fe1c1c060878f01fe03dcc0287490a2200b41aa8505004a2c5464882ab056a080496982b300a6255435788410e0a181c3288a2d2f46094417a8853107e4af410a832f1a9618c4014815122460f8c89342b3a5123d7478786af1082635435d83b11a9508064ce811b205900b68d68f65243600b432a92d3056503fe05a8241000207fc06087491522324416582011ea2472408280ff1fc640fcaf589fd2b7a4714276841913663332100c7490556080487c42cb8f1e1c1c90e91ad1eca486c32a86290cee236c45d887f05660b2c4208ff5315e1c52165d21d243618a48d686550e0e18b48ee8a9b091a1a74af5880708ba4122159c99d1f2a45bcb29825113b9030600080b50e9207fc120969719220304c02851111ca4b4c15991c51ea2472420c8ccc856703dc3a484c70e0e009401682b5079e036e1dc83bb182633dc6768caf02f22ec2016d21d1eca486c90b8629083200b46df40c183fe0904b4b8001192202d454890e90e92030406d82ab05660b2c8f892891082041480142cb87760ed49c8894d0fd5036e4db921b01b6192c52e922081b71bd407686ed10464de454583bb105e302482240c18dea03b43a48707136e26747ca84092ca60ed41df825110464a2431382cb056603044fe80f101b6193c7b08a228597486c8b792150caa0b2c4ee8a15208a1e4c19880db24423d84905420181a20f3c9c883b32cfd07fe0008241016a1d0c03a415b848233a2019d1ad23962054291914e800343a412080b5000200cc03a8679216501d60158cf2806f0eec50b40338002090405a80330e6600dc03a8351190e081c22d93351dc901d61aa86850cfe1e743d0879906a20f3c7ca86af133a026cb4084092b6a0dd4489830480670004342868b048202d4012874500ea00cc28892d306aa2c54bd1879d0f42150422d808d02a218c466b403380ea090405a910b08b600ca03ac0b50e8a09044ce910b00ea046c085c603192101d61208001006f1a2c1aa8b15152207a479740018482000478a402ba5f6101490e4001816a000401580370e66116c09a4037848202d43ff8c90805700ac22b824100673cbc3608a908057116c000c241016a26747ca910b0056000402980330e661abc01b80f701361c1c1258ef104a201d43f982f4806f1c1c01b847b230e0acc64840379f2a1abc8d283b52d2d00ce4ce93290e89000607b899d1f2a026c3838f7f1e8a20dc31a814505ea505c4e38853000200dc019883f1ef23c840ad863f0fb63e044639696805702d4120910b133a3e5404d8f2f03fe00ac399810b249900ae8c7802b004a1d1492a8ea51e02491c985883d0c720944418887f01925104100845d217a055c1f241ff8e0e0d2428f873303fe1ff423dc26b0fd907fe7ca86af03fe46941da87de869326747ca809b018a030c12883490e6611ea3fed18b0217042c54847ed805618d4b3894171062042c42892fd247511ee38390d303fe148a1a4c25108ba26747ca809b0e0e1d14752850908f61224b928349232249249359671106221443f645238056504228fc99d1f2a026c3a2851f0192092c28497248a3f2674022930489331ff488544378f321e84a9c93ed086d118e12880c2844f3d5c11482271ef91016385921e848343a405a910b0452449c20298dd048105260a4938c88af02d4885422b845608a41138f7d0c821e843ce97a3190e3e0c7908ad31ef108ae7b2822b2436190456b4405816a442c1138f2e858326cc93b4241816a434c110910a81cf04f4567916e816b324c07383cb21923c5464984570a3e101417b92c1016a04a4b63849908c6239c71c40b58a3e039c1e58c9310fa147c20282f7258205141e58c9308ae35d47058eb505820b1c0908241093202d2202c51f01ce0f2c64988c3080a148c49a88e725b24b2c1608c84880b324c22b8ae917ee23dc01e83cb1aea0b0416392cb00ae5e0487b8241010e06942028c870879230e28f80e70796324c461887d90fa24d2461c51f1926115c5748bf7118623de13d8d650289230e1e58d75058e21f612084428a3f039c6498457054e147c17b8145170e230c390cc851ae9147e73f8457054e) (ReplayFast.packedGroup 6 0x5a5ca908f09096b089c9f88f51020a46b2250c00101a2048423587392a426374246c6571eca3fd4083921888d7048400080d10536010ca4b8434842740347f18fe904263bea212c4252359101632381f10d961b149bc842b0f8a12d49a184070a350ade0338ba304ae0ada108cff504223f8a090c00101a2191c0f8829108d60bf4246812123d608340038009080a57dc1dd80f508f61a9c22886d2891b11ac17e8b710e4111ee25e8a410816531a235c46b0002034414882fe88d70004068873d23d60a4432381f1041a001c004846b01d611ec1dd95f688f70004068952f052237cc0a2446b80020344a97873d24ea2dc403a8aac88b707fc3904457817e10b215bd1a7056e47ea21dd34123821bca21ac1ff2d5110b68f7814488574de43194425a3ba487c1098f648837106c38b8729243d106e90c8719249d10662aa8d74880b31fc6bd43e58e4a1c5c9294347927e019a176c1ff19210b0e073814484834634804825d23ed08568c391f104ba400a068c0d118fe3242068c0d301a20bdc0a28e7f0246039ea5b8fbc81a33dc407380d107960d541638e7f011610e46ba91250e2e44aa09ec16715e1039e7b880d1000218ecbdb97c3057a0f2cafb40d181a6000439d8f7080cf46b48ee82c3243d016e46291ad2c86486a025c0e7027a46b2016c4051e5d00ae02d819f069e0694be240018002019c10a80d105da0904015802d0096190414c84ff08b6501c31642418002090420a8067042a00041e78c9d1e1a01446ba4241800209041a382ed842a019c0008f9507ca00ac47282ec87cb000410a806719e60f94b668e8d05190f9603383ce81a3019c00080d10c5a0f9420ad1b72ea6619c3f443e58482019c00080d1133a0d1e1a88219042e181c003820a85db1994973405180a22502120c21505790346033800101a25aacbad800101a2199410d84ed042a106c242845d066209441f8969f066a019c1f2802d10aa0902068c21500ce000401582ed0086062406883512ece0862068c2bd15d2619c75380d085db019c015821500020d1c176818980b606249fc43e39d2a0a321a3c21500020f8cb6542ed99e60a36146916f1eca08c490d424184823d9211dc3b1079d0856000821500ce32741e7421580ce1d0c00096cd079d082690b84192435056e1d782151ec903fe05a8f2e80eb01d459440678002056c11d83f1047600040ad8209068e3b9c77480ff05ee05145c4828f082a1984b4e806723d103fe11d83471dce3ba4000815b04120bfc13e842520163e2c93c969d2d9641547bf986705da03e444180ff1fae0d4421a43478002056c11d834707e319948db92e6868f08ec1f8834705ee1096000815b084a3a9c25087fb013e184498c824e884b0f8c87e800102b6082474a9052868f0fc417b800102b65b2cb4e80112e26019403392791f1619841f8823b084a0bb43858eed11063bac1a38fd685db00040ad96cb2d3a0044b8980651f1609f41768fd7085a41343c185bf0b5e16e48f242ed80ea0d4417644259f023a0c7878e850e16109461f8f770c120ec412743f1847600040ad8209028a0fc420ac41519b510961688d76882b43f4000815b05fe278c104812320a50fc61478b890cc20d44347423b85f208ea1a4c343154108ee000815b1e220bf411d428f8c0e182441a821a847700040ad8b8914161acc11f814513c60824218828f0436019c11d428f8002056c0a28209047e10c44f18b8914161acc334823b898a0d4435c415b8002056cb55834905f241741c8415b82b60bdc1a4415b80020a3c11d83f102b60ff675383e3b0ce0e461a882bc82b7056c87e8390847700040ad82a707e23cbc1f1823a87e30be41a44391816a2ba21a4c15b00020a9c1a4821b000e4b0a1a4c2a70c0e0e42147c15b054e0004b4e80072f15056e0ad912883130d3c74a415b8002062420a828f0cca056c09382f70436106c92d415b8002056c000828f0cca06241a4821b09da11741f8871b224d0fc6000833504a20ff41f883208837199410d86ab08361c021a4c00103121092147c84f00020d240adc28f02b50d260008189082a0d24a7383e3a3863a541a982bc869300040c4841521fa1094679825107961efc1f183491d4d0f8e5508aa907c6130c0368900884b0bfc20ac2fd05f203240ad84150cca0cc410d415b82b653040088eb0882b1d042848e8b05f2051417e841512b910261f88f2e880b40b4080912487fb260c7ae8f451e1e1a7431a86bd11c21fdcb478c9d1eed0fc61f8912687c73d747be8e5f1f023ddc34e884a831300041f18f8b0e6a5aacb4e818900ce1e2c09384ed07ca215c5ed43e596361c0494a829887c700047c59141028a0be417b969d2d960194c3383e3057a1c2c77688830f063baca9b8fd687c70004b65834986a24132198c0072a610cbe2cd869e859b02a43e242cb8afa3bfa160c5cb06e6028c3814211884a084477d8f0120190ace07d902c848348748ee921b242e18a434e88dc842b287c90c40d181a2442a100c4190cf62c820adc28f29f103fe55387d3155d02d67de80f9205901d603a900701f2414203ac10702023e7202cc059254100ce15a92cf1e25009642c95392a69000605a8241004a00cc07f80250002090405a807521664c0cc6e840881ff00940008241016a03fc016815a81ff5e84674804b90ee)) (q (ReplayFast.packedGroup 6 0x5b8402781f50e5a016c06087070d465a5c0858355171601d4363934f0d66092c0088009101259ccba289bd0f4628d4382407580b6051436b8cd70c8602c403a410b80060004396873100b65a5c0a281072a86030435180d10495041e00080030e62051445891ee80bb022c9fc859700ba10f2060c0012c06000400187310e5a009c0a2872f0182550c08296e1025e2a42060c00300021cb43988027028a1cbc06084910882041c000849108ba000c3968731004e1cbc383810b02662a42085c3af16fa45bc90d8f3503b6485a083d6e122ca272c1628ccc8183000400186a30dae182c321872d0e62009cb4b835506a210ec652407580b601d4b28404f87aa0f5c68e402981823e72001c0010006013cba98c530051040e78a92c900b500a60818029020e013c99c8720820f000c00086a9009e040cba98249050a1b24085810723d61ce402d89a28217000400186a9009e5d4c0fa810304921b2472b824f001200449bc87c526861ea4365828504a24ae4157805b0856101c1fc810b04110abe72b873930f604c4043804b04570cbc54841078d5207d49bc98b318a503f682280fd2431040e027800100061aa413f9753049103ee07d802e81833fd4081900680eb041c7ef404f8006000402780c1140e3dc4859404f8002000c49180750002013c36580c10e8e122c284851100b6000cb4b8a9106aa022c1978211813e066203ac2fd00060004b36873d009e1b2c06086a900ea0844068819884235a5ca908c992546119a104d1ad22de487c8228699242d00be02d91ad22de00bc90d41eb8566442a083cff51fc618ac7ce404f8182041c02d870700060004b4b878f009e09441458d3d224d013e060810700b6335cb4b87470e0e0004001814506aa013c07b88b10a2e2e2c058821110120662027c0c1020e016cb4b800100061aa436b8355162a190c3228627028a335c3c78707152202bc06496511fbe3fd48068fe31faa401416d8653299607ac970804f0116020c46d84110076287449741eb9fc6425c77d41078002000c354827f0dae59b439e80c1020e49f417e927700eb000c000966d0e7a0304354854715224a8c03a4107ad2e0bf42a38c99020e119ca9041099e0e3e72068c35511d1030600180c112460002060c0010006030408488b104120af485980d109060d543ce8cc7045602340b3918903d6259c0cdc15317710346000800301a2030408488b1041242cc76082bd0c76106c1aa879d04565984c428433007e1a4465c819b0cb908ae5fb82bd198e39840b3870d16720abcb8142098002000c060863b2f11042606080010c764b1c00140d3821203ec82840c1800607d400086a90e7247ac31d873b04120304069867f0c4a4d3c3ce822a855f0884844422b85160f3c0988c5306ea0dc43ac40c181a2000439d80c101a7034cb4b420980021cec39c8003041222c40cc809f0261089e1d88248841300040a2873b01a2000c74380c12d2e5484b5980ab1fea3f8c1108fd4820f026c9be40d181a2041c02590b283d742fc38c90a881a3041c025800100061ce4068828b020a04d454840d18006041c02580010e720344458813481a3000c00080d11521041e000863b00061aa439d827f0da10416082810724321a6c7bd4107820e04247b241059fea1a6c77d40d18d5222c4125809f065d023e08281ea80070344000800300cf00f438f400380064ce4033808f044e048601390b2811f023c03380030002034432390b32f461e743d08c870a82048404640db95de1f4c571408f80020344148820680cf0004068952f0e0e019c07b82fd2c06094410480db004e46b48ee921f1eca023c7fa42098002019c06882fd2a5e13b2033c00101a254bc1048227004e2a4464884a100cd089e00080d104270a44b01420980020344001952f0c8e1cec39c848d15225e8c3ce87a1190e150456f812184561c32013c227004e46b2001c12100060d1c39041eba43e1c4490d41058e321c9c92940db804e07ac1084027844e0412012ccc515d1000e090800101a2191c0f882090006384401280270e8e196408f851103fe59ac4fa97a3192215040469127221608a4386402781a26374012c003024200943a3851701a2144496984c7041207c400086471c22208c07b87b50e0e54bc0138c91084a2e2c15780da804f4fc41138027020b0bc47a8402580021ce4068800100060484a9781348007000406882090242000c0128747007a191c0f8820d0d961b140829213080a56ec07641059cae208c9bc842b0f8a10a46684025807a3c2c2f7864703e21ce4b6391eb0d8a4de43e280252685000e179820902421ed438384350562084c21282b7020a3d7412b8002856f048438382090f6a000406882f3086a0ac421284430e8e2ab415b82c7028a0eec17484048563089c25a91cd234e46b41588aac888707fc1978aac886b0bcc09082090002034432381f10e7247ac2468823155a0eec0ff80f1287211ec2e286e685e70004a9780d084130484235843509861d1c08f844283d70bd40018853107e0bcc8e691fb24a60aac0f54027a35a477490f8f6524360824013444388865a5a261c12108d6000406884c331ba13b227fcfa9200a14c480744ed8e7204d2179c6bf24610ade15b82f310a620fc91682572469130e14d96ce89432e8c0828d4088d711ac09080d10942) (q (ReplayFast.packedGroup 6 0xbf4001926506860f3a019c0330006000402e806700eb3c2c2f782f730ce348c10c85b50b92181c5f7406780ba000c00082f7057a05141a896031712039a031d19120760b248af405d8066000c02e986724c9017600182bd06a24992019c0030002199401987310e5e5a7c097403380060004019805b8cca1a8c37e8d6d05ee1aac27c86d48067000c00086a300660f3a025d2c90fc637b43cc87a127e500ce332847d2d5500be1f28711249d00a6924904f059247ca013c1f30d46199458d84690c49000e0008003005e012c37a805d004e00a401986c90d8e2a92019c02f0006012c37a802900021cbc02e80f1003627c437886a32be900a6001800100961cb4398802900b600bc01388b100ba1bd4397870703fe29fc6458c8909b24864828924b139600cc8e34029805e000c0258001004e017439789f10de217bc35181f10c8e010c14d8ea126861b5c29584932a4d009e02e802f0006012c37a80010e62009c0338fcd14560004001804b0e62019c396805b0e5e00a4031406780ba012c017800100061cbc4f886f503e2191c41181750006012c00086470e5e009c01e805d0e6200a4106828503fe2ab2013c04b0002000c397872d0e620414013806395220176001804b00021cb4398805d00c654bc458811700b60bb2031c05d009600bc00080030e5e1cc403380da80bb017403a8097005e000c0258001116254bc398872d004e1bd439786db079e0eec07a806302ba110421686cb19da335c66f837f199901d6001804b0002017445887310e5a009c176405d8002000c02587310e5e04d2029ce0d1c2e38cc2648e488097014c025800300020bfc148805d1e2a59047b8405d80962a0c01740538096000400186a305ee014c02e86d5140a1b443038d6d08a201d47c881232c8a151c2ad856b2cbe3c5203ac04b05ee000436a80030d461b443038d6d08a2281402e802f00a616d41e590c91e2a1f1c2a3856b023a12fa02ec04b05ee000400186a30daa1b4427c97e080a70bdc3518392809700bc2f780030002014c06080fd00ea0424081849106aa012c9fc803900ba00546f68436809704240258a9102b6041c07d8cf2820f1a8c32d87e30dfe12ec49241038002000c0298075021203f40178fcd020e040a084d64101f6016c6744107a6060d54416410380960414548407581fa0304029802f00060004323952f140e01d4b2080fb021233a203ad7a30efe082c643803d1286123456f8aad03fe01d4b9987710f5255aa07ec0c100a600bc001800101fa036c458845681b7036c7e640fd80a60004323952f041600f409a40db879e221409840d1964628a40a98af28183014c00080030182034407d805b19e503463518f2280eb5c0c38682ab23e6428429891fc80a700bc000800300a603f406d83cf08f2121c245807507764e44081805b0dde0344083802519d20b8c76541078bde1f041604103940e116a07ec0010006014c03a80fd00b63c5207ec00300021a8c06d84f90dfe184c30384870906014c03a97a3140e153c390854303fe023408f9703004e33a439391c9055647da06dc00100061a8c06d8001000600bc02986f902060004060800281a3323c64687d51915030635186470d9d01d6351865b26aa1bfc25b92951e45014e017800100061a8c981807506aa014c07e84830916030437f85210c0e165c12281090d5a034438186ee8183122c25b92950116030207eced50001014e01780750002000c351805309f21bfc303930306a2042460240dbaf0a1bfa029c02f00ea4c0c00080030d461b3c323805b00a501d600080030d4618ec32d86ff096e27e4782403f81b62ba2017c00100ea191cc638001000600bc01f8d2d024101d601f802f00060004696807481f703ec3948725243503ee90c87272495034e7008c0680eb016c859403f800203ecb36803f0232084c17b82c2807f000c01780010d4603ec37e870108163054069807505fe084c1aa803f0a8e0c8201fc08b2f02165c01f843c81f700bc00080030d4603ec17b87010dfa102c9a487f081f7000401780d304263dc407d827f079626d207dc02f05fd034e0008d2d000501d601782bc805300a406980fc805f000403a86cb0d92000c397872d0e6200bc07d810702160d54084813503b62c541e78ca5073259fc86a8c131bde2e2a085c1070002000c398807501f61b2c364872f0e5a042466b8a91194a042c08241db8b4a3f32085c06b15220d5458a8d251715042602d98c7004d041e00080030e5a1cc424c969681f700bc000807504a2000c39687310e0e54bc145805b2d2e1e3c07d80f7022e324408389eb02160aac8a781092391042e8af91f7021318bc1774107a35a45bc90d8efd1ec903ee000807500061cb4398952f00b626843658cd72d2e00bc04b828b0e5e1a8c5488c9106aa2c5407d898110f207a44f540fb8e5e1cc47668ecb235a48648ee82bf099e139427092151332337466481dd0efa12ec93f402f800201d436480030e5e1cb4398802f05360a14105803d0ed60306013822a805f000403a825100061cbc39687310e0e016cb4b878f01823f0c07d8107005e0bd46488853056a20cc8a78a09239103ee02d8fc301f600a2060c00300021cb4398805b00ea0a2c176407580020304b1e8074820f3fd47f18109201101d600080030e5e1cc40a281072a86) (ReplayFast.packedGroup 6 0x4a7ca3f420184022fea122cb6b048a3992124c4011f0909166d881531ca638846728e7284034aec5fe808d023a29b407d8be10eee1f3c100891f17ed08ae98c835682eb054c4e7411da576047407d838717f63b7c04681751cee38f44ec80ad1b62055c1048c772e160d3c6fe8ddd035a072c9eb4209815a3cfc0d594ad1ca613ec7104175823a2fec07d8387011a3b7c5b58e3d1b6205442bd80ad0386289c40d8e21101e22b4a8585370a6a37741ec81751aaa0edc991945882eb05445138e211e7e0304bef8e52823b05d4046838704120474056822b0f9e36cc40e81ab035a31e4b858dfe845708241c38175011a04742ca85ff045609061e38918846306b440e422b815a084cc698dae842702b4263857928da14040e78f3f31a6368a0e7cd5522fe5284630411d8b2a17fc263937b0b6e03ec7208d9b03b64ecca3685011152381c715889d039e38b408e8c5c841305d42ca85ff098e02342bc937b0b9a03ec5fe8be117721d843e78bf728da14045eb982117d2600422594a1083a570445780af0cda19d436d8899028a0c84722874282eb05d410480ad011a0e1c10a821331a608763e78db2842b0234c698b3c842702b41c3815131a6289c6d7946d1b2908265fe808d0eee05d4100c76d0baa15e41c38bb915f2059c3b0815327ce46841e690b1045e2e2a0bac0fb1c82062407d8e31070e05d40f5c1ab2c12366a0bac0fb03120e1c0ed8b5d18ba51b4703806f02ea06a40eed32506ad076e3e78e38831303ec5f04175811a3b7c7c3415d839e51144c5415b8802160c2f481790ef2169ca1d40fb9a3e557c07d412fa0ea3652090c0fd16d503ee2ee92af01f50476b8e87b93101042e05588fc81f703ec2ee84f50bf903ee07d8b6b12a203eca8b80fd96de1f3c5b440fb81f60e1c07e95730216047453d92bb0936023208ed2bb01f602340a8810b01fa55cc2838e211ca624dc63b410ba57603ec07e808d02a255cc1c381670eda41fc3b08109893630da07ec0fd0212394a060c1ab02e20302084d2bb01fa2bb407d808d01fa17742838387021217ec2af935702a2175c710899b1bf904260a88387021222cc4108d15038606ac62680ab072a306a084c1510a6e355449b8e2081fb03ec07e9517020739443e78e5481fb03f4a8b956c81fb545c08180fd020f4aec04641058f9e31e207ec4d500de10041c3815101fa206c4508d15038616a40d680ab0956033c06c938511fa1f946254103aa2e141c70e87cf1c4903f60a8930881f72be407d80fd14da2fa4ab987e516f503f6a8b8ae681f7141c5eb40db9bd637c436e84e6809729f46348c5718ba31842bc80af009503062bd8d1502a2342a05acdfd16d63f4463b408fa7b63f1a03ac9bb223e0c9c868407180e62e62033cf2d222208c4867406582a2588c9b940638162133493081272035016e1f5892480a30dbc8c9404b8baa2a5a019c0ab1fc100be017806d00e22d4a017cac900e62962016d8971625009e58b8cce80072a149d18a868003009c000802d0006018401782fd0e621cf417c87fb1d4e181c30886690dae506c07880ef030e0edc976402f800600bc013402d800600b4013402f866a0ff2016cf0d079d00a600580410de5009e0148003005a3a5496d800124ea260c01391c301b60af4b54952105f2051401788b1044e5acc0558f9d20060b44806402f83120b0a016c00300525a7c3328e95004e0004c3380db2d525a5ca90805105be22c40f58ff480530004013804b0052000c0198f8d2a420af439e802c805300cc000805b005200040138033009600bc0328002805f5aa4017952080b7012c01980030e420af420a80508097000c000804b00b600cc013873d005a018a02ec60700b9018e5488aad0e760be40a280751ae63b2403382312a5e018a03ac92306922e22033c06706a2340202dc04b0066009c001800105fe0a5413f8f8d083200fc05a8d72809700cc02580030002009c02d4065882a0144556405b80b600a6197815b11621ce402880291921016e72b81f315222ab402886a912463ae414686610c765a74b6596a10a521e1c0088065146e093c3cd8306809700cc72b8027000600040258415089e01440608c91011e00a4554404b883200bc01f4033804e000c0f980010cca5aac10d8017009600cc398802505fe0a5407f4033ac8200cc02d872f02b62a4414686471631016e01280291e2900ce35186fd2a421cbc0ad402f865e22c40284029865e54bc1464027804e0bf400080030066009c093812301f60a54a97805b00ea00a4c7a8e991af500a61a8878f116254bc10e821902ba1fc422e840919223b246b98029005e080207dd6cb06a249ea013c001006654bc01380fb1162014407e8747024a0a3464840fd81f6009c7f7800303e60004330863b2d9619ac07d8033000222c402896a91362000a07dc0271fde0004019952f000607cc332872d2d565a7c10d828d00965a5c58c86c90d8e496a025c8610005009e00080332a5e000c458802700960144648872130ce26c41f1404b800200cca9780030d461994b5586ff2d3e012c14690e2804f00cc00088b12a5e000c4fb802700a232446bd89b1051a036e1a88e94818307cc330863b2f221a42025c5ed0cca07cc1a2804a80cf0904759806304ba08c48208d731dc23a541a1821480bb184436b40338066)))) (q (q (ReplayFast.packedGroup 6 0x2f8495785cd25760234a0c84c714da2be45bd850306a62fa41008bc322ce1dec0bc82f7083d066e15880fb023a0a4c1558be125760234a0c8a6d17ee140c5f486dd033648e2158c10b17ad0aae08e8293314e29b2149c29305360472149c1892576023408582aa835f1b64046816702a608aa085c11d035e042cab281d986aa296a0d7c1af0216047407d83870b22077414981ab1e7e26e40ec4293809a0474085824186aa2c120eec35516b906bea3685e7009a047407d8be128324aec9578591098e02342e68b7b17ee2fa4292844b01ae1b74ac7889f11462254bed8145072a07745e781af117d042e14985910482042ca36956505622ba2149c11d04824aec046810b06a20634a36956501f6059c14942b18bb201341c38adb14fa133436e81ab156e11840a787b7095e071a157c6d901190906ab28a6d023a4abc2e69419098e1644085946d009a2dec5fb8be902e2112c06b86dd306e06bc4ea88fd179d042e1c380fb009a5594a3681890b224aec76f808d02a22b5471c8e2b18ba1b740d5854480cb0d545b7404d80ca01345b7835502390196026811d070e042c95785b7264a4aec0468bfd1bbe40ac0b980ad00c9042e02680fb1c81013608e92bb011a042cab28459048201341aa829b053b2cf45aa8b611662055cad6429b86aa2be2026c241023a4aec04692af0b6e4c94085956508b2629c026829b02a20a74a9488a9113a0f1caa581e1019e05bc7048b9900e6337a14ec2b51aa50a6e0ee8bd717862fa445b8ba68483042c08e92af0b6e629c99280fb04820ac41aa8af6809b4aecb8581670099090608e92af0b6e4c9495d80fb031a059c026811f97c2370c6cd95111bd10136085845901da559408e92af0b6e16d495d94190b2603ec1ca908726b20ecc08d811f094e30cc9f289a50099042e08e92af0b6e4c9495d808d0536042c14e82af04822afc55b8acb14b6055ca94970b115236d45614241855e0a7407d824114a90abe08e92bb031a059c046829b02a20a7408592af0b6e4c942c980fb157e2adcc0f951115860e549ac80c9028a129c8478fac853b0a6c07d811d25764abc2db9325053a0abc15880ad04820aca15acd951b7a38746408de4856702340b38b3116d22d0459e83a90dbe055c4368b4f072a0ecc0648faa856338e46ab8dc31b362d7436f970b10da37a2157c29b070e042c08e92af0b6e4c9495d808d01f606340a8816705620e541578151031a0aca14ec29b070e042c08e92af0b6e4c9495d808d0b9a5064263859301f63d7c120829c85670acc0379386856736346dd95111bc10ac6064920902890a7614e80ad055e2d845aa8ca916790abe05681510af6289c0e18d951b7a408440d429d8bce14947158dc31b36381c5ae84010ef605cc0ab8577269a064a14ac0ab0529042e08e92bb0482059c085946d05364abc2db9325011a03ec55f8ab715d22b5452d81572a222b0c1ca8b2701920514bf1908f1f5d042e08e92bb283213ec1208167053651b495785b7264a023407d810b015a0a4c5a08b61167a2da436e815710da2d3c1ca8b270192051488b8fae85270544ac180c9053a0a4c1ca907b20da1c8c6ed8daf1a4237ea085c0fb070e370c5ae8d9b02e654446f4810b00c90a6e536811d06aa2be495d829b03120234155cbd70b422ee214dca6d257609040b3946d011a0f345c58bf705d62be45dc815320d90a5616d8fb884bb02bc536424f8d6e1672122d2dd2ff61d220cbc0731a1253ac0cb420197d22f5c5fb98210dba09220eec7a7179d04761278201023a4aec046956503ba097412281211a320a3673b8e211b6239cc6738e52848b09741278201023a4aec046956503ba05440c681671cee38841228e730a06137c83b425d823a077448f8b6b0402047448f92bb02ce14642ff855b26da16cc127808d01f655940ee81511c4208aca9488a924ce394c22c915710b631da127c0fb03ba38f208ec1dd023a2bb2115c4c907b614bc91c90c30db64b74bfd874083bb080407d825d2aca4aec04681dd0456247c4ec8d19098e040c7208e251cea100433794ab1b6508ae0ee80fb0402097495d8edf011a55947208e2516de0f6c0a88a0d115222bc44e88990eda36cc0b38761260e431c63c83cd285e11647318e5483bb080412e92bb011a03ecab287cf03ba247c4ec8d1903b638742638e51080236bc11594aa83bb1f3c100825d25760234ab280fb070e0a343b6816703ba2cf4ba6821516d22d540ab80a70a320bf41ed8135285e431a0eec20104ba4aec3e78777011a559414a81dd1b5e2a54115c67519e50776100825d051a4aec04681512aca1f3c14a95291152241493381670eee14649b682fd0bfe16cc2db855b04560774127829b097a455c36d80cf284a313c71a8c268537368c9838c60849f132483b422b84024aec04681512a5222bc44c83db02ce1db42bc80fb1dbe0e1c1ca822b028a02c412785a9035611d472e8c37216209ac8d04295a57602346ca8e1d260e4db462b83570b6e4c92148c4c90bca224c94c428da576023407d81db16ba0a346f4822b1b364c1c62e428da6da16dcab28e070eee179c95d808d0af21494a818c5d08b24c947158d571b861004a248e2e84bb0474577811d04ba4aec56f4285829e4afa12ec201023a1ddcab6946d15962adc54a86751521093e1ed8151141a) (q (ReplayFast.packedGroup 6 0x2fca025c0e909b615b40f24049809a066c0c481af25760234ab2804d2ae6012407d80a9281e073c085804b1a32276426381bd1b6238847298c0b19ed06f6054852518e636b46378e1b1bb6393c2f481570aee291c0bc8401247222a4ab488b4821703ec0268189009206bc0e780a9281e4aec04695652ae6012c68c810b18de376c63a8e1d037a3942085c049035e5594026804b0d2a346407d8189039e02a4a0792bb0eda0234ab98cef02160bdc1ca81bf03a235520dfc1bf245e055c9d9871909ce22a4195889d1b9638146de41d18ec261dcb9e8d950ef205e420f410b93b2131c0268d1925760234ab2804901f60e5c36a81452ea60f3463e86db19be042c66641cf9c7a02a4a0792bb011a559466a8d9b2992370a0d7c04d03120e1c02592bb0b2a17fc0d781cf15da0234ab98c77041236c20e7c1af00964aec1a78189011a03ec76f81cf072a07440eccab715860cac55f41d1872a0134ab98189070e02b40e88c370462313a0e8c1ab103a07246c594fb1b09073e0d781892576012407d86d501920f340a2876d0162073c64f901d0d6e2ba20e7c0b10eda5e4c6378fca835f03ec71e804d03124aec046957301f60e1c0f58c5c823b0f6c70e404b92a20132024c189009a03ec1c394832ae6080408e92bb123e0234a36804b1cb603c43b68a7b1aaa079c5a88c250092417a025c11d13b251b40c492bb011a013448f82010152503cab9948301f60e1c02581ab035e58240e741af835615e4b0481ab1b2e36046978ab11b1a05e43bc80df0b460742025c189023a4aec046857913b2131ca36804d123e02a4a07804b2ae6520c07d8e5d035e07641098a7314ee0e541958a788427062408e92bb011a03ec02694832ae6247ca3689d9098e15e40258e5d035e07649d988af11323b7c1c380ad103a16a40d6814508de0e545f541d994ea30c4616957e835f062495d808d009a02a4a079573009603ec60c8c2f187a0e541958c46823b4aec08e8201009a0624ab9948301f60e1c046816703b21464ab281af09362d6c59d8b5f16a6055c11541afaaca146462d8c3518be2c0c0d78c5483b306240b3808d023a0804026957329060e1c0ec81e70936296479f8b5e83cf30d40ab81e68403066c02641e781e21db453d8d55184a408a0ecc189011a03ec76f804d009655cc1c38c5d09362c7c59b8b2b14aa0e540ab858b168d047602680a9281e1e3c1ab410983562e14978893080970134128811d009a520c0c4838703ce012c0848201123e0762100d2bb011a126c5b54109835602c4ab981092576247c04689d9103a073e0468213156d04260d580b12ae64aec046881d02120852025c04d04a206240f383972ea61b6cab99483009630d462f92bb011a51b40ab923918a9012e0c481e701620134ab9948301f60e1c025820125760234a3689d90af2131c0e74201816255cc57f98d3020d012e083818d016255cc128852f009605443b68d5502ce55940648fb083cf03ec0f38e3d009a0624054940f04a2520c07d8387072e5d4c36d820116ba4aec48f808d28da27642638e2b0356092440e8d2f1b022ac46c680df02b509260d580ab15722a8cabc8ac48403041c9838d9a83cf0134ab9829283bb06341ab41d99ca63cfc576404b893655cca41815100964db428c85b50bfe15743e286db18c248e462b404b8a5e06343c7804a837f36546d1866f083906260c4804d01f6066c95d808d2aca02a4a07957312a2346448f8bb917c22f5c0df8bfb0ec219bc20e8be8837f2de46ed8bf518de2f940dec77902f224ea0c4c04d03122fec0cdc3c721910626536804d0152503cab9818917862ee45e78b7b2b4203545d3418991fa09441cb819b031203ec12880c914da03ec5938bf7079a5e4a0cdc251072e066c026930317f5066e128839714da0134980855d290655cc0789753076a1e3c07680fb04a2032405492bb0bf617fc3b685b70e661cdc3978c3317363f6c217970d0c9d047686483b5072d042e1ed85770802305a025cb0514fa315c63b806f0095036e1ed85d5049103062b5855d0889013607d811d0182036ca0c92bb011a042c720804d314e140c6d98e750ae63952026c0db01f603040858e412576023402681ab15de06fc6d9404d809a030463c410b8182042c07d80db018201341c38e4118f22bbc79f8e550b223892085d5651c49036e5fe80c1870e066c0ee811d2576023410080db03ce506426380c103b2629c281824f028a0e5408581bd06aa2d820dec6dd139e06f40ab92de849f0f6c058810b0d6e11c44498897113a22b4993952902ae368a085c35516d1036e08e9419070e042c0cd80c103ba4aec046820103562b2c28198a7098e176407d8e1d1c1e36542258157049e05141ca80db1a060d545aa424f8bb202c41274201823a4aec046941903360774085804d18ae0804c53850318ea30dc2b98c60840301340608a7c83cf06ac0f341dd8336047407d838705564aec046849b03b903060cd811d070e080406080ad056206ac95d808d20660d54a568b3c85630804060819b009a04741c392bb011a40cc12040c18402066c08e80fb2576023406081dc85570134149c0fb18b908060cd810b009a04741c3820118ae06ac4dc83511b79030602680fb070e01bc0608c5c8403042c07d8e068337042c026811d01f60a4c155819b17ae) (ReplayFast.packedGroup 6 0x7342e198e50be217cc1ae98e7079a3c5414983012212439c110822921a208d488e42938526376a178c4ad10e5071602d970b038a0d5417142ed8ba613ac40188d8838b17cc02d970b03260bc43c7951902220bb41808001078e07141cd96a885e317cc02d970b03260d5408882ed025a0c0400083c7038a0e7c73b42ed871604b2171c5f32d7108d634a85991bcd08262f982bc838f375464380472c1506f61cb8001028a0e3c1c68d8a83270d3c02dc19300b5063e2018dfa821b44e4109405b821a016c1ab41118412377a02dc10d068e06f417a81110766016c0a785810ba6063c405880d101e217c40c88cf038e502483187dd028a131c17c82e305da0bc4684823485e30be4666931d19ad0bb617c8d53263a355a171c2f91b7a4c746e1418f829e542c0c7405b821a06f417a858100b62afca85880b10be0bcc577410d868e06f417a811100b60d241a8810d26b9044e3e88e52821b0ef406781870be65a5c0a783b3036a17cc036816d05be203440882e3103219f440081c70226051426384d9072a60fc000810d05da3b443e885cf1caa0bc472042ed949a38f472986cb17220bb404643498be60d44a90434785ea06f402d85f3007e0d141a4834708310d262c08e751bbe13bc9a8950a868f17cc2c087d31bb633f48594111837a160402d85d305ea053c088834706a60d441b18db902e6542c406880f25de20644678de5038e50243ee8145098e37a4345834886c7174c0d6961107161a0465743538ba617cc1b183532a910d8e2e985f31bfa0d4e0d6838b0d025a5a1a4c2f92b2d0d1e2f9952115865844183c351157d04462f98419057a00fc18587d3060e37ec1808110861737fc73a84ef173d0c1e2e987d31bf606b49cd838b0f4e0e8c1b142f5837a160402d8ab7025a36cc69c83511b0a33f46524243848624a214ad11b1629071e1c7929c837b0c1c0de83b300b6071c054940f2ad61f245b487850dea359c18783c1256a288a0e3c307037a0ecc02d85f3167a296c5b481c716de25144a38b3116820ea418582f5076605141c780ab00020a540648fbe86172d0459883a9076602340b3815720e50bd617c82f4852b0e541d981b517220a5440395ae852b0f3414a4307837a0ecc3ea988f21922daa17dc52712c50bd61278306852f1a2caf841bd969e06f405483bb281e2cf4aca8b4107da2cc20decb4f167a071c0de8b6f00b6078e1c581ad0ba6296c5a093d710de234c40f90632de24f445aa814b25d62d720e3c351121906f65a7890d167a023402d85f3071600040d681570aea174c52d83972a0a5bc45ae989110320be436588cd1366418c5aa405b80b60eec864835725c6016a0c9c3bb219225420c1c38f0001016e02d85d305fa060c0e381bd0b02053c0f183b326ae56d486a95af02de0e1c0a280e1032620344078819119e070ca0480a7098e04d4ae4913527b1078e1a380e905fa1f440f18dfd2a2237720f1c58103c6542cb08880b1a9e217c6848cbe83c717cc6dc8dcb173e0e2c26384d1099600046de811f263a0e5a0dec1c70306016c17e85f1121a078c1d9935726b243542af8565028a5e5458a81fb037a2d0c599820f05b226948a541bd96822cc41d481bc83c7016c0e3818316de03a42e985f30bc62d84aca8b4f168206b41cf87a7071621b49eb80010db61b8c438839701b61f5c5ae95a708960c2c76e85ac838f060c02d82fd0be2071c1d9935721aa157c2b281452f2a32940f18d871a76083c16c82fa83c7361417a8d38838f36cc02d818301d2368c69c8d8b0f4e361459e83751216218c6848ca48307016c17e85d30be60edc0c39319264a0d441e781a9070e0e5cb4b890d025a053cb0781c700d620644669409098e04d405d829711f2419c116906c825b54646d840e98a0a03a42b68183025903a607493210c2d016e2e985f3069206d41d990d52632167c9ab959b03c603b42b680e100fa0e1cc48858106a6376cc4982bd0832622c0a7950b1016203440789051032233c9db9409267a131c2688375148a387c71d805b27c90dd63bd83a920c90d4e38085f3083205148df82dd079a44521a4c34531220d246ed98932c2237ea1a4d8930fa60d1e6ef96111bfd0d162f983908687367c69a407da50224a202dc07d00b508d603682df05c6174c6ef8e4102e608d434392ef1c4908d62e9806d05be0b8c1078d2927fe20442638843046a19b43a486cb1c82286450d8822865f27b44f788231bbd0c1e5988b1514b64e9c5a04305997e36e467e8ac285f70bf487242f585b20ea488642f3955a2a446848abe85c71f74b1b82e285e32e4404642ef87762e3a176c67d103242dc7ee8a0c85c7139408a40d18a5e034216dc45508a50b1e29783f282171e9c94540db85f6042a069c4c901b5014e0698052858b165c68942c38922380a160c5631ac50ade35783048133161404c41478032051a15ac52d11210ace3d88d0c85633bdc5e042ab9fe23fea149c7d51bb9093e7538217030a50fa124caeb07522aa2118d8cf1bf508ae6fd87d31bfd08566b48e7484270e3400042098fa23772100c6cb017e14444fd41eb891e11fa0e8c2fb017607420f3c5110e8a1d1c33f88c883a3145c69f41cf959601cc54841bfa15e489c2989232837b0b649d441afac36235a0c4d67f0545042e288930c81f709a4870404d979a))) (q (ReplayFast.packedGroup 6 0x30846ff836316dd06ce032808d0062055c00285750036174c2f98c4f035a5bc41c595051032000462e88cd072e1b2c46c82f91366315a032c031000a02342f983650366019415e83bf05261c840bc8575183a0e9c2778c6f25fd01960d9808d0aea00c40ab800506ca06aca82930300ca0d54c484065835615d42e9817100ca23649b084ef09b2080c71c8e1d31166104a1241b386ca00c4002808d04620dfc3b0818f311241740d9437f86aa0dfa118c1570aea58d4118437f86ca02340188157000a0dfc86483b90732608c5f88d1107162d3a1bfc5f308326244880830a86cb02340188157000a006c2e98c7506ba134c277930329b21fbc6274031800a02342ba801b00620d9461b837f1b0a34e419bc0d5184630741d38cff105213ac26c8d9b109a36546d184f3066e32921bfc3bf06fd0b5671e8e2109e61b6c16a969686cb00c4002808d0aea006c6c58c3706ca0dfc054940f1b0a1d7c69c8cff2cf618146cd8da330c636521bfc35502590d9601883552095044e0898e54869332ac6ef434589d626ba19bc6db05a90cb66ff8d4f1eea3792183c987131213ac26c8c5728723182018c005011a15d401881ab167a05c403293610406509406a8d388407054441288271032203c6354065919e203c46688191196499c0d5815102e250946ad90b68063006c61b4005840600c4002808d0be6327c03281ab0692055ca99952111520efc9338abf27822ab2101c203000a4c0c018808d156e0d545778a5b17e20bd61d58306840700c4032c01b14f900c6002808d069200c417e8065040606ac17a832d069e0cdc1da8481079e0e1cb048ddd074e35e219bc1ab0aea3f3c088890702f20e1cad292fe865b0234002834900ca080c17a8ec31cee4c1c48642f582ae15d43da82f5121a0d3c088927307561dec0bc882725fe0cdc68842f58f6a17cc5f883ad2d51080e032803105fa02341a48157000a006c1978cf1076a54cc459885d079e0e1c1ca832d028a07ec6094065806202341a480052606080c17a83511bbe01940bc81570aea174c7f092bf25ea2a24232838f07b2330472042f5840602341a4803106a20d540ab857530460d141c7814505ea49cc1d5877b104e4bfc19bc863066d0d16c1194931a22206c1d5880f26e62d02101c0052606006c63c80310692023400d80b586a2310c3bd83550aea149400d85e3160a05cc8dc92f5151202d440584c707b2315c45a868b0b2e0ffc21e40b58aea14942f1820326e500c6002801b0be600c41df93030526134c24083a70e4100c604685f3057a0d141aa801b06ba02d473a80311bbd02d600d835d0fa602d46ed435d98f21f4c63a4349800a006c61b8349077e12046c283a71a710d266d9808d0f6a04b41a4835516790d263da812d003630dc1a894fd1b090d1ec498303a606412a0e6cb3116820ce458a4177a2fe317205ac3ab2b026242018c7d33122591c6be4005811a00140e680310152503c05a81098aea362c6fe8db91a9e1d840bc83a725fd02d60188005039a432404683550732362c5f88b4e806300141718005039a02346c58dff006202561aa8b4e80632fc41d583e8800b0d1c018808d0aea0014054940f012a1134054940f1b0a34e4a38882710c6425204acdb11af237740ab838b073626aa002c1ad0aea149400d85d30be6178c096952102ae0e2cb1a8b852c1200047e78817103620644108a4b14920e5c3d383a5016a21ac45688cd0b5a02dc94183651a22042429a94d908be388418186a1012a05dc25183df00090d1e018808d00360d1c054940f069230dc1958c428693006c63b434780360cbe3728c7685eb608c5a092f51fc22a241ec846505e900c61aa803085eb264c6e14031846a023401890c9073202a4a0782f502ae0e2cc118d1085eb0e6459e8151268900c611a808d06a2608c0188157071634441d2839d1bbd00c62f9810d167a00c46d942f396aa0b2c5ae42ef9b7a0b2c6e1423586aa08d2156c3c7000108d61a8809084074bd454484131015073600d8c4e838b0e3c0a241b3a0960a4c0ab838b2c2906463ea819120960a4c0b48b6a8323006c61a8b032c223102059cb4127363612048c01b186e135c5824031874a1e9c0d685750a4a174c2f1815128ce05c483e8825104e566440c867d1172203c85b8a0d01220644018841701661fe495e85370c6e0f820d4cd0f28f5064e16b86ea81cb4bb4b4581e480b711cc154401b80b605f4b858193038a22341dd85c903ca006c0d495df0f921bd40728db91a9e2b0c6f584d9197e083c9ea873721d90396b8582ef072e280407241a98036016c0e298e52e16063a00dc05b02fa07141dd81e5111a06cc0d885c90b8e06a42db98e503265c2c2f9956b2ae21f243c48785039a08d437a98e701da0e2c000839705f2080c00d90f7104623aca45814b165a071c25697cd0e9221cc053939d098e25d4a8688ff0afa332a101c23500b65c2c0e285f302fa0eec0f298e7071600041cb82f904060c0407282ad138503960be83bb03ca039417c888d0b921f2437a80ed2ae206cc0d8970b2be63964411972b31c1080e02d970b038a17cc0be83bb03ca08d4c73838b00020e5c44680e505f217243e486f501da06cc0d887b5032627b419782032be508d602d81c5111a06c40c9970b0b9255ac3c2831302fa0eec0f287c92cfe) (q (ReplayFast.packedGroup 6 0x562c69c8337156d036e00a809502d202cc0c4818f02be01e40508191073a562c0bc80da832302cc0af8079002a028404a81690312063c01885d30afe163c6c28d431b7a0e2c1d084dd059651d42fa816f0296233c0d3888b195e01ac33a8420831f366cac58dc282d30d3c0594113957e2b1c6a140b382be025403c80150036174c2f9818f0f6a417417480b3037a0be40c8857f0bea044c0b4933d09ba562c6d18d9513be50e2089c1131b8506465b58db12c223772059c5d311962334933881928e202ca0c7c12d2dda24320b4d8230ba62d046a183a111e2132c4f689ef1bbe0bbca1c8dca82bf01e400d84d302d2025403c801502be0624825958b0525062604a81ad00f2005471e8ddd1b620e74a38817907160b2c4128e21103237149e88145016e2bb20afc15f1c7a39cc6ee8b6b09c64d9a0b4c0790be6417415e415f8faa2da49cf904a812b01e400a801b189e280c5008de91bfa15fc04a815f1b721f440bc8dff1a9e0e9c67f8c1d05962b0c2658de505fa50e46f5415f80f24174171414da0ba0cba04ac18f00f3006c03c80a9281e02540c48c4e812b0d5403c877f0152057ca48809521920e64a0780150ba6608c0a694a7104a206405981130996368c0b48b6082bf0d5404a807921920e64054940f002a174cc1194a7104a20640598113029a138c1018dae829b174c03c80a9281e025486483993046529c41288190166499c465882710c617cc83e85f5166215249d28c048227366c0b48b5c812b06ac018807921920e64054940f002a280c5008de91a9e36e40bc940b0596209c6f28863153237ec65f84e3041e4ed460e4079803601e46278dff06a236e49398827101e362c8dc809480f30d5411a8351002a17cc0de811305f201e46d98b6f02d2377a03cc1133046174c1d287a700f2529c165882510324e0405993d7122a2cf46ca86db052e41f2089d893069205a4c4840db8596365203ccd9b029a2d7200ac113035601e400a80db015237f4a07853881b7005403c82e2802b01e408980db0062006c0af90c9073200546fd84ef20fa02520afc079022606ac06d85d30be6057c0de82f90d9626cc196415f845601e608980db0366071403c80a9281e057c69c8db11b0a18142bf8d95183a618c26c8da282bf00c42e9823102964bac0af958b03c501e60e281b30226036c01885f3037a04b43658353121a01e40ea819080f3263c03c97cf0a7507160d9811301b600c42e981c50152412ca07838b05260e74ac5947102f2499c68888cb029635820e2c209036700c400d81b3002a17cc0de81b305f21b2c4d9811301b60d540e241d58ba651c40ea92670f4e232c46c8e2483c736f43028d42838b03dc01881c506a20d8c0f18b6e838b2cf46d98d950b0205c41d2834483670d5408980db0062174c0d990c9266e0e64c1194a724ce232c46c81c5071608c4230814b2ffd071659e91191b5d06ce2e99893312205341854191869e0442089c01b0226313a00ac3550029044e06d801b0ba617cc61b81bd02260cbc63b84d30152503c2bf82f9184e310c183839b0602062e2fa88cb10be0ccc60941138be606f400d8c3701b6044c17c86cb1366315c2758b9f0481044e00d811303130d54048415f9c4218146bc41098cea378a06dc01b02be036c53e8ac3156e0424054940f06aa2afcac58aec821317cc06d815f06aa548206dc5f3037a057c018801b05ee02fc0c5904b0212063c269834f05260e74ac581791c42374473940bf817e1b2c4c980db1a9a321c0c4418b86aa057e2e9818b0322057c5618a5b156e05340b48aef20ba2afa00ac9a901521dfca0794910029057e2f981bd0d960be401885df017e264c06d815f190e1c0c15141918be6062c2e98191004a00fc86483991586296c9378ab6832306440c78b4f1bf6362c2c0814f0fa637fc86483992bd106460d980a9281e071482581910526080e0b48b68838b06cc054940f304600c42f990c9073207141c582ac838b36bc59e89df1a72160483e988709d2368c6ca8e4b05f506ce2e985f3312662441c58461074210620c5c0310bbe006c2f98b05189e29f40488c3707162e7c0008397017e044c365899330ea0f9c3d28c6082270d4426941098a765f3c2134015a6721bc43bf89f30bde177c0848015003e615c0c592eb081e24e2084d3390b1a390caea9858816b004c84f4065838a0002018c01b011a0014018815700ca042405a81b30eda03dc1018113076a5d4c36d86f50a7a03c45128e531abe372c3b09058822715d40ab81ab2a0a17cc08896a902f230741d380d5184613ac26c92ff1052044c3b0884d05a9080e00d808d000a00c40ab8065021202d40d983b1077e0d3c3b6816720fe41cc3b08fcf075a35e20d9cd5528ee0cbc26c97530dea318205ac3550ba602342ba8005016a0d440d580650062055c0b39823036602acb15814505f241b20d9cdc11fc2035459840b582124c0c00d8c7900ca023405a8030821302340188157000a15d400d85d30366080c054940f06ca08c408443659aaa58d46274203811a001401881b302ae15d400d85d305c60cbcb1a838b0ec2162c6bc41b380ca02340188157000a174c0d9820301521dfc864940f29220e641188ce284070d541014231ade20e2c40b858b24ce51c46a142038062059c00d8005011a055c1a883c520e6) (ReplayFast.packedGroup 6 0x40bc58a4013804a004ca0c9315255e4c0c1aa859328d202342d88167010e0e641e5805b008e00f4a368ead011601fc06d8b04807b00f40a8940d20da304c17582df1ae900f6059803d16222bf451f8b0c816717acbca854d1672376c4908b2e808f4c54023808c80b70e6498a808d00b629b2043c5eb0b625e540b3808d072a57441e7827d04fe09ec17c8321010e02cc0ad81512b06352c834415b960a06ac0cb8b6e8167296c0a881b9011610e485a90791bb60924839408783222be203fc151281a2c0478f405b94b6503453e404795f206445c5403d97fe50345834013804a004c95d83cb076a17ac1ca83570eda16549bd89d91a3e16c402d803d00fe0674875915324da5e8c02381b31736181c30586470c8232b464f878d0ae2021ca368f5f0569021e2598f5b0e1101fe01285eb00260ed41ab859513b24dec2d8805b007a16dc2da85b31a3e4aec3b6808d07960e540d3817f02f606cc03f946d1ebe021c5cd8c9f0166056a043c2830086021c1c1415b993e29845318d7114d65704532407f86ae3d644ec859525761db403f816f0a3a131458d815b041505be1ab8f5925761db43fa815b80862e6c64f80b280ff0d5c4ec859500fe147453684c517362c6c075c043041501fe3fa80431736063a01ec357033e00f410586070c161e346758c630ae1016e01283570b2a17ac009937b0b625e5468f89d925761db404683cb076a0e5402d946d1ebe03c403f80eb21d649b45cd82a90e7221cc54840eb81e2131c1cc81a702de03ac5c5815b02ae304c66b8d471521056e64d8c95194630045408c9701ae056a075c76d10e61ce439988a506e20c544bf8d3880ff0684487829f05520dc435a83151772259c1ac405b86ae16542f597952576016c0d090eb22a649b407581b3173621cc7fc8a8e80b70d5c2ca85eb2f2a276495d876d00b6069c0bf81b300fe06a40828ca7182232c45498cf50fb233620d4d2bb0eda0e6443986950fc216441a589d1062a25bc082956d0206035c4bf9333206901fe5c5876d10e61f841a583150389016e1ab819f00b6243c05a81a903a9016e03f84292f82016a0dcd6e920d106462bd8188831f55b453540f9a6f2512a075c6950a0e49b44344013804a17ac1ca83570b2a004c0c7958505f20c8495d937b13b2347c04685b10b664e4cae8979504fa5ebc13d8191033a06848a9927102ba265c07584691e9604140de876d21de1c446378f3d1f9603e481a41918eda27642ca81b91eb2069c0bf817b01d60c3c3f084691e96131408281bd038207144bc81910f9e0d0a0dcc76d2b465e842178105037a073405a830f08d206e40eac0911cce2ee20dcc1b902ae41c4c608323016506e65fb81b91eb50736082876d0b2242d40e081c503223f0405681db1c7907165da8bbb176d07060e08157144a407a0e0cbf71eb61d845fd41bd8eda327cab68abd012a2aaa0dcd2690ce62f5a0c7c1b9031d06ce06e80ea83530aa418a9771061d06466d28c39117a36720c7c0190485062e305830e810f0d8418740138b2a0e543d6974728960f3c3e489d90b664e4cae8856f0f125c640ae82f91d3e069c009800b25564a44043415d8eaa49c2088c2df05c22b82050c1e9152102561d384b8804b04440508095076606d4b858395004a062c1a8824f16ca33b46b78dab1bae34241d4820f029e219484c884d28c608dc0ae91af05a60be436f8e6a82bb0b7c0ae418b812a4c6401280a1012a5c2c6768e6d1ade2d946eb8d0902e6219c409954502bb4354571402581420094738411197e602860508351012a006cb858111174e2e2c57c8bc302e623d443388131a5243545364111812a006c0128bfc8143025400d818e812b00940888095014233b40ae83511ce231c46b7962d1bad0576b548e6d18e239c45b28587075a61146d540a197e602560888025032205741a880a11806329458a814f012a304a050c19102ba0d4408880250142062c5828c43184e30dc68494eb2371062e0d581970b0206a46c2818b1a8506a60d583ab0ef66114814419796821dec0e640a198f22dbc6ef8db3014235f20aec111004a0e541ab83b102ba0af20c8c111004a063c1a88b8b15f22dd45bd8af90b022f0c5fe8ba703120eac684877b0fa6065c17b886306722fdc5eb890b0b561a2c28b96650f75063e01296b2822300941aa834f02222fccb4b96a91cda375ca92898d18e104461a78355004a5accb4b96a9065e04440d583392a9a1dec73b418b875a61120c4cbc314da2ff45d38cfd15f1053674a91b0804b0ed49b483b5072a58e41da839502ba4c0c78a83b5260605341df8e6d28961dd4390802505261e44269417980ce08bc1168f3682d305a4676415f8ce2057a0b4c0311715057e170922e829b4dac1df8395076a05340aec2f9079d05369818f15009a044c0a6959f0e41053698184d318e1044e1498dd6820b31d40828c7681b706ac5b78b3114b62d540ae8b608143160405040b3a0fe44b40e08fca81430e9cc2240958b0257a2048cd91194636b43398d9280f312544588496802b02cc00d80790122057c04a80db184e310c61b838b18ee15fc00a8c5d035a174c05081a914f902861cd830118ee15fc62e80a118ae13740c540db8166006c03c814c812302cc04a80790036053404840b3812a00540598169031215fc0c780db0226))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c004809b2536259a03fc057009a004c0b780ad069e0554079817900fe36c45b58e7718ee053ca33928502d901fe1a780f302f206b40bf8587031e064403f8c3707161a04b0485d9011a58a462e4191820a161c1d298450f9e36ba0c7c06d035a36cc63c80db071636a404686811caa16242ec96331c8105fe1a780f302f206b459e838b2c12041a0bccb4f1b1637f4627806d0b0e053c0d593071b524f1c0468deb101a1624b198819273237a20aacaef15da296c55b8ac30b0e03cc7f28a7c815b05bc02b804d0092004c1ab859502f2347c9bd92bb079e1734046839902fe06b40c487a702aa36c46ee8e3d0716055c9b280ad039505563d381ad0a4a05543e78d9b1b5e02b4a368f5f1b2a229c1488da2831339dc0aa8db282ff362c6fe8dff1bd2055c3e797b91bf651b46f2417981aa041a079c04901e505be82e804d2ae6015c02485eb00260d5c2ca8d1f26f64aec1e785b1011a0e64bca80d500b6520c0ad816f1a724f546c2416f8716055472d8c7682b7362c6278db91ba637a202dc0d500b603740aa8daf1a72366c2fb8c3682ab06b41c5832b103a02b46e140dd98ee39cc6bc85f71c7903560ec8aec80b72b0c6278dfb1bd228fc6a74057809a17ac009805706a20d542c9805b0796432498a8047011a059c5e78bb915f229a406a81532131016e06e804d00ae0d541a880130bd6164c0238049262a0f3c046816712fa016ca36808b14da2be453482df00da3d3a02dc05b17722be453481532125037602680570b260d444d38ba714da4f545e14057809a004c02b82f915ce55cc5e78bfb02aa0d3c5368ba717722f0cbdd8b7a80ff519c0b8976080af056c026804900ae01fc079835680af056c02680490bd6004c1a7859526f64aec1e785b1011a1db41e2979503be05bc06e8f5f01de2cb402b88de82b7056c026417580262f3a0adc5eb20ba0d5c2ca937b257616c4046876d2f2a23b40ad416f80b6056e5fd8bb914d21d848da4155974e29b457c86cd16f503ce1db83ce80ff01fc57c40d581aa2e541d18bc4809b004c02683cd02de013417c83cb00260054079835102e903ce00a854a809b004c026835101e605540ad83c720ba5484b5482df02fe05e4738417faa9237d20adc0f302290556009804d17e603ce00a80e586a24174b59404d802601340798189078e0554072835521922c940ad8db71576376416f8179874644320adc15b05be2b0452d8ae52a222aca072c3c71ade03940bf952081cb0d5c05487cd0f921f1c37a855d0ade03b40bc8abb13ce371c16f882301b25eacad38a112ade0394a4581c705e22cb20bcd5d727aa2b041f788ee82ab299c5df8ba102f20b7c10781548313004c079816e82ff0b7c6eb815b841e05541d48b8082ab46bc3f496ab1d4e477c91182c9208d03ce0268013002a03cc1e381752d6602a4aeb87c90de22e9c5e18bcf02aa2f3c1808bb881e7004c00a83cf01e60d545d38bc3041e29b457c82df00da439474a8f2c81e70054b598bcf07762f0c5fd83c31771035606a839b07522f4206acb97073e2ea2026c01302b60f1c02680d501e644320bccbbf17420e6c5e5404d878e00540268bfb02eb0d540ba415b8026056c0b7c11517e5056e00a805b009a056c5fd816f0152113cb558a6921c905d6864816f95f216040c4415b802a0d545fd41158222000202dc05b03d904466fb838b1b5503ce6fb8d6f0736375a033c06702f23c9c11990da81ab044455382eb1ad5016e17082eb14bd009619a97408027004c0129357030a157c843959b26b20ecc98c81b52e160e5402d82f905ee17ec2ff85b52726574419f89e109f60d5c3d182bb0c16184c348405bab0e004a01eca7d1886309c03681731a1253ac0ca4013804a0e5400982f725760234baa805b01aa0d441aa8c030079035695d80d5011a56940c6803c81ab2c5467d891f1821016e1ca802500260bdc95d808d00b60354a0c98a728d2140c28a83cf073203cc0a8940d18ae01cc5b140f3a8d22ee45fb8be117d205d45eb40d5872a004c17b823b01a9036e73b8db3260e31e206ac1dd00b502cea0683ad1d7d021e6ef8d7d2c8e31e202dc395004a004c17b97552576023402d808728320d54a3485030a2a2dbc14e8b5c810f004c1ca82f70476009400992bb010e2c1405b891f0eda355434b86952289021e0128013072a0bdcbaa805b2576023495d82f706ae1db405b891f2cd21a5404380b31af238f47108e73051a19cc17084df0a0648a2059d6690f9e346407940879cee36cc73a8d7d0ec2057a02dc29b15f2247c5734013804a004c1a792e506a2016c58a8b8b1826329467b882b2345016e0098351004a016c04380b300da035463b8c37184e053c16f816d101a204433e88012766023436c84c70376045463084f518b903560368351004a06ac06a8db101b634e206ac1ab029e05b4405880d24ce2064a12939901aa28946bc8d57260e13d415740db81aa161cc1640b3810e016c0098a7d06a2009497281ab156e2bbc5568aed029e0eb44eb408780b6004c1a8802525ca01fe5368b7b02e22e9c5fe8b1d17f5016e0098351004a4b941a7805b05f2048202dc02500260d3c972835114b60ec41ca8b0516622dbc16f80d5075a411cb9980f103665e0409080611ece46a4105404784325b2cbca86070f0262e43d1403d9716) (q (ReplayFast.packedGroup 6 0x99c7d9416d8d660ddc62c415f85b245c48ad82bf2295056e8ed96d11819055629385df017a604208ed1db259a3032084c2051851041e2ef983a81cf52dcb1880e6804f009c54940e9960a608c17940dd8ec233da06dc5df10e9036626f86731a3502fe981804c81770f9c1624095981e16cc04a40b7823a38e2059cb83160102b63878b9d01b22dda043ca6f00622b9203fc6731c41016ebfe8e6c80af2ee40188daa809b2fcc01ecbfd0fa62fda009c03d05ee004c02680492576023402b878f06a20d54c5392af0b2651a4a0c81672aca16d4281808700e22e2c02d80dd162a0544854807f0e4e1c8c38c90bb217a1f8c85f407f9bb60554650405b80b632ec65a8cb31d8e32da038d419098e0d54a348351011a01fc056816d02a202cc0388d951c4a54446de40b3823e3902056caf917c22fdc5eb8bb917d219cc2009714810f0bdc7aa877f089e230495582a50542229405d8c5080ff0d541a8808d00fe02b40438de91bca01c6039807107b6154478d4087969a2d1c5a280e9169101fe5d68af5177a2f1c5e4815300fd015e02b8cf7007a013402b808717160bdc05992bb011a0124aaf9565079e0e64a068cd7199a304cab9845901e61f5c67d8cdf2efe46aa059cb8b2576023405b80db016502de5c592bb011a4174652832b195d021e02b8086812b1454879949480ff05cc038405780fe00f402692bb05ee015c1ab8095016e023402480f3079e0e645b580bf281a30d205fc08d0716126c0798c76816f025495d816706ae023402480b702a2041caaf851928da1db407983cf048a02fc1cc940d1aaa30b48634107812a0d5c82e92bb011a05440b380490eda02fc10e8dae817f0e2c3b090c0816f02541ab92bb02ce0234024876d079e0cec59e838b12c2587a04acbfb06ae4aec0b3808d15f20254aaf851928da1db41228bb90ec2054cc1090c6812b4174573405780fe00f402692bb011a012417b834f016e247cb348695012a06b402b80bf1b6238847398e3d071619cc26f828d0a06492a05fc91f2cd20d3c02495731a320f3c1cc80bf02ae38847398e3d1ca603a63398adc817f30d46c18dad1b3236847c78d3680af247c1a780bf00ae55343388a95043902fe95d876d123e1a54b34834f009255cc68c83cf073202fc02bc0571b5d02fe05f987702be350a05fc1ad0656366c61b8da31f1e34e204acbb917f615e4b2a8761178652bc5eb8be1189223ea03fc03d009a4aec04682f7002605d403f835720ba0252056cb4b166902566fe92bb011a2d3c0a8876d02ce02546c5955f0a3251b43b097dd048a431a03fc013016e247c1a78dfd021236e4a648d8a80af0cac6ed404d8026013400a8ced00ae013401e807f002600546fb8e710f4e28f451d8111022a36ac1e393e5015a375c1a88bed264a39b415e8d6f1c9a08043bb81d1074638dc2548e18815b1e9c0d6863d1add01fe00980151ce231c400a8df7074a04446d5807f1bae0d3c1a88b65234639b203fc7a70159015e009804d002a33b482e804d0152004c00a8df71b56375c180811100020f1c6b787cd2bae23ba026c175007a01341a8835500ae483457c8bb917e62f0c5fe839f0ef61e9c3e989db17ee218c074890b17d20dd45d34057809a0d541a8817500ae2be45dc807f17e502b63bd86b080ff16045e18bfd1a562dea02bc04d171605d4864839906a22f0c5d3820f17722dec180835f28e10136b5989512d660d3c5c58175009a05f444683bb03ca16dc2e381b10cce639c3ae8bc3060223bc5d3404d869e2f0c0ba804d17e62fec2c785270bde00f405b834f05ee004c5e680bf17722f5c5bd8ba714d25e545f095a101be13745f485050dea59748ea404d869e2f0c0098bf3011a2e2c01e80b705ee2fec5e680bf177260845eb87610a664e3c3ca403d80ae4aec0268057007a004c0568cbf01ba02cc0c6808d02ce054424d807f06a232ba03fc0490eda0d5c860807f1aa902ce58a834f195d02b60268057007a02b40598107194a0556a888cfa820f409c06d810681bb0e2c65240db81b6328c6908cf881b70cac65240b380ae00f4ab98c1300ae02cc056839d009a503408340b3807a409c02b804d015a00f495d808d194a0cac67b40ad807a021e0098cbe80ff0c84079405b961232f202bc03d0026011a026c03d1715011e5c5801519d900f6009804d00ae011c1e582f925760234024807f00b60d441aa8167015a05b40a8803d20e241ccad3835b2ab900f62bd8151010e02cc01e40ad9bfe353c5a7857b0609016e95d807f011a012404a805b069e059c0908151015a4c8ca2c808b01aa01b478f40d5aada2bb2056c15101b60644838838b1b61016e1ab80d51232347c0c48c2100b502562eb8d8b1bfa37fc6fd876102ae1ddcb03407f811a55cc86480a912a241743b680d50f9a1f1c68f877500b601fc06e88d10656617c54a407f9b1636e46fe8d4f189e1d8404a404780ae01342f5801300fe0d441aa8593015a05540ad816d02de361402393d51a7105be0d6838b0d021734957416d835a2dbc59e8b410f4e0e2c31e8b3082b72bbc55f8a5b2a222ada0aacac3169e362c6dc8dff029e05b4405885f1a12353a056c59306aa0d44024957321921dfc05489a707321f1498a946928324e440468167220a02b40ff815507162adc59e8be7186d05560ad8ac2815b) (ReplayFast.packedGroup 6 0x526c062812c829300140d0814880a300941aa82fd002605145c48e0b037a0144b7081310e5e25ca062c013028a07ec4ad961d063e3f4a028c2fd002606f45878e0b06da247c0a2975303820664004809f026204ac28285110e7206840d2828929623b142a0808d0bc2014406281b88383004c70581450e865c9409696a9049607ec04f894a837b069c04d88b12ca6045e88195c8804b004c1cb802481eb1cbc09840978026051417e8a30804b0bf400980252da6013a012c355123e0bf40098145079e00040de83bb02b62354aa18097004a03d402e82190556003c1c78a6881eb00142f7800d0a2253a405c86c30d8e04cc0549379034a4e343e286f10569009608b8ea7004a21cc31d93f50599025e002800d278a50e404b915501ea109c19441bd800204b41c496b882b7004c0ad814480b7012402d41b99d9e3b6474b41978bbe250caec8542825b04b46d54181800a334c368861d0d461582087c013028a02fe0cb8cda803f06f4009810f00924b0cc26970d078e007c0dc81c1072d007e0c0810f040a004cb86984d078e0f340de92c101d201240a2808d003e0a0411c81c1006202fa00fc1c5221e007c2989120838b09641328a32837b043c0ddc0130c01060607683c7038a06f40c0810f01d20f340248013028a5c3410281c121920d540269189029e06ea0e2c0131c16043a0e0c2bd2896522c4a841bd821e004cc2641bb9fce428a0dcc58d1a2d06c6bfa8e6c83270124830410f821e060600981452272044e02483471b55043e07681930302043c1da975320ba004c0a281fb079a03a4089418180920af41aa8049009a226c1c39189029e06c400d818106b906c6009814501d2064c02481fb047243720c9c049032642ca0cac14f2311064e076804926063c520c0c581257d044e009814519c20da424f8c1e821f012482e9303022504360098145079a3382076c013072d03a600986d481af004c0ca40c795a202ac6fc401fa4023fb2006c9df003e004c0a281f103e607dc00689a103f6307a006c3c70019031616c96a8803f27b4006804902fe28ea006c62103e2007c006860f03ee277c06292bb195a1dc418a40c5802605144ef8001071e25a2061c0d7021e5de2057c6072bc102161a38d89002605142f9810d1769020e2da95b0809f580c96180430c59008610b92651a02018492d8c0d091604ca00ec0812e1a024434a9164802f24f45c9400f801e36ac1a78d85194a0d546d88bb90ef2006c61b81ab2051003e65283551b62004c0a280492cd24aec48f95651b361b546d38daf01221a546ca86b707b631f47c9925d024e4b047ec4005800a2934027800501da0f4c007861b003a185430680170042162436c85db010658cc28184fb0d1a290c78186cf1436249c50780c5010a254c3378f888043186c30f86230c2a18348378a4301da003c1eb861b0c3e008431183d5003a183400b8ed1147a004c0a2986129ae3a842bf81fd124e06c450d86d71cae5d4c2e880af019e5b5c0c981ba8107013cbf980ec809f004c0a28083009203b4007861b0c1a030c281957b009e47ac2ee94292dc21b5ca2940c380260514041804901da003c1eb861b07aa1834061850103ae475c36b81fd041a07e2061c01301060124007861b0c1a1b444f281fd041a06e2041c013028a187c002860d0ed203b41e9800f07ae186c010862307aa007430a801720de28f45268a43145e3b443e8808330c2238c75080c70dae286c4938a0f2ea602bc1ed96d72a0e07040dd40379e62457418f916a800b00dc0028964806f00dc41c80ec800b00dcc53803701ee03a40c6801305fa479c06189a9000a28f2074c03713d203a41aa894881d328f401b89c513d23ccc9978355125a24ac0bf83ad006226a40744005800a25aa061c0130c361834b1f86d70375020e07683d529ae293a01bc013001e183410680370c36004c00e824b0c1a1b44009800f003a030c4d68144806f004c007801d018603b41eb861b07aa092c01b89bf156a071426240378c36004c00e824b001e030c0a2860d037a00dc10689ac806f00dc39e873123d500de30d8013003a092c01b800f0c1a08344e2835501da003c30a80170106086c7a681c709fa1ce40c041c7802e185410d800f06aa020c8f595011a5a06064398180837b186c009801d0496003c06181450c1a06f410681c70e6228c20e3c01303760f240dc41c58e5e1cdc0dd41bd8766004c007801d018603b430691eb09ee083430d860d072e1b5c0dc40378c3e188c30681bd1d4200dc17441bd803a004c9818247001e030c30d860d0da206f40dd41c18e7e27c20dec0130c3e188c30683cb05fe3a8450b41bb80260514007860d041a2eaa0bec17d228106e630d801d04960a9a0d9d16d22fa0c7c84241b1947a139450d41ad851620120d4c0492ea9069e14394ec833f098c81b419d833a3e6c13c903c833b09d41398f9e832f065c13a82731f8d065e7d9827921b906560a283cd1461064612a8fa50a623fb20c7c26d04c2427429891e082ff004c0a2817f002a0efc1a7835103120e3c09641898ba6006c197812d121a1604142417f8be603920bec8ab04aa34c20bad70d2586580c103804302e905e60bc826704ea444a0bcd0cf04de43720bacbaf0256278c48882b104da09c48944173871e07ec8694109ac0604220b7cfb91f7a))) (q (ReplayFast.packedGroup 6 0x444400e8013028a0b9c5fb401da5760234024800f0026051400e8b1519f605441e795652abe0e646668cd7281a54a460988a92b6a1f5c435810b197d007600780252abe00745ae92bb011a003c0158157167900ae007956516aa01241e792bb011a004c0a29529115222cc4358821005656d43eb810b169d00ae0098145160a06acc2e8b3c803b4aec0468049002605141e78399281a007416c87d7184d007695d808d00920f3c1cc940d2aca0544aaf8025001e01dc00e98a70a3209141ab816701e605dc855401daaca012495d808d02a2557c00981450056007403dc38f1b5d01de95d808d00920f3c1cc940d2aca05440078013028a1c1c36a802b00ee0d4462e95b5023d01de05886b7215e46147fe40559fc231d2015c0130daa051434a8047019a00ac960984d05ce02dc8624047806a39cc33a8e1c806b19c403f402b80260514856984d01990096aaf92bb011a003c5b781510092004c0a28e41016235f416c8025071e36ca012d0a9230a3fd200ed2bb011a012400798a702ce2ce4838400f801e0d54012801d0acd003e00e8b8b06aa00ac95d876d011a004c01296690daa012400e8145001e0e3c06e901924ad00ae00e8cec804b001401280350a22247c17e801d001a00ac2c78047076a208c36388450e9100d648f801d06aa5a5a012c0250057247c00e8168804b0bf4009802522aa163c48f801d069e0d5401a802b2962015474495d9008e150443a81a124e216d42db8385035a08440954055923e004c1e3805480570d5448f801d00f60584a45802b008d00d62c78013226e0d5417e8145006a30348ed809b01964b5c02285412f06018201ac58f002644dc17e80350026051489980cb12e500d6009839706aa247c00e807b02c2522c015d3012d2d00965c5801d86aa007401280130daa59a4015401d803a00ae012802b00690156032800e803b0154015801d002605144ec8127017d01560158013028a015402196031c16514a02ac013258500d600981450002152c1c7800e80570f3400ec02506aa007402482bd000a00ac1aa8013004a2704aec9603003a012400f83c7070e003405487c90f8e1a8c2ae9379020e0e5c04681130a96004c0a281fb0062587c0d88e6905ce45f2015c01d00920d5401282bd0152004c0a28355004a00741a780550056064c0fd8049057a2eac00f83c7006a1f243e383f10f0a21cc0d0895b0c9202340ab854a805700941aa801d00aa004c024801f078e4b04c26970d188a522c01540678026474202ac00500aa01dc012801d003e02e405e820500260d3c1aa8049078e00340a2839702261d2c0fd814906d2085c0af872080ab00741e38025003e0814009834f06aa01240338035800a003410386950b3202042858427026a0ca401a92d50e9a14b40bd8e7d2a6a1a3c31f80c1010600ae3e382bc803b0d54012801300561a54040801d006a5ca42858134803b004c00e802b040e05148ed802506aa5e94030402b803a004c7058005003a00341aa80250026051404b809b00aa3aac0338081271a14b401580cd012207ec07a9643229d0336084918d019a486a084c10904ce09d49154109a33209bc8bb40f581220e3c0494097803a0d540128013028a594404b887313c604aa04bc081012205cc049d65517ea19cc5ea4055800a0074006834f004a004c95c809b00aa01dc03d938d0e9614b40a4837901263b140a34093869e00940098cd32d690156009887313c604cc24587f1043d00760098145003a0d3c010401d80260514027802506aa550c447803522ca0aac114801c806b4b24b948695080e124424596f8803b004c027814505564ab4447954306aa0d3c012818d22ca21cc11296430102068400e895f22b60e3c1619085038a40e48b98317006a190c02a809307a245b47b08753026e1dbc297815880c3004ca764051871a37ea010ce95004100961a782fd004a5c2c03083b526024a3c37a809700a2003a04bc56f001601ecb7391ed1ab2522a028c00500260bf4012970b00c20ed494786f5079e025c98087850aba0034411866700a20d540a280f510e6522c31d873324e22eac1ee8f6d019621148a940f5800a004c0a283b505fa5c2c94786f5079e025c0fd815f26021e142b187ad0bde003403b874b1b925c6400c968d021203d45d541098342020400682fd002605148e0814702ea1924798949b011a45ac0ab8c6d1749025e96196e722f501861aa891f00c2004c09680652d65018608482fd06aa025c1e38013028a01440308117123e071a0e5c05d0961045e009925b042d018617e8511022e04cc0e5833500c21d343a341cb85fa0d5408483c700a2247c0098145038f04b4b5481fb02bd045e04b802502120144006835505fa01dc10b8175022e004c0a2964119c105d600280b9271a14b405e80770e96144417e80131d8a05243a4836b028d045e17e80810a220d543a38553000a0bf42888051012e02044af8747001a02e49c6817b0a5a0d5448f860727ea197c0d285711d225aa204bc10900a2025a084c05105fa004c0a28109009d014617e8013028a01440ba8051004a0d5448f82fd022e0f3a0e2d18322dd045e17e8013076a2e240e288b10136594c08b824a838b0bf4009814523b60664b54812d013e0b640fd81310e5e253a0e0c3ab178506f6788874d0e8503160098743040e) (q (ReplayFast.packedGroup 6 0x2141ae90b303f600fc29d92eb0eb6052c8979492807f39d401785f32166006c1ae80850ba605fc6ed80130756387423082ed2312003c01f409d84a20272105c25123c5013e128804e80430944010420984a21d8a0c0c2511d1105b61288180828b09440b6411d84a20472009c01302890176128805c83d709440f541af84a206ba03ec25100f9081e1288cd28407094498f420184a2382a0ffc251051d07f6128965883f3094419841f784a23a4a0f9c251044d07b61288b8883d3094416d41e784a2320a0f2c2511381078e128989883bb0944a2040b184a202c20edc2511e5107661288932833309440cc41d784a228b20eac2512381074612891d6839b0944b1241cb84a2349a0e3c25121f506fe128830c837b09444ab41b984a25b420d8c25131b506b61288f9083270944403419184a211da0c7c2512da5063612889908313094495b418584a2363a0bdc25131a105de12898be82eb0944359417384a258ea0b4c2512f3d058612888d482bf0944bb6415984a25b3a0aac2512ca50546128961a82930944a79414784a25b8209bc251292d04d612895c8825b094461d412b84a24d02094c2511ed5048612892d6823f094424f411784a208fa082c2510479040e12882fe8193094412340c784a21b52061c2510dad01be128824c80a30944125402f9cd600740098051019201240a280c71f7a007402880130192051406386d505fe00ba028cd1f28d20484a348bf70026051408b80ab00a206ac7a385070b121b64b1984c70206386c727806f0185040e08187e51c390146009814517ee045c05594691a3e177400e8049020a17ec95d855f011a4d5c0a8805120e245447de4117a8d2007406a409da882341487585df013900be7dc826f1f8d00b6017802c82170234072c0e5021609b41379015203a14c47d741099df20424b8184ff04ae428429891f2821706fc13c8a328213063c0c88a3281fb004c0a29133288225ca072d70309fe09c485e92470a62495a027ce0b009d034e0bc912921a609ac88540258026051400f82fd004a3382065c08d018b054c0ab8af8804b007c17e8013028a009489980e0804b007c17e800f004a027c04d81310256145c404402586d2034c0a5801f05fa01240078013004a53cc3a187450a2e034406591312d6e0d4406240cb803e0bf43a18f8b01a6012400780130256496c0de817f06a203945b2814f02590096069801301fa032c022801322620da41b7836d06ce007c17e8049070e003c0688025025a5acc0c4814f16c903466528b15029e2e2a012c14b001a004c0a288731cfa1e743d087990d0a19fc3ac8541004a178404682b301a20b640dc40fd803e0bf403340f9ad66053c07ac90d16c9034e00f82fd001e004c069814481c3004cba986ed0495037637b964e81a7034c4b940d98d5e0092069d3411ea50196025801d17e5012e00e8013028a012c17e851101a639c451d806526320ecc9ab959b2b5e375c0c280931ade038479283a92b925c3469940d3803a31c2025c01d18e2007403283b3009501960098145072e084c6fb404b803a1064069801300961c0406c80651b55036600e8e6b0dbe004c0a282dd072e4c646eb83a9079a488a069c01d1ce1001600281548183001407c40b7800a079a058c005266102660028560812f00141604095800a28e2049c00525a9024600288c88107001415b4081800a208a03fc005057101e6002979080e30014c344063800a1d2a02ac00527c9011e0028446806b00149bc402b800a4a9a012c0050c49008e0028022803b009401a802b003a0bf410a4025806a559400e82fd00561c0401292bb011a003c02a82fd0d2a33cc023914280ab51a470e8b691ca238e40a89238806b007417e8013006a557c36a4035aaca007417e802b0e020124009814500aa1a54031850f0bba1c4c8df803524c609d41318070806b00d482d4071a336481496086b300f1018e02a8025003a0bf40158701002605148df8063228e1adc3e78e3c80ab0154ab2801d05fa00ac3808013028a5064a348129237e451c35b8e0719ae01cc79d4055803a0bf40158701004a003c009814516c246fc5b787cf16d651a436a911700a9018e72a8e41237e1adc031405580c62d72015c01d05fa4aec28194190056141c04a402b8a065064012801d05fa4aec046800f0026051434a802b0daa015473a807f1c4a19bc0388cd90ce201c4720407f99f22db471f80d91c450156009801d05fa140c95d802b0daa506434a8459004a0234007814500aa1f3c67b80471c4201c471e40559ce6015405881da80ab015407e407189be1adc92f4025803a0bf4012850328322b9a012c01d05fa1c04aaf8b8b2aca009495d808d001e004c8b386d515ce50640948ba700e21b7c7cb8af900e62f5a038cbd317ba2f9437180d280575c5c58d876318c90096ab292bb011a003c57d857b003a0bf45fc8b8d05ae004c0a28bd900e619ccaaf8be323a6175426f86b708462224445889511e611b439584490db61b8428194d30bfd007600e92bb0092003c01298a706a2506426385030a2a0f3c5c58af900e20ecc5ba8bf717ae02645f44025803a2e2cab2801d257601240078013028a0094a8b851915f200ac03bc2d9174d00ae5eb8245005619d45fd402b80e660840098145244a3da40e596c72e45009600e80930d2a) (ReplayFast.packedGroup 6 0x326847825c8157481c92a825b233d018680d925504e6467a021d403017d00860ba8373004100ce3c78033003a247c4a8403380664aec030946d2a2e01240218239015502d67ef87932ca102ae00994030f1e29b4c0f908f193e405a021c03314da4aec055801300921ceca8b946d00be500c0198043152102ae02495170026500ca2980130402545c0099403009202fa02fc0132ab20fd4bfd83f70c120734004805080872b2cc0f908f0cea404a019c0612a2e004c07b9403006602d41e580431db625b47af4043806603dc3c780610086017c0c3835680bf00cc07b80612a2e004ca0180b50796017caa5804925da078407785b7000e17f439e80aa80bf074402f40b5aa2e01241e78177076606ac0704043aa2e004ca0192bb011a51b4024859503be246476b970b1ebe2cb41e581b1021100cea8b801301ee500c95d808d00c251b402480330b2a4dec1a785b7002e1d8402182391fbe51cc059d40501c9010e00b8f5f2a2e004c07b940328da01241e5891d008654f44b880b5039a01f4064404381ee03c407f838f18ce06f2019d517002603dca0180612576012402181d10a023b6c7af80330b66156c25f84bd2e661cc4055c1ef0399010ea3680f70116545c0099403041e03c410a80b303da010c0558ef483db03dc07895170026500c0308f1d0f2607b2059c0f7280601b40598a511f31085607b80f1011614340558ef501663e62107d46d01ee022ca8b8013280603c45cd41ed81ee004c02480f101fe06f439d82371e2d06f607b80f1046e3c6413c8ef280c34aeca8b81bb0f1e004c024977d037a073403080be839b004c153888f05fa500a0dec1812ec506ae0098049033a0234326947301ca1aa432380c2833b07640094177aa2e01247e6862d0c8e06ec01985db26ee295a019cfcd002602343269473021100860ba81772562032200bc1130026005ca0281ef282a0cf40048609047a514a00bc0172a2e004c01080f72806008400b946d033a0f2c019419d81ee044c7e6899d033a027c4b88b9a833b1aa411e4085833a09da019c02101ee005ca8b80130226500c04281bd017e005c48c937b004203dca8b8013022600cca018085031608049c981ab202106f600b8113004203dca8b80130066500c0428357255e3ab40de81ef03160804003800927264044077954b035506f600b8113004203dca8b80132806021405f405f8026552c0de935700be2782042c0170066044c1e7891d0b2616541ab4017810a07b400b8013022605f40e6826d04ce0954866952f1f6d073687a826104b63ee4a9790ce810b021400b80330026008407b811307960decae898950316083c3ab8753070216f46a880e7039a27fc02b420f8226021400b83cb06f600cc18780130316008407b81c701cd062e0f794150016062a0f6c1130001021608980850001078e0f1826304b646520f1d16104ea47fa0d5cd3911a230ac1d38d7e82e7078c305927081c3004c0b0815a802f004c00b809b037203840274115842a4372027c115009d005e0098d390066044c0d581990012027c0b9816f0e6207b400080171f6a3e641678fc8802f00cc0098021015609cc00b90ca8357004c10080be825f3cac12d8f26822b2ee400d8daa81e7163401f4033804203dc089803302fe36ac0c383b70026545c98c940301e6596c99181bd25da3b6c2fe80ef0e7a001c0f782a680670d3c08a8bb9025e144c1578021002603dc019412f804203dc0d586d90a0204ba0d5c021002603dc019808c822b05fc6d54085810a00545dc404f9a722ee46d58db3186e05fc0d58d8526563292010cab704920bf40078113079e00841ab817f076204545d9402182260bf41a880131a72013c0b780d3116200841558ca5041e3612124c00f314e254400e4247813e0662097cb3d156e04bc61b4245aa2e500a121c517262d05162c68e46815b0de40a2404381ee02b2014c043005109068d2888e83d307a4009423f867a004a11ac757046902ee0fa80ba83e707cc00941a9835200720c4c189002508f6028801282bb0d040ae423b879a0aea04bc569012d08e6bfd864d2912267206fcd5d15b229ec06f8aaa846f03dc7408a252dbd00ce61b8b3d00662ada11ac3790f6508ce1198ea91d6e09bc75742338466099c13a8ed284673b9c1358eca83a31404009817503a2156c7af4217846608d410b8f42846b09ac1378f4484673dbc7a482671efd01c622886c700e1085e13a8f6482df085c0b7826d2279085e0b7910b04e6433a07cc55d30fd0366089804901f102ee32d80d8812b02ec10b8e4b012908c604e940282f70dbc0bd41b3836608b611690a7063a42c2116c31b210501d603a96d520fd08ae243932c844f1d4cc64422580560e1210fc5c1312a0e1210bc7650a75085686f90d7204a3c9c27890d884270da40df420da2b2420418f914c83933a6c74e82691d1d044e0248dab177203b40e4820d186e044cba986db0dea084c55b853d1b45084e07681c9260605fc108c00f06ad07260bf8d851b66083461b8bb90392003c59e9273104e218c6528d091a7107265dc8211156e083461b81ab0ba6004c1c380ab0392205c93392731b6508460bf8d84841b006c5dc41118d5e01ba042c11117e501ee1c68df6807f60ec061403d807e00f4017403f802601ec017801b006217cc0098001003e)))) (q (q (ReplayFast.packedGroup 6 0x1914321816703c60232048c091001104de363808082173dcc0be810b0025011e09b804682fb193428392d081b70d3406d90ea82e30da40c8415180c6089209cc02b0cc6351207bc1b301ee0834114813881ef08b4117822102a103ce07980f682db09a41298fa482cb170c10f415b82ae02320a8d09b237a0c7c8ec4139a33a423418f9180822b25cc89981dc8213012402690c90a9503fe0078b5880b7044c046805b0ec200c45fd40f9a46642bc18f921081ef0c9c4cf40f384d2094c1938fa481d752744b940e9aea625dc01e40e183e207d444740d5afde172a063c48b018d00d694787c70d4600d2055c01300125274012408f8a220092013c027011e2b340368b5680ff02ac03f826304ea45a2001c11504ea451c878913b000640c2064cf271e5e09d479c40af9dde03fc13a825b1ec5023e0138b1700e6296a001c101082e1294111800280ff097c05540798272023a016d0011f5d0086024801115c9007e009801f00fe032403c801300fe0f2c07b8021009202bc01686af28a502be009807f079603dc0648737020500b60168013019201fc1e580f705fa140c05781d7004201240ef40c980fe0f2c084407f802600b40ce9473003e19340dd80210092042c016801f004203ac304807f0092004c0d480c8805b007c0108049005a267403f81a902b501fea018012805b00840098049079603dc07982a700fe15743c485ff0e6e4aac2818102803f0084ab9801f01c2035407580f9005a03a207cc0e101aa03ac079c021002601244238d5081d3557c07080d501d600840098049023900b605385072a2e347c0098049017a00e402082170f7a023434a802d019a595434b8fe116162da2070c5070bba008402480e1133a18b40ce92d103d21272070c5dd0042004c02483cb01ee17ecba381510aba0a9c3e3955918890356010801300920354423823f1aa1035630485dd0042004c02497470193082c0be40998bba17f2010c0092a2e004c2ee80490bf65d1c2fe85570aba122c04c864700421f2c0a880e68043004c2f783cb00423f3204cd2c504121eac3e2407fa602004c0a881f680f3049ca01401f803e01fc03c8103002501e600f877f0b26004c03c965f02d901e69818079009206ec0ad407f80f2007c2c985f900fe06ec07040838d5e1a8c447407980fe01e451081d32606007c024844f05321f8c7138609048101fe0e983cb275501e6510800d0d1201fc1e5877f003e28843448683001a01e403f80990106164c2838f550092223c11f862c81074aac041809f1075007ea8b804900264c0c00498a7035e500cc5a862c803729bc008c7b500360044a9085f301862bb200dc01f14b5004655b80c90036004c06a801f00210356a3480c9003729f4536801b15c503260098171019251a4536838f029e0d4455f83ab1a222b8a064c01f00260044536889b071e0bd4230401180924aec56f8167280629b400898a881871ed43e78033005d028e004805da806221a00fc7b506aa007c06a803315d9007e1aa87b52a410046064908f17c1002607486a90026030c321864700ba007c004811322720da41b380751c2a0f340088198807f3f2c7d9831d1f75004631d86470022027c0b5834d001e0d3c0d0821b10e62e6c5388c90801303a435480130186191c00f816f02ca03a435480130186190c31d8647018e060400f82fd0e6259b439e817502c206642608019014605ac00485b50476004c0e680130362075400082732c950026004852701d2004c0638161033205ac39897532cda05d439e84c10d52030c0ff82fd02ca190c31d8647003e00fc0798559015a0dcc07c81b1000207340ea8273183e5a920eac7931f9507365ef8238801303a400981650d52030c00f800882d70ecc4ac40098026066432286430c8e023400c8009002600040b581cc82cb03a435480130186191432180c7003e00cc95d808d03aa0bf439e819928322764004801917be05947e041d58c8e05bc00940e98026501400981d501d108e606f8f98846f501400941d58026501400f80d681d3039c00fc013003e190c06186a90499007e00980e9030254bca01800f003e075411c8351025608da11cc0132806003c0ea8b5901d2004c0c094032a5e007c0ea824b04710936009940301d20bf4a97801f23f1092e17e81a9001e0d5c82e80170493004c121c001071e5aca11cc01706220c5211bc6f3002d083e18a8016803f083c144801e841f004ca01800f0256075489c81812a5e044c024820f061e0efc1a880d92d2e08560fd9066841f004ca01800f025654bc0c4c0750225007e1e3801f0026060489c940303aa003c09582fd03125e0c32186a50d460d441218f6105860e142db98c883df42c412990a483db190caec87511a0e06020f1c1cd1425078611b8a2514f9077ea298012839b63041398fc0837b43fc892825b21b106c686d8fc504e6449a0d5d0d9227e09d4892419f8a0e500a0c3c1e31d7903c68218e6f04ea03c20bbc99502ee098c13a916282ef480c12d919681ff3d041318f4881e3067c82140b581e202d400983cb01fe500c09381098bfe17f42ae954e81ff03c4009801d280503c6009804901e202fa07bc7cb0f9215747f540f1802600cc06340b58066004c02480f1133a3f3435489c90c76190c05a40f18066004ca0180e1802601240d480c702b5) (q (ReplayFast.packedGroup 6 0x53c02f403b879a004c00e8025009200f4b4b402b9f4605b44cf401d8076004c01b802500920f34004804300ba010468284910056118c1a680db06aa0d3c0d1801d2d2e053473e402b8076002402e84930922122c0538043078e0f3401f814b006e0094007813318f62d640b380cf027e00ac0078049070e5acc03080f503864bc4a12402b8012004c002800d01da27cc2c68cc7070a025c01581390eca02dc1034043807600241e68013000a28c40a085c90b7a03fc04e403f80ba004c0068041078e0154023403b800a043201bc03f006e00ec0d08005001a004c1e3805d025631ec0b398bb008603b41c280dd0b760252021c03703420174053806b004a044c02483870085017600280d6807f00dc01d81a1000a004c1e68163038e28c201bc3cd000a004c03a8013000a33840098005146200dc01f876d0bbe01ac012811300920e1c05384911fee010e07a91bb2d6500fe0028013079a28c401b83c7079a03b401f800506a20594009879d0f2e1e7c1aa800d0072016c09280b90086190c248887b044e632430987af02a20e142de8058808700940028f310e92010a02dc8e9040500fe1e68013000a0024055805c806f001400983cd00ea00dc1aa80130226621404680c5007e08545c5403f822602340628013009200c410a8cec806f0f340098037004a016c03c80d9034a14fc01f4079879a004c00281131e6200242ef89ff01e63e8a03ac00919c1017e8359066806f001400983cd220d009600983c7079a017c0cd8005001a044c02480a901da1f1c2ae8785006e002409b80352bb2152c083815b00b6009201bc3c701521f1c2ae905d079a017c0cd85ef000a044c4438211038e076cb8c876d006d017e0cd800501520f341e387c701da15743c2815d1b9216dc0db805f001e240c5ac95d9110d017e00280a9079a17bc1188a30807f001400780a2804b07bc848401d96fe07b2002c013079a00144588005022600740b4802502ce43ac1aa81710eda016c70980fb007d0096002801d02d2072400280090bbe149c01286a9039500961b780ec803b00941e38005001a044ca0280ed06d20dbc00e805f006a190c03a405f80925a5a00ec0ed000a501401283c70012003400e86c7010200f608981fb219e044c0fd804905ca548400780d920cd00761b494050d52044c02489d3003a03dc1f8928f057900961e38005022601241a890c904265014012801d007a06cc1738dcc804b0014a02802520ce3e84134906c804b0d54002800902260344012988501950096076836f000a50141aa800906fa2dfc3ce80250e8e08ac284851100f100963ce800516fe0f1c076836f280a43241a8800906fa044c0248147023e1cbc76281310276250c88d8011010d001600280eb0049010e0898049032a0132012c04300be03b2002c3c7008603b402f949d008603b404d817b06aa00343ce8025024207740b386f702ea3a8c0024025808603b41b6809b02f64eac1aa8ea3004a020ca01402580860d54076836d1d46026c0bd93ab004a020e04180d11ea5020e04d817b022607ec041818d1cf22422041c749007a0b9c8ba91790e3a45da03cc08b1cf501861978c70808703b403080eb008501860219783034d010e1b480610086027c0a3897300f2046c3a280e880f3044c0ee8074808701844b9806106d2044c03a809b00860dbc1b68041024234140ee800f0dee059c2ef853b011204cc4848ea52f35010e041806112e60d9c1b6836f00c201e4357800d0092026c0908d0500860af42f780c103d6193a03cc049251e01e2041c06106d2062203cc7430579017e02f80618402004a02fc3cd06ce483c00981130092017c01e96132165017e1b4836f291a010c34280bb0e8a023c07e81888087004c1b481130e92023c08a807480671214022815e803b190c01940198092007c00e801928d2010c00994030012043a00cc019003e17cc6d880c31b6500660098019071e007c2f98bfb01862ff200cc04325761db40248019001217742fe84831a3e4aec09e40198092004c05f80130032007c00e8103005f007c00e82450025006600c80130092505402f8061111e026c11e8611010600bc3a187450a261a4a017c0490106007c00985f3005e5e9482b80cc80c30024245809880bf00640098049282a0f3c4ce8fcd00121aa468f81f306ad010e00c9415002500ce35492c48033004c00c9473003e00cc02480190c96191c009801d0086500c08592d900f1010e00f85f3006600bc02180190c96191c32080132ab20764304860727c2347c37d8f5b011a017c10e8db080bf0b1c0a990788067010c02480190026076400f801d2a2e00cc00b801328e60cf40468bdf31522fea021c0490032192c32380132ab2076400f801d06a2164c11f808d031651cc07283cb28d217ec9c9818f00f1006606380490032007c00e801300861774a8b946902f90066303801f003a004c00c864f00be500c24784850bf9017e95d801300923f64030946d2a2e017a00cc6090c0e007c00e8013009206444ce82a71fb204a40428181016a01840e8888100a2421c00c80df0c164abc2da85b70475018602482a7003e004c2f9802f25ce1c4438d806083034aec0c04191a576007c00e801328060606a34876c82fb516434a40c78092190c00485dd301e347c2fe8013001a181c3058091018e) (ReplayFast.packedGroup 5 0x4b47ff403384de09e408281731ffe0c947d34031806236aa012c00500265564005800902d2065c2ef96f50a861d3c0f2801726020922005c005000200940058bce804b00140008013071a0e245dc4021800a06f200dc00501cd005600b80050485002e009801500f5001e00291f88007001405f800500060474002802f0136000c0058041041e00941e74003800a00bc04d802100361cfc95292a302ea5c94a4a819f0862001c0228039022e03bc000800500050086010802f800a3542010c02f004100ae002802a805f00140dc809b079607741078377005e005c0e3807d000205fc018c38f17e500ae06496972a4201b407a402182aa1d0a00dc0050042008c015888f0e92026c0ee801a8057005c01580051d7500ae0028023004200ac00d8741254a354200dc68b0d0a006c3d08541008a0512015c35518f500860108023800a02fa010c0050042008c39b80170032500c0e381f9030a122427b8cc72c0227341079479005602b40dc402b800a01fc0788183174e0b441e58186805300140694023800a008444780330c9e026c1198eab01c20774a0181c703ce083c2448025010208d40114021800a1cfc00d8ea50f42223c6638541013649b200ec0050001006e0ac801b0e6a1a2c39f86850cfe0bf4002835107960d54a0c800d0102022c000801d00fe061c05787b9004d007600280170116086404d81b9254605d40588619263600a420683fb0007032400181aa803700140ac888f0136006c0108203042e1a2c00b83550039009619d8371062618640374021800a056400d820f111e629c010833b06e206fa010c00502b2223c04d80250036083c33f8685016208cc75580210e8a14442f080a50047172c1bb81b8804300140ac888f0136009433f8685016208cc755811106ee008c01040258a0a04d2011c00502b2223c75582330372006400b8685013603843cc87a10d16144405e874501760c240118059042e0d540028001071e2be45eb80731715008600285e101a90076002801d03f6071417281cf14b500760508b14803700140208159111e19fc342809b01621e6408e81210a221d1405d81430eb1001600d823700260f340028c29040a006e0028013079a33841e383cd0026007401b80250226002401d8355004204245c58af903f6446c00d8f250922250c046815320cd008601d835500120f34009801d004a00140898387007a00fc0a7802b0922250c046803109360194010403f80760d5401e835100120f1c009801d006e0094089804914b62c548c48f2503f612444a1808d0062055c0258b67167e0eac845403d879a004c0898295079a004c00e80050226))) (q (ReplayFast.packedGroup 4 0x54474802103c24092010c2731f923bd47cc8fbf0f720b4454f40158002000c009801b00aa0f2c00a401b804e000e00c802500220004009809b11620554a0181dd08c6080c0289753008a0084001801b0bbe3fdc4a1802a8043000400c8013002200744588020804f00040118012804b0044000801302c206e40114021820605e200dc6190c121dc2008c013000200440818006802b0024a8b80150025004601680092a2e007400586c70002004c00d8007091612440fe83cb0e7600940178011002b0d5400a4011803607e4bce802100b61104097802714a6004408097ad160100be0fe848b09261b0c0da95af00e2064a016c001005e004a00ac00d026e0052000c23f0032000200fc01f076a002a012c7ad00690006009801d006205fc0c580010026002c1e58201007100060098001004a00cc00e803102fe08dc0164005800a06c202ac00502dd012e0028176809300140c14047800a373a021c005307d010600295d0807f0014aaa403d800a0a9a01dc005070100e6002837a806f00141e74033800a02340099559153a6144059402580ae0006002800b002600040188033004a005c181804e806700140098001006205fc0c54025800a004c0128001006205fc016c033037651cc016826d01f100ce13c826f00663fcc18b83191f4e) (q (ReplayFast.packedGroup 3 0xc17e801302924aac07184f90012008a002c0030032001c17e80050025001e0058007076600da003c00b002600340088015000e000c007801303320dc41a6803e802b00a40094011801a007c027400d8016004c0089303001a005c00e904b0061003600587ad26060034009944b251e0efc024854b0f0a1e24023809102aa019a008c013009e012400883512d650046009804f009200445c5801503f601dc8b8401583822ff2008c04f002601245bd4005809e01240264003800a000c000801302060152002c011004a004c00d819902d6091c0048003003205d40fa8001003a01541e5873d0e621cec09b84c1000a) (ReplayFast.packedGroup 2 0x2006400580030026001c17e8005076a1eb4a25928f077e199c021855d0ade15ac3c48009108e048c0938119007601a42e381b700c6591404980451a9210fc029804a8013000c17e80190016004c006803d0076010400486a31ada171c27c81ac801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38962 : (runProg 6 (evenMask 217) (s38962,get4 s38962 0) p38962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z6988,(R u1 Z3 1)⟩,⟨Z907,(R (R Z4546 u62 62) u126 126),Z7614,Z907⟩,⟨(R u43 Z1789 43),(R (R Z5195 u84 84) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),Z5789,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3635,Z7188,Z185⟩,⟨Z1126,(R (R Z4786 u84 84) u90 90),Z1126,Z1126⟩,⟨Z1979,(R (R Z5328 u84 84) u87 87),Z1979,Z1979⟩,⟨Z2660,Z5993,Z2660,Z2660⟩⟩,⟨⟨Z360,Z3868,(R (R Z7327 u16 16) u80 80),Z360⟩,⟨Z1255,Z4928,Z1255,Z1255⟩,⟨Z2083,(R Z5431 u90 90),Z2083,Z2083⟩,⟨(R Z2837 u87 87),Z6731,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4236,Z7439,(R u107 Z548 107)⟩,⟨Z1516,(R (R Z5079 u78 78) u84 84),Z1516,Z1516⟩,⟨(R u43 Z2249 43),(R Z5590 u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3033 107),Z6853,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7045,(R u65 Z32 65)⟩,⟨Z990,Z4662,Z7658,Z990⟩,⟨Z1862,(R Z5223 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2519 113),(R (R Z5814 u62 62) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,Z7218,(R u65 Z233 65)⟩,⟨Z1143,(R Z4817 u87 87),Z1143,Z1143⟩,⟨Z1996,(R (R Z5348 u84 84) u90 90),Z1996,Z1996⟩,⟨(R u49 Z2700 49),(R (R Z6269 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z389,Z4020,(R (R Z7362 u16 16) u80 80),Z389⟩,⟨Z1324,(R (R Z4964 u62 62) u126 126),Z1324,Z1324⟩,⟨Z2100,(R (R Z5492 u62 62) u126 126),Z2100,Z2100⟩,⟨(R u64 Z2854 64),Z6755,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4306 u62 62) u84 84) u126 126),Z7484,(R u92 Z605 92)⟩,⟨Z1586,(R (R Z5110 u78 78) u87 87),Z1586,Z1586⟩,⟨(R u45 Z2301 45),(R Z5635 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u92 Z3098 92),(R (R Z6901 u16 16) u80 80),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7098,(R u65 Z66 65)⟩,⟨Z1067,Z4708,Z7773,Z1067⟩,⟨Z1886,Z5255,Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R (R Z5837 u62 62) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3735,Z7263,Z292⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨Z2046,(R Z5372 u84 84),Z2046,Z2046⟩,⟨(R Z2760 u62 62),Z6368,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R (R Z7385 u16 16) u80 80),(R u65 Z437 65)⟩,⟨(R u92 Z1390 92),(R (R Z5000 u62 62) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(R Z5528 u87 87),Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z6780,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z688,(R Z4410 u87 87),Z7519,Z688⟩,⟨Z1614,(R Z5134 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2323 109),Z5684,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3252,(R (R Z6925 u16 16) u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7158,(R u65 Z126 65)⟩,⟨Z1103,(R Z4759 u78 78),Z7837,Z1103⟩,⟨Z1950,(R (R Z5296 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2605 113),(R (R Z5858 u62 62) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3810,(R (R Z7305 u16 16) u80 80),Z328⟩,⟨Z1208,Z4894,Z1208,Z1208⟩,⟨Z2062,(R Z5403 u84 84),Z2062,Z2062⟩,⟨Z2797,Z6574,Z2797,Z2797⟩⟩,⟨⟨Z500,(R Z4170 u78 78),Z7415,Z500⟩,⟨Z1477,(R (R Z5040 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z5572 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2962,Z6812,Z2962,Z2962⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4464 u62 62) u90 90) u126 126),Z7571,(R Z773 u80 80)⟩,⟨Z1754,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1754,Z1754⟩,⟨(R (R Z2381 u78 78) u126 126),Z5717,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3321,Z6947,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7004,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z4596,Z7628,(R Z932 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5201 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),Z5796,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3653,Z7193,(R Z191 u84 84)⟩,⟨Z1130,(R Z4793 u84 84),Z1130,Z1130⟩,⟨Z1984,(R (R Z5333 u84 84) u87 87),Z1984,Z1984⟩,⟨Z2668,Z6007,Z2668,Z2668⟩⟩,⟨⟨Z369,Z3882,(R (R Z7332 u16 16) u80 80),Z369⟩,⟨Z1299,(R Z4941 u84 84),Z1299,Z1299⟩,⟨Z2087,(R Z5438 u90 90),Z2087,Z2087⟩,⟨Z2841,Z6735,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4248 u62 62) u126 126),Z7454,(R u107 Z558 107)⟩,⟨Z1524,(R (R Z5085 u78 78) u84 84),Z1524,Z1524⟩,⟨(R u107 Z2269 107),(R Z5604 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),Z6864,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7055 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z996,(R (R Z4685 u62 62) u126 126),Z7673,Z996⟩,⟨Z1870,(R Z5235 u90 90),Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z5819,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z258,Z3707,Z7229,Z258⟩,⟨Z1147,(R Z4822 u87 87),Z1147,Z1147⟩,⟨Z2017,(R Z5357 u84 84),Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z6302,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z4048,(R (R Z7366 u16 16) u80 80),Z398⟩,⟨(R Z1328 u28 28),(R Z4970 u87 87),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5506 u62 62) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2860 64),(R (R Z6765 u16 16) u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z618,Z4328,Z7493,Z618⟩,⟨Z1590,(R (R Z5114 u78 78) u87 87),Z1590,Z1590⟩,⟨(R u45 Z2310 45),(R Z5644 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),Z6908,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,Z7112,(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),(R (R Z4721 u62 62) u126 126),Z7779,(R Z1090 u87 87)⟩,⟨Z1890,Z5262,Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z5843,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3756,Z7285,(R Z297 u78 78)⟩,⟨Z1164,Z4873,Z1164,Z1164⟩,⟨Z2050,(R Z5385 u84 84),Z2050,Z2050⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨Z455,Z4120,Z7398,Z455⟩,⟨Z1397,Z5005,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z5534 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u128 128),Z6789,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4422 u90 90),Z7534,(R Z695 u16 16)⟩,⟨(R u96 Z1653 96),(R Z5140 u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z2327 109),Z5690,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3261 u128 128),(R (R Z6929 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3579,(R (R Z7174 u16 16) u80 80),Z139⟩,⟨Z1107,(R Z4764 u78 78),Z7849,Z1107⟩,⟨Z1961,(R (R Z5301 u62 62) u126 126),Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z5863,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z3817,(R (R Z7311 u16 16) u80 80),Z335⟩,⟨Z1217,(R (R Z4899 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2066,(R Z5408 u84 84),Z2066,Z2066⟩,⟨Z2811,Z6588,Z2811,Z2811⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4182 u62 62) u78 78) u126 126),Z7420,(R Z509 u90 90)⟩,⟨Z1497,(R (R Z5052 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2236 107),(R Z5576 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2993 u126 126),Z6822,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4496,Z7576,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5730 u62 62) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3326,Z6962,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z7012,(R u65 Z24 65)⟩,⟨Z958,Z4620,Z7639,Z958⟩,⟨Z1837,(R Z5205 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z5803,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7200,(R u1 Z201 1)⟩,⟨Z1134,(R (R (R Z4797 u62 62) u84 84) u126 126),Z1134,Z1134⟩,⟨Z1988,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1988,Z1988⟩,⟨(R Z2677 u84 84),Z6120,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z377 u16 16),Z3889,(R (R Z7338 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R Z1305 u90 90),(R Z4948 u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2091,Z5457,Z2091,Z2091⟩,⟨(R u64 Z2845 64),Z6740,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4272 u84 84),Z7458,(R Z587 u16 16)⟩,⟨(R Z1540 u32 32),(R Z5101 u78 78),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u107 Z2273 107),(R Z5621 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3057 64),Z6872,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7064 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1005,Z4692,Z7682,Z1005⟩,⟨Z1877,(R Z5240 u90 90),Z1877,Z1877⟩,⟨(R u49 Z2527 49),(R (R Z5826 u62 62) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3713,Z7236,Z267⟩,⟨Z1152,(R Z4830 u90 90),Z1152,Z1152⟩,⟨Z2022,(R Z5362 u84 84),Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6316,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4068 u87 87),(R (R Z7372 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1371,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1371,Z1371⟩,⟨Z2175,(R (R Z5515 u87 87) u90 90),Z2175,Z2175⟩,⟨Z2870,(R (R Z6771 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4370 u87 87) u90 90),Z7506,(R u109 Z657 109)⟩,⟨(R u96 Z1599 96),(R (R Z5120 u78 78) u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 Z2314 109),(R (R (R Z5650 u62 62) u90 90) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),Z6915,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7139,(R u1 Z89 1)⟩,⟨Z1095,(R Z4733 u78 78),Z7787,Z1095⟩,⟨(R u109 Z1918 109),Z5267,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R (R Z5848 u62 62) u126 126),Z2575,Z2575⟩⟩,⟨⟨Z304,Z3761,(R (R Z7296 u16 16) u80 80),Z304⟩,⟨Z1168,Z4879,Z1168,Z1168⟩,⟨Z2054,(R Z5391 u84 84),Z2054,Z2054⟩,⟨(R Z2782 u126 126),Z6476,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4138 u78 78) u90 90),Z7405,Z472⟩,⟨(R u96 (R u92 Z1446 92) 96),Z5023,(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u43 Z2223 43),(R Z5556 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),Z6797,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4448 u90 90),Z7543,(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),Z5697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3270 64),Z6934,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z160,Z3596,(R (R Z7179 u16 16) u80 80),Z160⟩,⟨Z1111,(R Z4768 u84 84),Z1111,Z1111⟩,⟨Z1966,(R (R Z5305 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2646,(R (R Z5868 u62 62) u126 126),Z2646,Z2646⟩⟩,⟨⟨(R Z350 u87 87),Z3825,(R (R Z7316 u16 16) u80 80),(R Z350 u87 87)⟩,⟨(R Z1225 u32 32),(R (R Z4905 u78 78) u84 84),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2072,(R Z5412 u84 84),Z2072,Z2072⟩,⟨Z2818,Z6596,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z519 43),(R Z4202 u90 90),Z7426,(R u43 Z519 43)⟩,⟨Z1503,(R (R Z5057 u78 78) u84 84),Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R Z5580 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6830,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,Z7597,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z5184 u78 78),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7027,(R u65 Z28 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4642 u62 62) u126 126),Z7654,(R (R Z984 u84 84) u87 87)⟩,⟨Z1853,Z5214,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z5809 u62 62) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3675,Z7207,(R u65 Z225 65)⟩,⟨Z1139,Z4806,Z1139,Z1139⟩,⟨Z1992,(R (R Z5344 u84 84) u90 90),Z1992,Z1992⟩,⟨Z2681,Z6198,Z2681,Z2681⟩⟩,⟨⟨Z382,(R Z3988 u84 84),(R (R Z7344 u16 16) u80 80),Z382⟩,⟨Z1314,(R Z4953 u90 90),Z1314,Z1314⟩,⟨Z2095,(R (R Z5462 u62 62) u126 126),Z2095,Z2095⟩,⟨(R u64 Z2849 64),Z6744,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4296 u84 84),Z7479,(R (R Z591 u16 16) u28 28)⟩,⟨Z1572,(R (R Z5106 u78 78) u87 87),Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z5629 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u92 Z3087 92),(R (R Z6885 u16 16) u80 80),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7070,(R u65 Z62 65)⟩,⟨Z1044,Z4699,Z7703,Z1044⟩,⟨Z1882,(R Z5246 u90 90),Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R (R Z5833 u62 62) u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3719,Z7258,Z277⟩,⟨Z1156,Z4841,Z1156,Z1156⟩,⟨Z2038,(R Z5368 u84 84),Z2038,Z2038⟩,⟨(R Z2755 u62 62),Z6336,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4088,(R (R Z7378 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1385 u28 28),(R Z4987 u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R (R (R (R Z5519 u62 62) u87 87) u90 90) u126 126),Z2201,Z2201⟩,⟨Z2878,(R (R Z6775 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z664 109),(R Z4392 u87 87),Z7514,(R u109 Z664 109)⟩,⟨(R u96 Z1605 96),(R (R (R (R Z5125 u62 62) u78 78) u90 90) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u109 Z2319 109),(R (R Z5661 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3220 64),(R (R Z6920 u16 16) u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z7150,(R u65 Z116 65)⟩,⟨Z1099,Z4748,Z7794,Z1099⟩,⟨(R u109 Z1931 109),Z5287,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),Z5854,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z3773,(R (R Z7301 u16 16) u80 80),Z310⟩,⟨Z1202,Z4886,Z1202,Z1202⟩,⟨Z2058,(R Z5396 u84 84),Z2058,Z2058⟩,⟨(R Z2786 u126 126),Z6486,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z481,(R Z4156 u78 78),Z7409,Z481⟩,⟨Z1466,Z5032,Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R Z5566 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z6803,Z2942,Z2942⟩⟩,⟨⟨Z750,(R Z4458 u90 90),Z7559,Z750⟩,⟨Z1731,(R Z5164 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2338 45),Z5701,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),Z6941,(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z176,Z3613,(R (R Z7183 u16 16) u80 80),Z176⟩,⟨Z1115,Z4773,Z1115,Z1115⟩,⟨Z1972,(R (R Z5312 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2651,Z5970,Z2651,Z2651⟩⟩,⟨⟨Z354,Z3854,(R (R Z7323 u16 16) u80 80),Z354⟩,⟨(R u96 Z1242 96),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,(R Z5416 u84 84),Z2079,Z2079⟩,⟨Z2830,Z6719,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),Z4220,Z7430,(R u43 Z531 43)⟩,⟨Z1510,(R Z5069 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),Z6849,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z883,Z4534,Z7601,Z883⟩,⟨Z1780,(R Z5189 u78 78),Z1780,Z1780⟩,⟨(R Z2483 u80 80),Z5746,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3375,Z6975,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z7001,(R u1 Z8 1)⟩,⟨Z928,(R (R Z4548 u62 62) u126 126),Z7619,Z928⟩,⟨(R u43 Z1801 43),(R Z5196 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),Z5791,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,Z7189,(R Z188 u84 84)⟩,⟨Z1127,(R Z4787 u84 84),Z1127,Z1127⟩,⟨Z1981,(R (R Z5329 u84 84) u87 87),Z1981,Z1981⟩,⟨Z2662,Z5994,Z2662,Z2662⟩⟩,⟨⟨Z363,Z3875,(R (R Z7328 u16 16) u80 80),Z363⟩,⟨Z1260,Z4934,Z1260,Z1260⟩,⟨Z2084,(R Z5432 u90 90),Z2084,Z2084⟩,⟨(R Z2838 u87 87),(R (R Z6732 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4240,Z7440,(R u107 Z551 107)⟩,⟨Z1517,(R (R Z5081 u78 78) u84 84),Z1517,Z1517⟩,⟨(R u43 Z2250 43),(R Z5595 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),Z6854,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7051,(R u65 Z34 65)⟩,⟨Z992,(R (R Z4666 u62 62) u126 126),Z7664,Z992⟩,⟨Z1863,(R Z5224 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2520 113),Z5815,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,Z7223,(R u65 Z237 65)⟩,⟨Z1144,(R Z4818 u87 87),Z1144,Z1144⟩,⟨Z2000,(R (R Z5349 u84 84) u90 90),Z2000,Z2000⟩,⟨(R u113 Z2708 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z4028,(R (R Z7363 u16 16) u80 80),Z391⟩,⟨Z1325,(R (R Z4966 u87 87) u90 90),Z1325,Z1325⟩,⟨Z2101,(R (R Z5497 u62 62) u126 126),Z2101,Z2101⟩,⟨(R u64 Z2855 64),Z6758,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4308 u62 62) u84 84) u126 126),Z7489,(R u92 Z607 92)⟩,⟨Z1587,(R (R Z5111 u78 78) u87 87),Z1587,Z1587⟩,⟨(R u45 Z2306 45),(R (R (R Z5636 u62 62) u90 90) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3099 u128 128),Z6902,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,Z7103,(R u65 Z67 65)⟩,⟨Z1076,(R (R Z4716 u62 62) u126 126),Z7776,Z1076⟩,⟨Z1887,(R (R Z5256 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2553 113),Z5839,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3737,Z7272,(R Z294 u78 78)⟩,⟨Z1161,(R (R Z4857 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2047,(R Z5382 u84 84),Z2047,Z2047⟩,⟨Z2763,Z6381,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z4108,(R (R Z7389 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u92 Z1391 92),Z5001,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,(R (R (R Z5530 u62 62) u87 87) u126 126),Z2206,Z2206⟩,⟨(R Z2888 u128 128),Z6781,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7531,(R Z692 u16 16)⟩,⟨Z1617,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2324 109),(R (R Z5685 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R (R Z6926 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7160,(R u65 Z127 65)⟩,⟨Z1104,(R Z4760 u78 78),Z7843,Z1104⟩,⟨Z1955,Z5298,Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z5859,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z330,Z3811,(R (R Z7307 u16 16) u80 80),Z330⟩,⟨Z1211,(R (R Z4896 u62 62) u126 126),Z1211,Z1211⟩,⟨Z2063,(R Z5404 u84 84),Z2063,Z2063⟩,⟨Z2807,Z6582,Z2807,Z2807⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4172 u78 78),Z7417,(R (R Z506 u78 78) u90 90)⟩,⟨Z1489,(R (R Z5045 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2233 107),(R Z5573 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u62 62),Z6814,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4468 u90 90),Z7572,(R Z774 u80 80)⟩,⟨Z1755,(R Z5171 u78 78),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7005,(R u65 Z21 65)⟩,⟨(R (R Z933 u84 84) u90 90),Z4600,Z7634,(R (R Z933 u84 84) u90 90)⟩,⟨(R u107 Z1827 107),(R Z5202 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,Z7194,(R Z192 u84 84)⟩,⟨Z1131,(R Z4794 u84 84),Z1131,Z1131⟩,⟨Z1985,(R (R Z5335 u84 84) u87 87),Z1985,Z1985⟩,⟨Z2671,Z6010,Z2671,Z2671⟩⟩,⟨⟨Z372,Z3883,(R (R Z7334 u16 16) u80 80),Z372⟩,⟨(R Z1301 u90 90),(R Z4943 u84 84),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2088,(R (R (R Z5441 u62 62) u90 90) u126 126),Z2088,Z2088⟩,⟨(R u64 Z2842 64),Z6736,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z559,Z4252,Z7455,Z559⟩,⟨Z1525,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1525,Z1525⟩,⟨(R u107 Z2270 107),(R (R (R Z5606 u62 62) u90 90) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),Z6869,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R Z7056 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,(R (R Z4686 u62 62) u126 126),Z7678,Z999⟩,⟨Z1873,(R Z5236 u90 90),Z1873,Z1873⟩,⟨(R u49 Z2524 49),(R (R Z5821 u62 62) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3708,Z7231,Z261⟩,⟨Z1149,(R Z4823 u87 87),Z1149,Z1149⟩,⟨Z2018,(R Z5358 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6304,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4052 u78 78),(R (R Z7367 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R Z1330 u28 28),(R Z4971 u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5508 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2863,(R (R Z6766 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u45 Z622 45),Z4356,Z7501,(R u45 Z622 45)⟩,⟨Z1591,(R (R Z5115 u78 78) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2311 45),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z6909,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,Z7119,(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),(R (R Z4723 u62 62) u126 126),Z7782,(R Z1091 u87 87)⟩,⟨(R u45 Z1892 45),Z5264,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),Z5844,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3758,(R (R Z7293 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1165,(R (R Z4874 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2051,(R Z5387 u84 84),Z2051,Z2051⟩,⟨Z2776,Z6458,Z2776,Z2776⟩⟩,⟨⟨Z459,(R Z4124 u78 78),Z7399,Z459⟩,⟨Z1398,Z5006,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z5536 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),Z6790,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z696,(R Z4424 u90 90),Z7535,Z696⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z5143 u78 78),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 Z2328 109),(R (R Z5691 u62 62) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3262 u128 128),(R (R Z6930 u16 16) u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R (R Z7175 u16 16) u80 80),Z141⟩,⟨Z1108,(R Z4765 u78 78),Z1108,Z1108⟩,⟨Z1962,Z5302,Z1962,Z1962⟩,⟨Z2626,(R (R Z5864 u62 62) u126 126),Z2626,Z2626⟩⟩,⟨⟨(R Z347 u87 87),Z3818,(R (R Z7312 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1220,Z4900,Z1220,Z1220⟩,⟨Z2067,(R Z5409 u84 84),Z2067,Z2067⟩,⟨Z2812,Z6590,Z2812,Z2812⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4184 u62 62) u78 78) u126 126),Z7421,(R (R Z510 u78 78) u90 90)⟩,⟨Z1499,(R (R Z5054 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2238 107),(R Z5577 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6823,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4502,Z7579,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z5177 u78 78),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3327,Z6963,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7017,(R u65 Z25 65)⟩,⟨Z959,Z4624,Z7641,Z959⟩,⟨Z1838,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2512 113),(R (R Z5805 u62 62) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z7203,(R u1 Z206 1)⟩,⟨Z1135,(R Z4798 u84 84),Z1135,Z1135⟩,⟨Z1989,(R (R Z5339 u84 84) u87 87),Z1989,Z1989⟩,⟨(R Z2678 u84 84),Z6124,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z378 u16 16),Z3890,(R (R Z7339 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1306,(R Z4949 u84 84),Z1306,Z1306⟩,⟨Z2092,Z5458,Z2092,Z2092⟩,⟨Z2846,Z6741,Z2846,Z2846⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4280 u84 84),Z7459,(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R (R Z5102 u78 78) u87 87) u90 90),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u107 Z2274 107),(R Z5622 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3063 64),Z6874,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z7065 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1008,Z4696,Z7683,Z1008⟩,⟨Z1879,(R Z5241 u90 90),Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z5828,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3715,Z7239,Z270⟩,⟨Z1153,(R Z4833 u90 90),Z1153,Z1153⟩,⟨Z2028,(R Z5364 u84 84),Z2028,Z2028⟩,⟨(R u113 Z2726 113),Z6330,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4072 u90 90),(R (R Z7373 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R Z1381 u28 28),(R Z4978 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2176,(R (R Z5516 u87 87) u90 90),Z2176,Z2176⟩,⟨Z2872,(R (R Z6772 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4372 u87 87) u90 90),Z7507,(R u109 Z659 109)⟩,⟨(R u96 Z1601 96),(R (R Z5122 u78 78) u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 Z2315 109),(R (R (R Z5652 u62 62) u90 90) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R (R Z6917 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7140,(R u1 Z91 1)⟩,⟨Z1096,(R Z4737 u87 87),Z7788,Z1096⟩,⟨(R u109 Z1924 109),Z5281,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R (R Z5850 u62 62) u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z307,Z3762,(R (R Z7298 u16 16) u80 80),Z307⟩,⟨Z1170,Z4880,Z1170,Z1170⟩,⟨Z2055,(R Z5392 u84 84),Z2055,Z2055⟩,⟨Z2783,Z6478,Z2783,Z2783⟩⟩,⟨⟨Z475,(R Z4142 u78 78),Z7406,Z475⟩,⟨(R u92 Z1449 92),Z5026,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2224 43),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z6798,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4450 u90 90),Z7544,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),Z5698,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3272 64),Z6935,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z161,Z3598,(R (R Z7180 u16 16) u80 80),Z161⟩,⟨Z1112,Z4769,Z1112,Z1112⟩,⟨Z1967,Z5307,Z1967,Z1967⟩,⟨Z2647,(R (R Z5869 u62 62) u126 126),Z2647,Z2647⟩⟩,⟨⟨(R Z351 u87 87),Z3828,(R (R Z7317 u16 16) u80 80),(R Z351 u87 87)⟩,⟨(R Z1226 u32 32),(R (R Z4907 u78 78) u87 87),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2076,(R (R (R Z5413 u62 62) u84 84) u126 126),Z2076,Z2076⟩,⟨Z2819,Z6713,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),(R Z4204 u90 90),Z7427,(R u43 Z522 43)⟩,⟨Z1506,(R (R Z5059 u78 78) u87 87),Z1506,Z1506⟩,⟨Z2242,(R Z5581 u87 87),Z2242,Z2242⟩,⟨(R (R Z2998 u90 90) u126 126),Z6833,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4520,Z7598,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1775,Z1775⟩,⟨Z2435,Z5743,Z2435,Z2435⟩,⟨Z3353,Z6971,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z7031,(R u65 Z29 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4644 u62 62) u126 126),Z7655,(R (R Z985 u84 84) u87 87)⟩,⟨Z1856,Z5219,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z5811,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,Z7210,(R u65 Z226 65)⟩,⟨Z1140,(R (R Z4811 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1993,(R (R Z5345 u84 84) u90 90),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,(R Z3996 u87 87),(R (R Z7345 u16 16) u80 80),Z383⟩,⟨Z1315,Z4955,Z1315,Z1315⟩,⟨Z2097,Z5477,Z2097,Z2097⟩,⟨(R u64 Z2851 64),Z6745,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z593,(R Z4298 u84 84),Z7480,Z593⟩,⟨Z1583,(R (R Z5107 u78 78) u87 87),Z1583,Z1583⟩,⟨(R u107 Z2278 107),(R (R (R Z5630 u62 62) u90 90) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3092,Z6886,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7073,(R u65 Z63 65)⟩,⟨Z1063,(R (R Z4702 u62 62) u126 126),Z7770,Z1063⟩,⟨Z1883,Z5247,Z1883,Z1883⟩,⟨(R u113 Z2549 113),Z5834,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3721,Z7260,Z285⟩,⟨Z1157,Z4844,Z1157,Z1157⟩,⟨Z2041,(R Z5369 u84 84),Z2041,Z2041⟩,⟨(R Z2756 u62 62),Z6344,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u1 Z411 1),Z4092,(R (R Z7379 u16 16) u80 80),(R u1 Z411 1)⟩,⟨(R u92 Z1387 92),(R Z4988 u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R (R Z5520 u87 87) u90 90),Z2202,Z2202⟩,⟨Z2879,(R (R Z6776 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z665 u78 78),(R Z4402 u87 87),Z7516,(R Z665 u78 78)⟩,⟨(R u96 Z1608 96),(R (R Z5126 u78 78) u90 90),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2320 109),Z5672,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R (R Z6921 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,Z7152,(R u65 Z117 65)⟩,⟨Z1100,(R (R Z4749 u62 62) u126 126),Z7800,Z1100⟩,⟨Z1939,Z5289,Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R (R Z5855 u62 62) u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,Z3794,(R (R Z7302 u16 16) u80 80),Z315⟩,⟨Z1204,(R (R Z4887 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2059,(R Z5397 u84 84),Z2059,Z2059⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨Z484,(R Z4160 u78 78),Z7411,Z484⟩,⟨Z1467,Z5033,Z1467,Z1467⟩,⟨(R u107 Z2228 107),(R Z5567 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,Z6806,Z2946,Z2946⟩⟩,⟨⟨Z764,(R Z4460 u90 90),Z7567,Z764⟩,⟨Z1742,(R Z5167 u78 78),Z1742,Z1742⟩,⟨(R u109 Z2356 109),(R (R Z5703 u62 62) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z178,Z3620,(R (R Z7184 u16 16) u80 80),Z178⟩,⟨Z1122,Z4781,Z1122,Z1122⟩,⟨Z1973,(R Z5319 u84 84),Z1973,Z1973⟩,⟨Z2653,Z5972,Z2653,Z2653⟩⟩,⟨⟨Z356,Z3859,(R (R Z7324 u16 16) u80 80),Z356⟩,⟨Z1243,(R Z4920 u78 78),Z1243,Z1243⟩,⟨Z2080,(R (R (R Z5417 u62 62) u84 84) u126 126),Z2080,Z2080⟩,⟨Z2834,Z6722,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z542 107),Z4224,Z7431,(R u107 Z542 107)⟩,⟨Z1513,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R Z5585 u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),Z6850,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z894,Z4536,Z7602,Z894⟩,⟨Z1781,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1781,Z1781⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5748 u62 62) u126 126),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3378,Z6977,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7002,(R u1 Z18 1)⟩,⟨(R (R Z930 u84 84) u90 90),Z4552,Z7624,(R (R Z930 u84 84) u90 90)⟩,⟨(R u107 Z1815 107),(R Z5197 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),Z5792,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3641,Z7190,Z189⟩,⟨Z1128,(R Z4790 u84 84),Z1128,Z1128⟩,⟨Z1982,(R (R Z5331 u84 84) u87 87),Z1982,Z1982⟩,⟨Z2665,Z5996,Z2665,Z2665⟩⟩,⟨⟨Z365,Z3880,(R (R Z7329 u16 16) u80 80),Z365⟩,⟨Z1278,(R (R Z4935 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2085,(R Z5434 u90 90),Z2085,Z2085⟩,⟨(R Z2839 u87 87),Z6733,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4242,Z7442,(R u107 Z556 107)⟩,⟨Z1518,(R (R Z5083 u78 78) u84 84),Z1518,Z1518⟩,⟨(R u43 Z2251 43),(R (R (R Z5596 u62 62) u90 90) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),Z6857,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7053 u16 16) u80 80),Z35⟩,⟨Z993,(R (R Z4668 u62 62) u126 126),Z7668,Z993⟩,⟨Z1866,(R Z5232 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R (R Z5816 u62 62) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,Z7225,(R u65 Z239 65)⟩,⟨Z1145,(R Z4819 u87 87),Z1145,Z1145⟩,⟨Z2006,(R (R (R (R Z5350 u62 62) u84 84) u90 90) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R (R Z6281 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z392,(R (R Z4042 u62 62) u126 126),(R (R Z7364 u16 16) u80 80),Z392⟩,⟨Z1326,(R Z4967 u87 87),Z1326,Z1326⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5501 u62 62) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2857 64),Z6762,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4312 u84 84),Z7490,(R u92 Z611 92)⟩,⟨Z1588,(R (R Z5112 u78 78) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2307 45),(R Z5637 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z6904,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,Z7109,(R u65 Z68 65)⟩,⟨Z1077,Z4718,Z7777,Z1077⟩,⟨Z1888,Z5259,Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R (R Z5841 u62 62) u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3738,Z7273,(R Z295 u78 78)⟩,⟨Z1162,Z4868,Z1162,Z1162⟩,⟨Z2048,(R Z5383 u84 84),Z2048,Z2048⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4114 u62 62) u126 126),(R (R Z7390 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u92 Z1394 92),Z5003,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2210 43),(R Z5531 u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2890 u128 128),Z6784,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7532,(R Z693 u16 16)⟩,⟨(R Z1624 u87 87),(R Z5137 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2325 109),Z5687,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3258 u128 128),(R (R Z6927 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,Z7164,(R u65 Z128 65)⟩,⟨Z1105,(R Z4761 u78 78),Z7844,Z1105⟩,⟨Z1956,Z5299,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z5860 u62 62) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3813,(R (R Z7308 u16 16) u80 80),Z331⟩,⟨Z1213,Z4897,Z1213,Z1213⟩,⟨Z2064,(R (R (R Z5406 u62 62) u84 84) u126 126),Z2064,Z2064⟩,⟨Z2809,Z6584,Z2809,Z2809⟩⟩,⟨⟨(R Z507 u78 78),(R Z4176 u78 78),Z7418,(R Z507 u78 78)⟩,⟨Z1490,(R (R Z5049 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z5574 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z6820,Z2975,Z2975⟩⟩,⟨⟨(R Z775 u80 80),Z4484,Z7573,(R Z775 u80 80)⟩,⟨Z1756,(R Z5174 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5723 u62 62) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3323,Z6954,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7006,(R u65 Z22 65)⟩,⟨(R Z934 u90 90),Z4604,Z7635,(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R Z5203 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),Z5798,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3656,Z7197,(R Z193 u84 84)⟩,⟨Z1132,(R Z4795 u84 84),Z1132,Z1132⟩,⟨Z1986,(R (R Z5336 u84 84) u87 87),Z1986,Z1986⟩,⟨Z2675,Z6012,Z2675,Z2675⟩⟩,⟨⟨(R Z374 u16 16),Z3884,(R (R Z7335 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R Z1302 u90 90),(R Z4944 u84 84),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2089,Z5449,Z2089,Z2089⟩,⟨Z2843,Z6737,Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4262 u84 84) u90 90),Z7456,Z565⟩,⟨Z1527,(R (R Z5087 u78 78) u84 84),Z1527,Z1527⟩,⟨(R u107 Z2271 107),(R Z5617 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,Z6870,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R Z7059 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1001,(R (R Z4687 u62 62) u126 126),Z7679,Z1001⟩,⟨Z1875,(R Z5238 u90 90),Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z5823,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3710,Z7233,Z262⟩,⟨Z1150,(R (R (R Z4824 u62 62) u87 87) u126 126),Z1150,Z1150⟩,⟨Z2020,(R Z5360 u84 84),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6308,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4056,(R (R Z7368 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R Z1333 u28 28),(R Z4974 u87 87),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5509 u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R (R Z6767 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4362 u62 62) u126 126),Z7503,(R u45 Z628 45)⟩,⟨Z1592,(R (R Z5116 u78 78) u90 90),Z1592,Z1592⟩,⟨(R u45 Z2312 45),(R Z5647 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),Z6910,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z7137,Z87⟩,⟨Z1093,(R (R Z4724 u62 62) u126 126),Z7783,Z1093⟩,⟨(R u45 Z1904 45),Z5265,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),(R (R Z5845 u62 62) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3759,(R (R Z7294 u16 16) u80 80),(R Z299 u78 78)⟩,⟨Z1166,Z4875,Z1166,Z1166⟩,⟨Z2052,(R (R (R Z5388 u62 62) u84 84) u126 126),Z2052,Z2052⟩,⟨Z2779,Z6460,Z2779,Z2779⟩⟩,⟨⟨Z460,(R (R Z4128 u78 78) u84 84),Z7400,Z460⟩,⟨Z1412,Z5008,Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R Z5537 u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),Z6793,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4436 u90 90),Z7536,(R Z697 u16 16)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5144 u78 78),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨Z2329,Z5693,Z2329,Z2329⟩,⟨Z3263,Z6932,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3591,(R (R Z7176 u16 16) u80 80),Z158⟩,⟨Z1109,(R (R (R Z4766 u62 62) u78 78) u126 126),Z1109,Z1109⟩,⟨Z1964,Z5303,Z1964,Z1964⟩,⟨Z2628,(R (R Z5866 u62 62) u126 126),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3820,(R (R Z7314 u16 16) u80 80),Z348⟩,⟨(R Z1223 u32 32),(R (R Z4901 u62 62) u126 126),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2068,(R (R (R Z5410 u62 62) u84 84) u126 126),Z2068,Z2068⟩,⟨Z2815,Z6592,Z2815,Z2815⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4188 u78 78),Z7423,(R (R Z511 u78 78) u90 90)⟩,⟨Z1500,Z5055,Z1500,Z1500⟩,⟨(R u107 Z2239 107),(R Z5578 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6824,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4506 u62 62) u126 126),Z7580,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z5178 u78 78),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5738,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3328,Z6964,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7018,(R u65 Z26 65)⟩,⟨Z960,Z4628,Z7652,Z960⟩,⟨Z1849,(R Z5207 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z5806,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3672,Z7204,(R u1 Z213 1)⟩,⟨Z1137,(R Z4799 u87 87),Z1137,Z1137⟩,⟨Z1990,(R (R Z5340 u84 84) u90 90),Z1990,Z1990⟩,⟨(R Z2679 u84 84),Z6160,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z379 u16 16),Z3976,(R (R Z7340 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1312,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1312,Z1312⟩,⟨Z2093,Z5459,Z2093,Z2093⟩,⟨Z2847,Z6742,Z2847,Z2847⟩⟩,⟨⟨(R Z589 u28 28),(R Z4292 u84 84),Z7464,(R Z589 u28 28)⟩,⟨(R u96 Z1547 96),(R (R Z5103 u78 78) u87 87),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u107 Z2275 107),(R (R (R Z5623 u62 62) u90 90) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3076 u28 28),Z6875,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R (R Z7066 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z1014 u28 28),Z4697,Z7697,(R Z1014 u28 28)⟩,⟨Z1880,(R Z5244 u90 90),Z1880,Z1880⟩,⟨(R u49 Z2529 49),Z5829,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z272,Z3716,Z7240,Z272⟩,⟨Z1154,(R Z4835 u90 90),Z1154,Z1154⟩,⟨Z2029,(R Z5365 u84 84),Z2029,Z2029⟩,⟨Z2734,Z6332,Z2734,Z2734⟩⟩,⟨⟨(R Z405 u80 80),Z4076,(R (R Z7374 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R Z1382 u28 28),(R Z4980 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2177,(R (R Z5517 u87 87) u90 90),Z2177,Z2177⟩,⟨Z2873,(R (R Z6773 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z660 109),(R Z4376 u87 87),Z7510,(R u109 Z660 109)⟩,⟨(R u96 Z1602 96),(R (R Z5123 u78 78) u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 Z2316 109),Z5657,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z6918 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,Z7141,(R u1 Z100 1)⟩,⟨Z1097,Z4743,Z7791,Z1097⟩,⟨(R u109 Z1925 109),Z5282,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R (R Z5852 u62 62) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3763,(R (R Z7299 u16 16) u80 80),Z308⟩,⟨Z1173,(R (R Z4881 u62 62) u126 126),Z1173,Z1173⟩,⟨Z2056,(R Z5393 u84 84),Z2056,Z2056⟩,⟨(R Z2784 u126 126),Z6480,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z477,(R Z4144 u78 78),Z7407,Z477⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R Z5027 u62 62) u126 126),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨(R u43 Z2225 43),(R Z5561 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4452 u90 90),Z7554,(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),Z5699,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3281 64),Z6937,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z164,Z3601,(R (R Z7181 u16 16) u80 80),Z164⟩,⟨Z1113,(R Z4771 u90 90),Z1113,Z1113⟩,⟨Z1968,(R (R Z5308 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2648,(R (R Z5871 u62 62) u126 126),Z2648,Z2648⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R (R Z7320 u16 16) u80 80),(R Z352 u87 87)⟩,⟨(R Z1227 u32 32),(R Z4910 u78 78),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2077,(R Z5414 u84 84),Z2077,Z2077⟩,⟨Z2821,(R (R Z6715 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z528 43),Z4206,Z7428,(R u43 Z528 43)⟩,⟨Z1507,(R Z5061 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2243 43),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z6835,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4524,Z7599,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5187 u78 78),Z1778,Z1778⟩,⟨(R Z2457 u16 16),Z5744,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z7032,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4648,Z7656,(R Z986 u84 84)⟩,⟨Z1858,(R (R Z5220 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R (R Z5812 u62 62) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7215,(R u65 Z227 65)⟩,⟨Z1141,(R Z4814 u87 87),Z1141,Z1141⟩,⟨Z1994,(R (R Z5346 u84 84) u90 90),Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R (R Z6248 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z4008,(R (R Z7348 u16 16) u80 80),Z385⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨Z2098,(R (R Z5479 u62 62) u126 126),Z2098,Z2098⟩,⟨Z2852,Z6746,Z2852,Z2852⟩⟩,⟨⟨(R u92 Z594 92),(R Z4300 u84 84),Z7481,(R u92 Z594 92)⟩,⟨Z1584,(R (R Z5108 u78 78) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z5631 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3093 92),Z6892,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z7078,(R u65 Z64 65)⟩,⟨Z1064,(R (R Z4704 u62 62) u126 126),Z7771,Z1064⟩,⟨Z1884,Z5250,Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R (R Z5835 u62 62) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3722,Z7261,Z286⟩,⟨Z1158,Z4846,Z1158,Z1158⟩,⟨Z2043,(R Z5370 u84 84),Z2043,Z2043⟩,⟨Z2757,Z6352,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z414 1),Z4096,(R (R Z7383 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R u92 Z1388 92),(R (R (R Z4989 u62 62) u90 90) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(R Z5521 u87 87),Z2203,Z2203⟩,⟨Z2882,(R (R Z6777 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z676,(R Z4404 u87 87),Z7517,Z676⟩,⟨Z1610,(R Z5127 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2321 109),(R (R Z5678 u62 62) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3248,(R (R Z6923 u16 16) u80 80),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,Z7155,(R u65 Z118 65)⟩,⟨Z1101,(R (R Z4752 u78 78) u84 84),Z7823,Z1101⟩,⟨Z1943,(R (R Z5290 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5856,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z318,Z3799,(R (R Z7303 u16 16) u80 80),Z318⟩,⟨Z1205,Z4888,Z1205,Z1205⟩,⟨Z2060,(R Z5398 u84 84),Z2060,Z2060⟩,⟨Z2795,Z6501,Z2795,Z2795⟩⟩,⟨⟨Z485,(R Z4166 u78 78),Z7412,Z485⟩,⟨Z1468,(R (R Z5034 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2229 107),(R Z5569 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,Z6809,Z2949,Z2949⟩⟩,⟨⟨Z767,(R (R (R Z4461 u62 62) u90 90) u126 126),Z7569,Z767⟩,⟨Z1744,(R Z5168 u78 78),Z1744,Z1744⟩,⟨(R u109 Z2357 109),(R (R Z5705 u62 62) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z6943,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z180,Z3632,(R (R Z7185 u16 16) u80 80),Z180⟩,⟨Z1124,(R (R Z4782 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1975,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1975,Z1975⟩,⟨Z2654,Z5976,Z2654,Z2654⟩⟩,⟨⟨Z357,Z3861,(R (R Z7325 u16 16) u80 80),Z357⟩,⟨(R u96 Z1247 96),(R Z4921 u84 84),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2081,(R Z5424 u87 87),Z2081,Z2081⟩,⟨(R Z2835 u87 87),Z6725,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4232,Z7432,(R u107 Z545 107)⟩,⟨Z1514,(R (R (R Z5074 u78 78) u84 84) u87 87),Z1514,Z1514⟩,⟨(R u43 Z2247 43),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),Z6851,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z897,Z4540,Z7603,Z897⟩,⟨Z1782,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1782,Z1782⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5750 u62 62) u126 126),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3392,Z6978,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z7003,(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u90 90),Z4592,Z7627,(R (R Z931 u84 84) u90 90)⟩,⟨(R u107 Z1818 107),(R Z5199 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R (R Z5794 u62 62) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3652,Z7191,(R Z190 u84 84)⟩,⟨Z1129,(R Z4792 u84 84),Z1129,Z1129⟩,⟨Z1983,(R (R Z5332 u84 84) u87 87),Z1983,Z1983⟩,⟨Z2666,Z6005,Z2666,Z2666⟩⟩,⟨⟨Z366,Z3881,(R (R Z7330 u16 16) u80 80),Z366⟩,⟨Z1293,(R (R Z4938 u84 84) u87 87),Z1293,Z1293⟩,⟨Z2086,(R Z5435 u90 90),Z2086,Z2086⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4246 u62 62) u126 126),Z7453,(R u107 Z557 107)⟩,⟨Z1519,(R (R Z5084 u78 78) u84 84),Z1519,Z1519⟩,⟨(R u43 Z2252 43),(R Z5597 u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),Z6863,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7054 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z995,Z4680,Z7669,Z995⟩,⟨Z1869,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1869,Z1869⟩,⟨Z2522,Z5818,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3691,Z7227,Z247⟩,⟨Z1146,(R Z4821 u87 87),Z1146,Z1146⟩,⟨Z2008,(R Z5352 u84 84),Z2008,Z2008⟩,⟨(R u113 Z2713 113),Z6296,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z395,(R (R Z4044 u62 62) u126 126),(R (R Z7365 u16 16) u80 80),Z395⟩,⟨Z1327,(R Z4968 u87 87),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5504 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2858 64),(R (R Z6764 u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4326,Z7492,(R Z613 u80 80)⟩,⟨Z1589,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2308 45),(R (R (R Z5641 u62 62) u90 90) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3121 45),Z6905,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,Z7110,(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),Z4720,Z7778,(R Z1089 u87 87)⟩,⟨Z1889,Z5260,Z1889,Z1889⟩,⟨(R u113 Z2555 113),Z5842,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3741,Z7276,Z296⟩,⟨Z1163,Z4870,Z1163,Z1163⟩,⟨Z2049,(R Z5384 u84 84),Z2049,Z2049⟩,⟨Z2772,Z6404,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u62 62) u126 126),(R (R Z7392 u16 16) u80 80),(R u65 Z449 65)⟩,⟨(R u92 Z1395 92),Z5004,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2212 43),(R Z5533 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u128 128),Z6788,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4420 u87 87),Z7533,(R Z694 u16 16)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z5139 u78 78),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u109 Z2326 109),Z5688,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),(R (R Z6928 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R (R Z7173 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1106,(R Z4763 u78 78),Z7846,Z1106⟩,⟨Z1959,Z5300,Z1959,Z1959⟩,⟨(R u113 Z2616 113),(R (R Z5862 u62 62) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3816,(R (R Z7309 u16 16) u80 80),Z333⟩,⟨Z1214,Z4898,Z1214,Z1214⟩,⟨Z2065,(R Z5407 u84 84),Z2065,Z2065⟩,⟨Z2810,Z6586,Z2810,Z2810⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4178 u78 78),Z7419,(R (R Z508 u78 78) u90 90)⟩,⟨Z1494,Z5050,Z1494,Z1494⟩,⟨(R u107 Z2235 107),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2986,Z6821,Z2986,Z2986⟩⟩,⟨⟨Z776,Z4494,Z7574,Z776⟩,⟨Z1768,(R Z5175 u78 78),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,Z6959,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7007,(R u65 Z23 65)⟩,⟨Z941,(R (R Z4616 u62 62) u126 126),Z7636,Z941⟩,⟨Z1833,(R Z5204 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R (R Z5800 u62 62) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3660,Z7198,(R u1 Z200 1)⟩,⟨Z1133,(R Z4796 u84 84),Z1133,Z1133⟩,⟨Z1987,(R (R Z5337 u84 84) u87 87),Z1987,Z1987⟩,⟨(R Z2676 u84 84),(R (R Z6040 u16 16) u80 80),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R (R Z7337 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R Z1304 u90 90),(R Z4946 u84 84),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2090,(R (R Z5452 u62 62) u126 126),Z2090,Z2090⟩,⟨Z2844,Z6739,Z2844,Z2844⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4264 u84 84) u90 90),Z7457,(R (R Z586 u16 16) u28 28)⟩,⟨Z1536,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1536,Z1536⟩,⟨(R u107 Z2272 107),(R Z5619 u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,Z6871,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z7060 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1002,(R (R Z4688 u62 62) u126 126),Z7680,Z1002⟩,⟨Z1876,(R Z5239 u90 90),Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z5825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3712,Z7234,Z263⟩,⟨Z1151,(R Z4825 u87 87),Z1151,Z1151⟩,⟨Z2021,(R (R (R Z5361 u62 62) u84 84) u126 126),Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6314,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z402,(R Z4060 u84 84),(R (R Z7371 u16 16) u80 80),Z402⟩,⟨Z1360,(R Z4975 u87 87),Z1360,Z1360⟩,⟨Z2155,(R (R Z5513 u87 87) u90 90),Z2155,Z2155⟩,⟨Z2869,(R (R Z6770 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4364 u62 62) u126 126),Z7504,(R u45 Z634 45)⟩,⟨(R Z1597 u32 32),(R (R Z5119 u78 78) u90 90),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u109 Z2313 109),(R (R (R Z5648 u62 62) u90 90) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),Z6913,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7138,Z88⟩,⟨(R Z1094 u87 87),(R (R Z4732 u62 62) u126 126),Z7784,(R Z1094 u87 87)⟩,⟨Z1913,(R (R Z5266 u62 62) u126 126),Z1913,Z1913⟩,⟨Z2574,Z5847,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3760,(R (R Z7295 u16 16) u80 80),Z300⟩,⟨Z1167,Z4878,Z1167,Z1167⟩,⟨Z2053,(R Z5389 u84 84),Z2053,Z2053⟩,⟨(R Z2781 u126 126),Z6466,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4136 u78 78) u87 87),Z7402,Z471⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R Z5010 u62 62) u126 126),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u43 Z2218 43),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),Z6794,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R Z4440 u90 90),Z7537,Z724⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R (R Z5146 u62 62) u78 78) u126 126),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u45 Z2330 45),(R (R Z5696 u62 62) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3269 64),Z6933,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨Z159,Z3595,(R (R Z7177 u16 16) u80 80),Z159⟩,⟨Z1110,(R Z4767 u78 78),Z1110,Z1110⟩,⟨Z1965,Z5304,Z1965,Z1965⟩,⟨Z2645,Z5867,Z2645,Z2645⟩⟩,⟨⟨(R Z349 u87 87),Z3823,(R (R Z7315 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1224,(R (R Z4903 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2069,(R Z5411 u84 84),Z2069,Z2069⟩,⟨Z2816,Z6594,Z2816,Z2816⟩⟩,⟨⟨Z512,Z4196,Z7425,Z512⟩,⟨Z1501,(R (R Z5056 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2240 107),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2996 u90 90),Z6825,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4508 u62 62) u126 126),Z7584,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5739,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,Z6967,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7020,(R u65 Z27 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4638,Z7653,(R (R Z983 u84 84) u87 87)⟩,⟨Z1850,(R Z5209 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z5807,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,Z7206,(R u65 Z221 65)⟩,⟨Z1138,Z4802,Z1138,Z1138⟩,⟨Z1991,(R (R Z5343 u84 84) u90 90),Z1991,Z1991⟩,⟨(R Z2680 u84 84),Z6186,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z380,(R Z3980 u78 78),(R (R Z7341 u16 16) u80 80),Z380⟩,⟨Z1313,(R Z4951 u84 84),Z1313,Z1313⟩,⟨Z2094,Z5460,Z2094,Z2094⟩,⟨(R u64 Z2848 64),Z6743,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4294 u84 84),Z7475,(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R Z5104 u78 78) u87 87),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u107 Z2276 107),(R Z5625 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u92 Z3082 92),Z6878,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7069,(R u1 Z45 1)⟩,⟨Z1042,Z4698,Z7702,Z1042⟩,⟨Z1881,(R (R (R Z5245 u62 62) u90 90) u126 126),Z1881,Z1881⟩,⟨(R u49 Z2530 49),(R (R Z5830 u62 62) u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3718,Z7246,Z276⟩,⟨Z1155,(R (R (R Z4836 u62 62) u90 90) u126 126),Z1155,Z1155⟩,⟨Z2032,(R Z5366 u84 84),Z2032,Z2032⟩,⟨Z2750,Z6334,Z2750,Z2750⟩⟩,⟨⟨Z406,Z4080,(R (R Z7375 u16 16) u80 80),Z406⟩,⟨(R Z1383 u28 28),(R Z4983 u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2178,(R (R Z5518 u87 87) u90 90),Z2178,Z2178⟩,⟨Z2876,(R (R Z6774 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z663 109),(R Z4380 u87 87),Z7513,(R u109 Z663 109)⟩,⟨(R u96 Z1604 96),(R (R Z5124 u78 78) u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 Z2317 109),Z5658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3215 64),(R (R Z6919 u16 16) u80 80),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z7142,(R u65 Z115 65)⟩,⟨Z1098,Z4745,Z7792,Z1098⟩,⟨(R u109 Z1930 109),(R (R Z5283 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2586 49),Z5853,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z309,Z3764,(R (R Z7300 u16 16) u80 80),Z309⟩,⟨Z1201,Z4882,Z1201,Z1201⟩,⟨Z2057,(R (R (R Z5395 u62 62) u84 84) u126 126),Z2057,Z2057⟩,⟨(R Z2785 u126 126),Z6484,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z478,(R Z4148 u78 78),Z7408,Z478⟩,⟨(R u92 (R (R Z1463 u84 84) u90 90) 92),Z5028,(R u92 (R (R Z1463 u84 84) u90 90) 92),(R u92 (R (R Z1463 u84 84) u90 90) 92)⟩,⟨(R u107 Z2226 107),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z6801,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4456 u90 90),Z7558,(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),(R (R Z5700 u62 62) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R (R Z3287 u32 32) u62 62) 64),Z6938,(R u64 (R (R Z3287 u32 32) u62 62) 64),(R u64 (R (R Z3287 u32 32) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z172,Z3606,(R (R Z7182 u16 16) u80 80),Z172⟩,⟨Z1114,Z4772,Z1114,Z1114⟩,⟨Z1969,(R (R Z5310 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2650,(R (R Z5872 u62 62) u126 126),Z2650,Z2650⟩⟩,⟨⟨Z353,Z3845,(R (R Z7321 u16 16) u80 80),Z353⟩,⟨(R u96 Z1241 96),(R Z4913 u78 78),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2078,(R (R (R Z5415 u62 62) u84 84) u126 126),Z2078,Z2078⟩,⟨Z2827,Z6717,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),Z4208,Z7429,(R u43 Z530 43)⟩,⟨Z1509,(R Z5066 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R Z5583 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),Z6848,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4532,Z7600,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R (R (R Z5188 u62 62) u78 78) u126 126),Z1779,Z1779⟩,⟨(R Z2482 u128 128),(R (R Z5745 u62 62) u126 126),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3372,Z6974,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7037 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z988 u87 87),Z4652,Z7657,(R Z988 u87 87)⟩,⟨Z1859,(R (R Z5222 u87 87) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z5813,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,Z7216,(R u65 Z232 65)⟩,⟨Z1142,(R Z4815 u87 87),Z1142,Z1142⟩,⟨Z1995,(R (R Z5347 u84 84) u90 90),Z1995,Z1995⟩,⟨(R u49 Z2694 49),(R (R Z6261 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,Z4016,(R (R Z7351 u16 16) u80 80),Z386⟩,⟨Z1317,Z4958,Z1317,Z1317⟩,⟨Z2099,(R (R Z5486 u62 62) u126 126),Z2099,Z2099⟩,⟨Z2853,(R (R Z6748 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z599 92),(R Z4302 u84 84),Z7483,(R u92 Z599 92)⟩,⟨Z1585,(R (R Z5109 u78 78) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2300 45),(R Z5634 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u92 Z3094 92),Z6897,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7086,(R u65 Z65 65)⟩,⟨Z1065,Z4706,Z7772,Z1065⟩,⟨Z1885,Z5253,Z1885,Z1885⟩,⟨(R u113 Z2551 113),Z5836,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3733,Z7262,Z289⟩,⟨Z1159,(R (R Z4847 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2044,(R (R (R Z5371 u62 62) u84 84) u126 126),Z2044,Z2044⟩,⟨(R Z2759 u62 62),Z6356,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R (R Z7384 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u92 Z1389 92),Z4997,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(R Z5527 u87 87),Z2204,Z2204⟩,⟨Z2885,Z6779,Z2885,Z2885⟩⟩,⟨⟨Z679,(R Z4408 u87 87),Z7518,Z679⟩,⟨Z1611,(R Z5133 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2322 109),Z5682,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3250,(R (R Z6924 u16 16) u80 80),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7156,(R u65 Z125 65)⟩,⟨Z1102,(R (R Z4754 u78 78) u87 87),Z7833,Z1102⟩,⟨Z1944,Z5295,Z1944,Z1944⟩,⟨(R u113 Z2604 113),Z5857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3800,(R (R Z7304 u16 16) u80 80),Z320⟩,⟨Z1207,(R (R Z4892 u62 62) u126 126),Z1207,Z1207⟩,⟨Z2061,(R (R (R Z5401 u62 62) u84 84) u126 126),Z2061,Z2061⟩,⟨Z2796,Z6528,Z2796,Z2796⟩⟩,⟨⟨Z489,(R Z4168 u78 78),Z7414,Z489⟩,⟨Z1471,Z5039,Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,Z6810,Z2960,Z2960⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4462 u62 62) u90 90) u126 126),Z7570,(R Z772 u80 80)⟩,⟨Z1746,(R Z5169 u78 78),Z1746,Z1746⟩,⟨(R u109 Z2360 109),(R (R Z5707 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z182,Z3633,(R (R Z7186 u16 16) u80 80),Z182⟩,⟨Z1125,(R (R Z4785 u84 84) u87 87),Z1125,Z1125⟩,⟨Z1976,(R (R (R Z5327 u84 84) u87 87) u90 90),Z1976,Z1976⟩,⟨Z2659,Z5984,Z2659,Z2659⟩⟩,⟨⟨Z359,Z3866,(R (R Z7326 u16 16) u80 80),Z359⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z4924 u90 90),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2082,(R (R (R Z5429 u62 62) u87 87) u126 126),Z2082,Z2082⟩,⟨(R Z2836 u87 87),Z6726,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4234,Z7435,(R u107 Z547 107)⟩,⟨Z1515,(R (R (R Z5075 u78 78) u84 84) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2248 43),(R Z5587 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),Z6852,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z906,Z4542,Z7608,Z906⟩,⟨Z1784,(R (R Z5194 u84 84) u87 87),Z1784,Z1784⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5752 u62 62) u126 126),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3394,Z6980,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38962 ok38962)
