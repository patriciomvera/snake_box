import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37607 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 215421) (lf 5639) (lf 5639)) (node (lf 8104935922943110) (lf 8951006083193872) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275684015) (lf 7471892081439790) (lf 34275684015) (lf 34275684015)) (node (lf 62772907) (lf 31721549872) (lf 62772907) (lf 62772907))) (node (node (lf 7048439728771718) (lf 13426109218846) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 89647) (lf 8738526533284888) (lf 89647) (lf 89647)) (node (lf 40523) (lf 8739493169369146) (lf 40523) (lf 40523)) (node (lf 31780455) (lf 9023585662327912) (lf 31780455) (lf 31780455))) (node (node (lf 12853769) (lf 12806293058614) (lf 12853769) (lf 12853769)) (node (lf 25146779283) (lf 7471889933956126) (lf 25146779283) (lf 25146779283)) (node (lf 8600133718083732) (lf 9020274242518024) (lf 8600133718083732) (lf 8600133718083732)) (lf 131713)) (node (node (lf 29031214216) (lf 7047751441333264) (lf 29031214216) (lf 29031214216)) (node (lf 5624718865320142872) (lf 8739490753450024) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 67219664) (lf 16787446984724) (lf 67219664) (lf 67219664)) (lf 209815))) (node (node (node (lf 6836920372497540) (lf 13423421184016) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14107824677) (lf 6063277284020248) (lf 14107824677) (lf 14107824677)) (node (lf 34544647857) (lf 6556824327711796) (lf 34544647857) (lf 34544647857)) (node (lf 34288293551) (lf 16791473516594) (lf 34288293551) (lf 34288293551))) (node (node (lf 8717) (lf 13426111840296) (lf 8717) (lf 8717)) (node (lf 25681548967) (lf 8953893374980120) (lf 25681548967) (lf 25681548967)) (node (lf 6020685853485732934) (lf 8951424842508352) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16271069753)) (node (node (lf 39660179) (lf 17067437518906) (lf 39660179) (lf 39660179)) (node (lf 15718443541) (lf 8951420279105566) (lf 15718443541) (lf 15718443541)) (node (lf 108183) (lf 16240650245132) (lf 108183) (lf 108183)) (lf 206083)) (node (node (lf 81439) (lf 6415394811697168) (lf 81439) (lf 81439)) (node (lf 50689717) (lf 8948810818018348) (lf 50689717) (lf 50689717)) (node (lf 8530729332999330) (lf 11429459545124) (lf 8530729332999330) (lf 8530729332999330)) (lf 215373))) (node (node (node (lf 37556871) (lf 17480957361168) (lf 37556871) (lf 37556871)) (node (lf 87595) (lf 7259820821862424) (lf 87595) (lf 87595)) (node (lf 15696546595972) (lf 8950598598168628) (lf 15696546595972) (lf 15696546595972)) (node (lf 25305976197168) (lf 16386402865208) (lf 25305976197168) (lf 25305976197168))) (node (node (lf 10611334667) (lf 13767023562796) (lf 10611334667) (lf 10611334667)) (node (lf 8737021457) (lf 6767240414255134) (lf 8737021457) (lf 8737021457)) (node (lf 21274185) (lf 15965762922026) (lf 21274185) (lf 21274185)) (lf 17625670340824)) (node (node (lf 12389946041476) (lf 17069316567112) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664854567) (lf 7048854174194728) (lf 7664854567) (lf 7664854567)) (node (lf 111305) (lf 17623898193932) (lf 111305) (lf 111305)) (lf 218397)) (node (node (lf 33297) (lf 8948807059921936) (lf 33297) (lf 33297)) (node (lf 8740695583) (lf 8949635451745324) (lf 8740695583) (lf 8740695583)) (node (lf 64869095) (lf 17614231334948) (lf 64869095) (lf 64869095)) (lf 213335))) (node (node (node (lf 22720877191) (lf 17064347627544) (lf 22720877191) (lf 22720877191)) (node (lf 88621) (lf 7049264343574552) (lf 88621) (lf 88621)) (node (lf 27030030985) (lf 7472855227863094) (lf 27030030985) (lf 27030030985)) (node (lf 30714421) (lf 16245765218372) (lf 30714421) (lf 30714421))) (node (node (lf 23529856647) (lf 14182430317614) (lf 23529856647) (lf 23529856647)) (node (lf 25950509737) (lf 6767790170073118) (lf 25950509737) (lf 25950509737)) (node (lf 58963) (lf 6202225919532040) (lf 58963) (lf 58963)) (lf 99677300)) (node (node (lf 41758343) (lf 6343651677450256) (lf 41758343) (lf 41758343)) (node (lf 8739122729) (lf 7471616398224424) (lf 8739122729) (lf 8739122729)) (node (lf 108235) (lf 8596276678510612) (lf 108235) (lf 108235)) (lf 219437)) (node (node (lf 8033879178167428) (lf 6768200607888400) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25954186927) (lf 6415948594047022) (lf 25954186927) (lf 25954186927)) (node (lf 33481396905) (lf 9020278269049894) (lf 33481396905) (lf 33481396905)) (lf 216433)))) (node (node (node (node (lf 71301) (lf 210303) (lf 71301) (lf 71301)) (node (lf 5513169417) (lf 5921852599843864) (lf 5513169417) (lf 5513169417)) (node (lf 8950050334534830) (lf 7261198164197422) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 31871060140) (lf 8386960908909616) (lf 31871060140) (lf 31871060140))) (node (node (lf 37558923) (lf 14594742986782) (lf 37558923) (lf 37558923)) (node (lf 6319525391) (lf 7472301445513240) (lf 6319525391) (lf 6319525391)) (node (lf 54367883) (lf 8951011720338490) (lf 54367883) (lf 54367883)) (lf 65400563)) (node (node (lf 28089589389) (lf 13770115551286) (lf 28089589389) (lf 28089589389)) (node (lf 8527149196461202) (lf 7261196016713758) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 61017) (lf 8389841758244872) (lf 61017) (lf 61017)) (lf 33881721)) (node (node (lf 30235) (lf 8947707548285968) (lf 30235) (lf 30235)) (node (lf 11056284949042202) (lf 8951009304419368) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 124645) (lf 9020688169994260) (lf 124645) (lf 124645)) (lf 217409))) (node (node (node (lf 37032581) (lf 13424763366416) (lf 37032581) (lf 37032581)) (node (lf 14105727497) (lf 6555858496933912) (lf 14105727497) (lf 14105727497)) (node (lf 101059) (lf 8738255413472308) (lf 101059) (lf 101059)) (node (lf 17486886587598) (lf 9020279879662642) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23257750155) (lf 17065021599784) (lf 23257750155) (lf 23257750155)) (node (lf 32123999887) (lf 6415121812836382) (lf 32123999887) (lf 32123999887)) (node (lf 28105873039) (lf 8951013599386696) (lf 28105873039) (lf 28105873039)) (lf 6777925770117427256)) (node (node (lf 76309) (lf 13769707917376) (lf 76309) (lf 76309)) (node (lf 10844765592766484) (lf 6415398032922664) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 16934037458070) (lf 8597100238495756) (lf 16934037458070) (lf 16934037458070)) (lf 201993)) (node (node (lf 25677344399) (lf 7259819748120592) (lf 25677344399) (lf 25677344399)) (node (lf 25818654892) (lf 7260373262034988) (lf 25818654892) (lf 25818654892)) (node (lf 64344805) (lf 6274934884556836) (lf 64344805) (lf 64344805)) (lf 210255))) (node (node (node (lf 39657095) (lf 13423691717656) (lf 39657095) (lf 39657095)) (node (lf 5370334616419582986) (lf 6345164579691544) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 60658375) (lf 8953897133076532) (lf 60658375) (lf 60658375)) (node (lf 25305974612016) (lf 32811051064) (lf 25305974612016) (lf 25305974612016))) (node (node (lf 21378702987) (lf 17068647837740) (lf 21378702987) (lf 21378702987)) (node (lf 17064493) (lf 8737565265909790) (lf 17064493) (lf 17064493)) (node (lf 10892382737) (lf 31165818424) (lf 10892382737) (lf 10892382737)) (lf 63035)) (node (node (lf 14592727393412) (lf 17070130262094) (lf 14592727393412) (lf 14592727393412)) (node (lf 5588619561984085014) (lf 8948810281147432) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56988313) (lf 8386131711779854) (lf 56988313) (lf 56988313)) (lf 217375)) (node (node (lf 22051) (lf 7049263269832720) (lf 22051) (lf 22051)) (node (lf 17062723103) (lf 8738941534502956) (lf 17062723103) (lf 17062723103)) (node (lf 62770855) (lf 9020278000614436) (lf 62770855) (lf 62770855)) (lf 212315))) (node (node (node (lf 20573393541) (lf 13422887981086) (lf 20573393541) (lf 20573393541)) (node (lf 6588484109) (lf 8949220450527256) (lf 6588484109) (lf 6588484109)) (node (lf 31327621829) (lf 8739904949361718) (lf 31327621829) (lf 31327621829)) (node (lf 33484556981) (lf 16799279147076) (lf 33484556981) (lf 33484556981))) (node (node (lf 6132957785691270) (lf 17068648362030) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 13217941772456) (lf 8738115021727774) (lf 13217941772456) (lf 13217941772456)) (node (lf 124627) (lf 5851894024521736) (lf 124627) (lf 124627)) (lf 6886012574028577854)) (node (node (lf 78361) (lf 7047339124469776) (lf 78361) (lf 78361)) (node (lf 16255315497) (lf 7049678807921704) (lf 16255315497) (lf 16255315497)) (node (lf 128667) (lf 9018901463585812) (lf 128667) (lf 128667)) (lf 202035)) (node (node (lf 7394316839) (lf 8738525459543056) (lf 7394316839) (lf 7394316839)) (node (lf 25954184863) (lf 8738117169211438) (lf 25954184863) (lf 25954184863)) (node (lf 8741766846058664) (lf 16241463418922) (lf 8741766846058664) (lf 8741766846058664)) (lf 203659)))) (node (node (node (node (lf 71303) (lf 217471) (lf 71303) (lf 71303)) (node (lf 14105727527) (lf 6414433812757528) (lf 14105727527) (lf 14105727527)) (node (lf 8949980942916766) (lf 7472854154121262) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 122479) (lf 8389847126954032) (lf 122479) (lf 122479))) (node (node (lf 40705675) (lf 17476666063902) (lf 40705675) (lf 40705675)) (node (lf 5444222897855679502) (lf 7472851201331224) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 21269005) (lf 7261750335934528) (lf 21269005) (lf 21269005)) (lf 66973427)) (node (node (lf 28089588361) (lf 17479217511478) (lf 28089588361) (lf 28089588361)) (node (lf 7664330277) (lf 7261745772531742) (lf 7664330277) (lf 7664330277)) (node (lf 60999) (lf 6202638773266444) (lf 60999) (lf 60999)) (lf 33878593)) (node (node (lf 49102491) (lf 6415119933788176) (lf 49102491) (lf 49102491)) (node (lf 50165403) (lf 6345167264046124) (lf 50165403) (lf 50165403)) (node (lf 124647) (lf 8600949602963476) (lf 124647) (lf 124647)) (lf 209221))) (node (node (node (lf 39131781) (lf 13426105548816) (lf 39131781) (lf 39131781)) (node (lf 31317118601) (lf 8737289582694424) (lf 31317118601) (lf 31317118601)) (node (lf 22319685) (lf 8738530291381300) (lf 22319685) (lf 22319685)) (node (lf 17486885526702) (lf 16380765699128) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 11839114384516) (lf 11980317154348) (lf 11839114384516) (lf 11839114384516)) (node (lf 8386960926004390) (lf 7259546749259806) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 32132404879) (lf 8740320487450702) (lf 32132404879) (lf 32132404879)) (lf 33485089513)) (node (node (lf 22309397) (lf 14594341644352) (lf 22309397) (lf 22309397)) (node (lf 32930883221) (lf 7259822969346088) (lf 32930883221) (lf 32930883221)) (node (lf 23374361) (lf 16786373242892) (lf 23374361) (lf 23374361)) (lf 211225)) (node (node (lf 25543126158) (lf 6345163505949712) (lf 25543126158) (lf 25543126158)) (node (lf 48851116) (lf 6556823253969964) (lf 48851116) (lf 48851116)) (node (lf 62245573) (lf 12254093272100) (lf 62245573) (lf 62245573)) (lf 218447))) (node (node (node (lf 52252295) (lf 13424765463576) (lf 52252295) (lf 52252295)) (node (lf 23533541003) (lf 7048852026711064) (lf 23533541003) (lf 23533541003)) (node (lf 8106588688450694) (lf 8738530559816758) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64349875) (lf 8176268870715454) (lf 64349875) (lf 64349875))) (node (node (lf 23526186631) (lf 13424502794286) (lf 23526186631) (lf 23526186631)) (node (lf 17064465) (lf 6556271619103774) (lf 17064465) (lf 17064465)) (node (lf 41489) (lf 31730802768) (lf 41489) (lf 41489)) (lf 66975419)) (node (node (lf 14430743) (lf 17483234322499) (lf 14430743) (lf 14430743)) (node (lf 16930540709014) (lf 7049266491058216) (lf 16930540709014) (lf 16930540709014)) (node (lf 63051) (lf 16245751062542) (lf 63051) (lf 63051)) (lf 208167)) (node (node (lf 87715) (lf 8949219376785424) (lf 87715) (lf 87715)) (node (lf 8471207455) (lf 8739491290320940) (lf 8471207455) (lf 8471207455)) (node (lf 31773257) (lf 12116922753062) (lf 31773257) (lf 31773257)) (lf 221531))) (node (node (node (lf 27017941637) (lf 12391424747550) (lf 27017941637) (lf 27017941637)) (node (lf 45438605) (lf 7260508016634904) (lf 45438605) (lf 45438605)) (node (lf 31327621769) (lf 8953897401511990) (lf 31327621769) (lf 31327621769)) (node (lf 17075377129652) (lf 8600957656027216) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7259959083209862) (lf 13218341486644) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 91699) (lf 7049402587835422) (lf 91699) (lf 91699)) (node (lf 11970669802988612) (lf 11425701448712) (lf 11970669802988612) (lf 11970669802988612)) (lf 34560931519)) (node (node (lf 14955017) (lf 8947295231422480) (lf 14955017) (lf 14955017)) (node (lf 16257413685) (lf 8949634914874408) (lf 16257413685) (lf 16257413685)) (node (lf 65119) (lf 8597101312237588) (lf 65119) (lf 65119)) (lf 210231)) (node (node (lf 24606232199) (lf 7472300371771408) (lf 24606232199) (lf 24606232199)) (node (lf 34276212383) (lf 7049404735319086) (lf 34276212383) (lf 34276212383)) (node (lf 32298539) (lf 8389846321647658) (lf 32298539) (lf 32298539)) (lf 215971)))) (node (node (node (node (lf 75403) (lf 13420736819216) (lf 75403) (lf 75403)) (node (lf 7663276581) (lf 7258858749180952) (lf 7663276581) (lf 7663276581)) (node (lf 17068593) (lf 8951010109725742) (lf 17068593) (lf 17068593)) (node (lf 33349167) (lf 17623907631152) (lf 33349167) (lf 33349167))) (node (node (lf 53302923) (lf 13423427475496) (lf 53302923) (lf 53302923)) (node (lf 32124526247) (lf 8739900922829848) (lf 32124526247) (lf 32124526247)) (node (lf 44579719180) (lf 7473268886903872) (lf 44579719180) (lf 44579719180)) (lf 64868023)) (node (node (lf 14313150027912) (lf 13770116599866) (lf 14313150027912) (lf 14313150027912)) (node (lf 15717393957) (lf 7473264323501086) (lf 15717393957) (lf 15717393957)) (node (lf 111303) (lf 9017388561344524) (lf 111303) (lf 111303)) (lf 34560930497)) (node (node (lf 13845) (lf 8737288508952592) (lf 13845) (lf 13845)) (node (lf 65894059) (lf 7048854711065644) (lf 65894059) (lf 65894059)) (node (lf 120515) (lf 8601361919826964) (lf 120515) (lf 120515)) (lf 216393))) (node (node (node (lf 51718789) (lf 14594739316752) (lf 51718789) (lf 51718789)) (node (lf 15966585310372) (lf 6415395885439000) (lf 15966585310372) (lf 15966585310372)) (node (lf 30791797381) (lf 7472305203609652) (lf 30791797381) (lf 30791797381)) (node (lf 29139505) (lf 17618526308408) (lf 29139505) (lf 29139505))) (node (node (lf 73231) (lf 13217241782307) (lf 73231) (lf 73231)) (node (lf 90673) (lf 6133921711937566) (lf 90673) (lf 90673)) (node (lf 16383207117966) (lf 31711077896) (lf 16383207117966) (lf 16383207117966)) (lf 17625670871272)) (node (node (lf 24333593221) (lf 17480559688768) (lf 24333593221) (lf 24333593221)) (node (lf 32930876053) (lf 6345166727175208) (lf 32930876053) (lf 32930876053)) (node (lf 111317) (lf 16245750538252) (lf 111317) (lf 111317)) (lf 211229)) (node (node (lf 33311) (lf 7048850952969232) (lf 33311) (lf 33311)) (node (lf 8740697647) (lf 8738254339730476) (lf 8740697647) (lf 8740697647)) (node (lf 60132005) (lf 13078728568868) (lf 60132005) (lf 60132005)) (lf 217429))) (node (node (node (lf 9804456457) (lf 13770107686936) (lf 9804456457) (lf 9804456457)) (node (lf 8245948290520738) (lf 8948808133663768) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5912387943877872708) (lf 7472305472045110) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16271074869) (lf 8389849006002238) (lf 16271074869) (lf 16271074869))) (node (node (lf 27829019279) (lf 13426113413166) (lf 27829019279) (lf 27829019279)) (node (lf 23802501777) (lf 8737702704864286) (lf 23802501777) (lf 23802501777)) (node (lf 54894225) (lf 17624968783955) (lf 54894225) (lf 54894225)) (lf 33879669)) (node (node (lf 40185479) (lf 5569595485728784) (lf 40185479) (lf 40185479)) (node (lf 8739122741) (lf 8949222598010920) (lf 8739122741) (lf 8739122741)) (node (lf 113363) (lf 6203739358644244) (lf 113363) (lf 113363)) (lf 207147)) (node (node (lf 24338846373) (lf 7260506942893072) (lf 24338846373) (lf 24338846373)) (node (lf 17062194735) (lf 8951009841290284) (lf 17062194735) (lf 17062194735)) (node (lf 33481412297) (lf 15965226037286) (lf 33481412297) (lf 33481412297)) (lf 209251))) (node (node (node (lf 27022144137) (lf 13425303909406) (lf 27022144137) (lf 27022144137)) (node (lf 45435533) (lf 6768201681630232) (lf 45435533) (lf 45435533)) (node (lf 8177644761352328) (lf 8738943413551162) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17075373451444) (lf 17623916019792) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 6581132809) (lf 17066632212532) (lf 6581132809) (lf 6581132809)) (node (lf 25146780339) (lf 8949358694788126) (lf 25146780339) (lf 25146780339)) (node (lf 8600134121530564) (lf 16241454505992) (lf 8600134121530564) (lf 8600134121530564)) (lf 17626477227198)) (node (node (lf 20574709896) (lf 6344063994313744) (lf 20574709896) (lf 20574709896)) (node (lf 8739115545) (lf 8738940997632040) (lf 8739115545) (lf 8739115545)) (node (lf 34417520848) (lf 8597238751192084) (lf 34417520848) (lf 34417520848)) (lf 198969)) (node (node (lf 6415535501558918) (lf 8739487532224528) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25684696735) (lf 8949360842271790) (lf 25684696735) (lf 25684696735)) (node (lf 62248651) (lf 12255703884848) (lf 62248651) (lf 62248651)) (lf 201607))))) (node (node (node (node (node (lf 9735) (lf 217469) (lf 9735) (lf 9735)) (node (lf 86569) (lf 8740312165951504) (lf 86569) (lf 86569)) (node (lf 34275683999) (lf 8738529486074926) (lf 34275683999) (lf 34275683999)) (node (lf 65918635) (lf 16378886647856) (lf 65918635) (lf 65918635))) (node (node (lf 7048439728771716) (lf 13770109259806) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6589011471) (lf 8949632767390744) (lf 6589011471) (lf 6589011471)) (node (lf 54859) (lf 8950599403475002) (lf 54859) (lf 54859)) (node (lf 31780407) (lf 16799558068334) (lf 31780407) (lf 31780407))) (node (node (lf 4902734445166467080) (lf 13425310200886) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 32664022707) (lf 8738527338591262) (lf 32664022707) (lf 32664022707)) (node (lf 45651) (lf 8176261622958088) (lf 45651) (lf 45651)) (lf 33881721)) (node (node (lf 29031213192) (lf 7258857675439120) (lf 29031213192) (lf 29031213192)) (node (lf 95803) (lf 8950596987555880) (lf 95803) (lf 95803)) (node (lf 6381115388755739682) (lf 17612083851284) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 211265))) (node (node (node (lf 3412485) (lf 13423689620496) (lf 3412485) (lf 3412485)) (node (lf 14103628297) (lf 6133646028722200) (lf 14103628297) (lf 14103628297)) (node (lf 67470001) (lf 6767930561817652) (lf 67470001) (lf 67470001)) (node (lf 34288291535) (lf 17616110383154) (lf 34288291535) (lf 34288291535))) (node (node (lf 11805197) (lf 14182428744744) (lf 11805197) (lf 11805197)) (node (lf 23533014671) (lf 6063278089326622) (lf 23533014671) (lf 23533014671)) (node (lf 6020121941324106766) (lf 8953898743689280) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17345860153)) (node (node (lf 40708755) (lf 17068651507770) (lf 40708755) (lf 40708755)) (node (lf 15717386773) (lf 8953894180286494) (lf 15717386773) (lf 15717386773)) (node (lf 126663) (lf 6274931663331340) (lf 126663) (lf 126663)) (lf 209815)) (node (node (lf 16530959) (lf 6556132301101072) (lf 16530959) (lf 16530959)) (node (lf 50689709) (lf 6415948325611564) (lf 50689709) (lf 50689709)) (node (lf 27576869) (lf 8174203796737060) (lf 27576869) (lf 27576869)) (lf 216397))) (node (node (node (lf 39654023) (lf 11222520970264) (lf 39654023) (lf 39654023)) (node (lf 7931189803) (lf 7470927055968280) (lf 7931189803) (lf 7931189803)) (node (lf 101959) (lf 8739904680926260) (lf 101959) (lf 101959)) (node (lf 25303558692912) (lf 16798721298488) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 10611334663) (lf 13770112929836) (lf 10611334663) (lf 10611334663)) (node (lf 17064495) (lf 7048715393062942) (lf 17064495) (lf 17064495)) (node (lf 41551) (lf 14527773057072) (lf 41551) (lf 41551)) (lf 128635)) (node (node (lf 14588969297028) (lf 17069324955720) (lf 14588969297028) (lf 14588969297028)) (node (lf 8470160935) (lf 7259960408300584) (lf 8470160935) (lf 8470160935)) (node (lf 127705) (lf 9023985631160332) (lf 127705) (lf 127705)) (lf 220445)) (node (node (lf 17052177) (lf 6415944567515152) (lf 17052177) (lf 17052177)) (node (lf 17062723127) (lf 7050091661656108) (lf 17062723127) (lf 17062723127)) (node (lf 61198023) (lf 16243340901412) (lf 61198023) (lf 61198023)) (lf 214359))) (node (node (node (lf 22722974343) (lf 17068642594840) (lf 22722974343) (lf 22722974343)) (node (lf 6588487205) (lf 7260370577680408) (lf 6588487205) (lf 6588487205)) (node (lf 31327621831) (lf 8739492632498230) (lf 31327621831) (lf 31327621831)) (node (lf 33484564181) (lf 16248986456132) (lf 33484564181) (lf 33484564181))) (node (node (lf 27824823943) (lf 14591925725230) (lf 27824823943) (lf 27824823943)) (node (lf 23801975441) (lf 7049265148880926) (lf 23801975441) (lf 23801975441)) (node (lf 42515) (lf 10188750858248) (lf 42515) (lf 42515)) (lf 99680372)) (node (node (lf 48053911) (lf 6414020422152208) (lf 48053911) (lf 48053911)) (node (lf 8739122713) (lf 8738253802859560) (lf 8739122713) (lf 8739122713)) (node (lf 108187) (lf 9018489146722324) (lf 108187) (lf 108187)) (lf 216367)) (node (node (lf 8034428933981316) (lf 7049675586696208) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25954186911) (lf 6556686083450926) (lf 25954186911) (lf 25954186911)) (node (lf 17073763371208) (lf 8389845784776742) (lf 17073763371208) (lf 17073763371208)) (lf 218023)))) (node (node (node (node (lf 75397) (lf 211867) (lf 75397) (lf 75397)) (node (lf 14103629349) (lf 6062590089247768) (lf 14103629349) (lf 14103629349)) (node (lf 8950050334534814) (lf 7472304398303278) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62248108) (lf 16244149356592) (lf 62248108) (lf 62248108))) (node (node (lf 40704651) (lf 17064349200414) (lf 40704651) (lf 40704651)) (node (lf 8468059663) (lf 8738938850148376) (lf 8468059663) (lf 8468059663)) (node (lf 16108059722890) (lf 8740317803096122) (lf 16108059722890) (lf 16108059722890)) (lf 66974455)) (node (node (lf 23794622089) (lf 14182432414774) (lf 23794622089) (lf 23794622089)) (node (lf 8527424074368146) (lf 7472302250819614) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 45591) (lf 16386946554888) (lf 45591) (lf 45591)) (lf 17347441217)) (node (node (lf 15482395) (lf 6063276210278416) (lf 15482395) (lf 15482395)) (node (lf 11056284544029722) (lf 8740315387177000) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 117443) (lf 16245752635412) (lf 117443) (lf 117443)) (lf 219457))) (node (node (node (lf 39129733) (lf 12803737941008) (lf 39129733) (lf 39129733)) (node (lf 14107824649) (lf 6766964731039768) (lf 14107824649) (lf 14107824649)) (node (lf 102083) (lf 8949361647578164) (lf 102083) (lf 102083)) (node (lf 17486886587566) (lf 17623908155442) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 23257750149) (lf 17068646789160) (lf 23257750149) (lf 23257750149)) (node (lf 32128196263) (lf 6555859302240286) (lf 32128196263) (lf 32128196263)) (node (lf 32132931271) (lf 8740319682144328) (lf 32132931271) (lf 32132931271)) (lf 6777679273082794040)) (node (node (lf 13906453) (lf 13770118172736) (lf 13906453) (lf 13906453)) (node (lf 47539877) (lf 6556135522326568) (lf 47539877) (lf 47539877)) (node (lf 111193) (lf 16241723991052) (lf 111193) (lf 111193)) (lf 206095)) (node (node (lf 21381065870) (lf 7470925982226448) (lf 21381065870) (lf 21381065870)) (node (lf 25818654892) (lf 7471479496140844) (lf 25818654892) (lf 25818654892)) (node (lf 61196997) (lf 12116654317604) (lf 61196997) (lf 61196997)) (lf 213327))) (node (node (node (lf 43851399) (lf 12391423174680) (lf 43851399) (lf 43851399)) (node (lf 5372023466279846922) (lf 6415533324393496) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 52792967) (lf 6768205708162102) (lf 52792967) (lf 52792967)) (node (lf 6669628066400871474) (lf 34421669944) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 23526186635) (lf 17477875334188) (lf 23526186635) (lf 23526186635)) (node (lf 12868113) (lf 8948671500015646) (lf 12868113) (lf 12868113)) (node (lf 21274129) (lf 61908536) (lf 21274129) (lf 21274129)) (lf 33355323)) (node (node (lf 14592728181380) (lf 17482447125582) (lf 14592728181380) (lf 14592728181380)) (node (lf 25683644055) (lf 6415947788740648) (lf 25683644055) (lf 25683644055)) (node (lf 65385113) (lf 31712636942) (lf 65385113) (lf 65385113)) (lf 218399)) (node (node (lf 26147) (lf 7260369503938576) (lf 26147) (lf 26147)) (node (lf 8471211567) (lf 8950047768608812) (lf 8471211567) (lf 8471211567)) (node (lf 64868007) (lf 16248978067492) (lf 64868007) (lf 64868007)) (lf 215387))) (node (node (node (lf 22720877189) (lf 11841668929566) (lf 22720877189) (lf 22720877189)) (node (lf 20622297289740) (lf 6556820569615384) (lf 20622297289740) (lf 20622297289740)) (node (lf 28104297097) (lf 8951011183467574) (lf 28104297097) (lf 28104297097)) (node (lf 33484548789) (lf 17623912874052) (lf 33484548789) (lf 33484548789))) (node (node (lf 7259957204161670) (lf 17478143769646) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 13217941772432) (lf 8949221255833630) (lf 13217941772432) (lf 13217941772432)) (node (lf 108179) (lf 6203737748031496) (lf 108179) (lf 108179)) (lf 6886012574026480702)) (node (node (lf 7656975881) (lf 7258445358575632) (lf 7656975881) (lf 7656975881)) (node (lf 16255315481) (lf 7260785042027560) (lf 16255315481) (lf 16255315481)) (node (lf 17209452237978) (lf 6274932737073172) (lf 17209452237978) (lf 17209452237978)) (lf 214325)) (node (node (lf 5299825134215644166) (lf 8949631693648912) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34276212407) (lf 8949223403317294) (lf 34276212407) (lf 34276212407)) (node (lf 17073763356840) (lf 31719977002) (lf 17073763356840) (lf 17073763356840)) (lf 211321)))) (node (node (node (node (lf 75399) (lf 219519) (lf 75399) (lf 75399)) (node (lf 7661178377) (lf 6555171302161432) (lf 7661178377) (lf 7661178377)) (node (lf 98881) (lf 8950597792862254) (lf 98881) (lf 98881)) (node (lf 29152847) (lf 9023165829271600) (lf 29152847) (lf 29152847))) (node (node (lf 44899979) (lf 17475986556446) (lf 44899979) (lf 44899979)) (node (lf 23802500751) (lf 8739488605966360) (lf 23802500751) (lf 23802500751)) (node (lf 44581295172) (lf 7472856570040384) (lf 44581295172) (lf 44581295172)) (lf 64874167)) (node (node (lf 28097979021) (lf 17480967322678) (lf 28097979021) (lf 28097979021)) (node (lf 7664330261) (lf 7472852006637598) (lf 7664330261) (lf 7664330261)) (node (lf 36375) (lf 10189287729164) (lf 36375) (lf 36375)) (lf 66113)) (node (node (lf 49100435) (lf 6555857423192080) (lf 49100435) (lf 49100435)) (node (lf 65896123) (lf 6415536008748076) (lf 65896123) (lf 65896123)) (node (lf 118467) (lf 16386949700628) (lf 118467) (lf 118467)) (lf 211273))) (node (node (node (lf 43326085) (lf 13770105589776) (lf 43326085) (lf 43326085)) (node (lf 31317117577) (lf 8948395816800280) (lf 31317117577) (lf 31317117577)) (node (lf 26513989) (lf 8949636525487156) (lf 26513989) (lf 26513989)) (node (lf 29151825) (lf 16793084132408) (lf 29151825) (lf 29151825))) (node (node (lf 23123270282) (lf 13423696960556) (lf 23123270282) (lf 23123270282)) (node (lf 8385998717799566) (lf 7470652983365662) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132402831) (lf 8951426721556558) (lf 32132402831) (lf 32132402831)) (lf 34559355625)) (node (node (lf 24333593235) (lf 14594751899712) (lf 24333593235) (lf 24333593235)) (node (lf 47532693) (lf 7470929203451944) (lf 47532693) (lf 47532693)) (node (lf 31765065) (lf 16243334609932) (lf 31765065) (lf 31765065)) (lf 213273)) (node (node (lf 13078081645710) (lf 6415532250651664) (lf 13078081645710) (lf 13078081645710)) (node (lf 50423980) (lf 6767929488075820) (lf 50423980) (lf 50423980)) (node (lf 62245541) (lf 16241730282532) (lf 62245541) (lf 62245541)) (lf 211285))) (node (node (node (lf 6977933276680327) (lf 13425302336536) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144153739) (lf 7259958260816920) (lf 25144153739) (lf 25144153739)) (node (lf 102985) (lf 8949636793922614) (lf 102985) (lf 102985)) (node (lf 64874163) (lf 8177093504442430) (lf 64874163) (lf 64874163))) (node (node (lf 27821153927) (lf 12530341407790) (lf 27821153927) (lf 27821153927)) (node (lf 5478632320136138768) (lf 6767377853209630) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 21271057) (lf 16386402865235) (lf 21271057) (lf 21271057)) (lf 65922747)) (node (node (lf 14433815) (lf 17483252431956) (lf 14433815) (lf 14433815)) (node (lf 16929599868054) (lf 7260372725164072) (lf 16929599868054) (lf 16929599868054)) (node (lf 38427) (lf 8389842563551246) (lf 38427) (lf 38427)) (lf 197931)) (node (node (lf 91811) (lf 6556819495873552) (lf 91811) (lf 91811)) (node (lf 17062196783) (lf 8950597524426796) (lf 17062196783) (lf 17062196783)) (node (lf 31773225) (lf 8174891259944998) (lf 31773225) (lf 31773225)) (lf 207763))) (node (node (node (lf 22722978441) (lf 13424498599966) (lf 22722978441) (lf 22722978441)) (node (lf 46488229) (lf 7471614250740760) (lf 46488229) (lf 46488229)) (node (lf 8177645701663940) (lf 7050093540704314) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17075377121460) (lf 9023170124238928) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 74257) (lf 13426114986036) (lf 74257) (lf 74257)) (node (lf 7933291059) (lf 7260508821941278) (lf 7933291059) (lf 7933291059)) (node (lf 11968745254193172) (lf 8174200038640648) (lf 11968745254193172) (lf 11968745254193172)) (lf 34560929471)) (node (node (lf 5047131659050690568) (lf 5921851526102032) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664325145) (lf 7050091124785192) (lf 7664325145) (lf 7664325145)) (node (lf 48671) (lf 9019313780449300) (lf 48671) (lf 48671)) (lf 213303)) (node (node (lf 31052354215) (lf 8738937776406544) (lf 31052354215) (lf 31052354215)) (node (lf 25684700847) (lf 7260510969424942) (lf 25684700847) (lf 25684700847)) (node (lf 28087851) (lf 16386955467818) (lf 28087851) (lf 28087851)) (lf 217465)))) (node (node (node (node (lf 99979) (lf 11222518873104) (lf 99979) (lf 99979)) (node (lf 6587435529) (lf 7469964983286808) (lf 6587435529) (lf 6587435529)) (node (lf 11267803901882416) (lf 8740316192483374) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 29138479) (lf 9023578146135088) (lf 29138479) (lf 29138479))) (node (node (lf 7118946179815563) (lf 11979780283432) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25682075279) (lf 8951007156935704) (lf 25682075279) (lf 25682075279)) (node (lf 44581292044) (lf 8739906291539008) (lf 44581292044) (lf 44581292044)) (lf 8953906156129462)) (node (node (lf 14317311564940) (lf 14182433463354) (lf 14317311564940) (lf 14317311564940)) (node (lf 15717393941) (lf 8739901728136222) (lf 15717393941) (lf 15717393941)) (node (lf 126681) (lf 16239844935692) (lf 126681) (lf 126681)) (lf 67501761)) (node (node (lf 13837) (lf 8948394743058448) (lf 13837) (lf 13837)) (node (lf 25684694683) (lf 7259960945171500) (lf 25684694683) (lf 25684694683)) (node (lf 120483) (lf 9023574388038676) (lf 120483) (lf 120483)) (lf 218441))) (node (node (node (lf 51726981) (lf 17064345530384) (lf 51726981) (lf 51726981)) (node (lf 15965644998792) (lf 6556133374842904) (lf 15965644998792) (lf 15965644998792)) (node (lf 15696547384002) (lf 8738942608244788) (lf 15696547384002) (lf 15696547384002)) (node (lf 33870385) (lf 15970863194168) (lf 33870385) (lf 33870385))) (node (node (lf 6316368399) (lf 13217267744812) (lf 6316368399) (lf 6316368399)) (node (lf 6589012497) (lf 6345027946043422) (lf 6589012497) (lf 6589012497)) (node (lf 16383207115918) (lf 31712126476) (lf 16383207115918) (lf 16383207115918)) (lf 17625670871256)) (node (node (lf 28628560517) (lf 17480969944128) (lf 28628560517) (lf 28628560517)) (node (lf 16791892478100) (lf 6415535471877160) (lf 16791892478100) (lf 16791892478100)) (node (lf 56994505) (lf 16248971776012) (lf 56994505) (lf 56994505)) (lf 212253)) (node (node (lf 8139281) (lf 7259957187075088) (lf 8139281) (lf 8139281)) (node (lf 8740697631) (lf 8949360573836332) (lf 8740697631) (lf 8740697631)) (node (lf 8601235784829092) (lf 15964957601828) (lf 8601235784829092) (lf 8601235784829092)) (lf 218453))) (node (node (node (lf 9808654857) (lf 14182424550424) (lf 9808654857) (lf 9808654857)) (node (lf 8245123388097674) (lf 6415945641256984) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5911824443228325896) (lf 8738942876680246) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31779413) (lf 9023167708319806) (lf 31779413) (lf 31779413))) (node (node (lf 23529856651) (lf 13767291998254) (lf 23529856651) (lf 23529856651)) (node (lf 25950510761) (lf 8948808938970142) (lf 25950510761) (lf 25950510761)) (node (lf 54891153) (lf 5005819820644360) (lf 54891153) (lf 54891153)) (lf 51036353652)) (node (node (lf 48050839) (lf 5921439209238544) (lf 48050839) (lf 48050839)) (node (lf 7664855593) (lf 6556822717099048) (lf 7664855593) (lf 7664855593)) (node (lf 113355) (lf 6274108103346196) (lf 113355) (lf 113355)) (lf 208171)) (node (node (lf 24337795717) (lf 7471613176998928) (lf 24337795717) (lf 24337795717)) (node (lf 17062194719) (lf 8740315924047916) (lf 17062194719) (lf 17062194719)) (node (lf 33481412265) (lf 31718928422) (lf 33481412265) (lf 33481412265)) (lf 211313))) (node (node (node (lf 7047339141565572) (lf 13215362729502) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62216869) (lf 7049676660438040) (lf 62216869) (lf 62216869)) (node (lf 8177645701663880) (lf 8950049647657018) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 126583) (lf 16386971720808) (lf 126583) (lf 126583))) (node (node (lf 12853775) (lf 17068649934900) (lf 12853775) (lf 12853775)) (node (lf 24609384083) (lf 6768202486936606) (lf 24609384083) (lf 24609384083)) (node (lf 7755433910044820) (lf 15961199505416) (lf 7755433910044820) (lf 7755433910044820)) (lf 17626477223102)) (node (node (lf 14863981684872) (lf 6414432739015696) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413673) (lf 8950047231737896) (lf 16257413673) (lf 16257413673)) (node (lf 57782480) (lf 9019451219403796) (lf 57782480) (lf 57782480)) (lf 210235)) (node (node (lf 8104935923207842) (lf 8950593766330384) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 34275686063) (lf 6768204634420270) (lf 34275686063) (lf 34275686063)) (node (lf 62248619) (lf 16241733428272) (lf 62248619) (lf 62248619)) (lf 211325))))) (node (node (node (node (node (lf 4650039322884967428) (lf 219517) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436581) (lf 8951418400057360) (lf 6587436581) (lf 6587436581)) (node (lf 34275679903) (lf 8949635720180782) (lf 34275679903) (lf 34275679903)) (node (lf 61707947) (lf 17615841947696) (lf 61707947) (lf 61707947))) (node (node (lf 11279883) (lf 14182426123294) (lf 11279883) (lf 11279883)) (node (lf 14911036971) (lf 7050088977301528) (lf 14911036971) (lf 14911036971)) (node (lf 38411) (lf 7473268081597498) (lf 38411) (lf 38411)) (node (lf 33353331) (lf 17624191795310) (lf 33353331) (lf 33353331))) (node (node (lf 19499129481) (lf 13218609922102) (lf 19499129481) (lf 19499129481)) (node (lf 6556824359486610) (lf 8949633572697118) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 48729) (lf 16245749489672) (lf 48729) (lf 48729)) (lf 66175)) (node (node (lf 79387) (lf 7469963909544976) (lf 79387) (lf 79387)) (node (lf 8471209515) (lf 7473265665678376) (lf 8471209515) (lf 8471209515)) (node (lf 118501) (lf 8598063384919060) (lf 118501) (lf 118501)) (lf 213313))) (node (node (node (lf 9703941) (lf 12391421077520) (lf 9703941) (lf 9703941)) (node (lf 7663276553) (lf 6344752262828056) (lf 7663276553) (lf 7663276553)) (node (lf 34410429616) (lf 7049405540625460) (lf 34410429616) (lf 34410429616)) (node (lf 34288291503) (lf 16243344571442) (lf 34288291503) (lf 34288291503))) (node (node (lf 6661) (lf 14591120418856) (lf 6661) (lf 6661)) (node (lf 32123999911) (lf 6133646834028574) (lf 32123999911) (lf 32123999911)) (node (lf 6020685853485732878) (lf 7473269960645704) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 6777925770117435480)) (node (node (lf 47000211) (lf 17479754382394) (lf 47000211) (lf 47000211)) (node (lf 10844765592773668) (lf 6133923054114856) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 102039) (lf 12113433092108) (lf 102039) (lf 102039)) (lf 218023)) (node (node (lf 5155429569463331854) (lf 6767238535206928) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 49113773) (lf 6556685815015468) (lf 49113773) (lf 49113773)) (node (lf 26511909) (lf 16240656536612) (lf 26511909) (lf 26511909)) (lf 218445))) (node (node (node (lf 43848327) (lf 13421544225816) (lf 43848327) (lf 43848327)) (node (lf 7931188747) (lf 8737564460603416) (lf 7931188747) (lf 7931188747)) (node (lf 20746823) (lf 8951010915032116) (lf 20746823) (lf 20746823)) (node (lf 25305976184880) (lf 17623358165048) (lf 25305976184880) (lf 25305976184880))) (node (node (lf 10615537167) (lf 14182429793324) (lf 10615537167) (lf 10615537167)) (node (lf 12869137) (lf 7259821627168798) (lf 12869137) (lf 12869137)) (node (lf 21274129) (lf 31721563696) (lf 21274129) (lf 21274129)) (lf 65147)) (node (node (lf 14592728181394) (lf 17481641819208) (lf 14592728181394) (lf 14592728181394)) (node (lf 5588619561984091158) (lf 7471066642406440) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111257) (lf 8385307078052878) (lf 111257) (lf 111257)) (lf 210207)) (node (node (lf 18979) (lf 6556682056919056) (lf 18979) (lf 18979)) (node (lf 8740691487) (lf 7261197895761964) (lf 8740691487) (lf 8740691487)) (node (lf 61197991) (lf 8386959298296868) (lf 61197991) (lf 61197991)) (lf 218455))) (node (node (node (lf 27017941639) (lf 17476664491032) (lf 27017941639) (lf 27017941639)) (node (lf 6588487181) (lf 7471476811786264) (lf 6588487181) (lf 6588487181)) (node (lf 28104298121) (lf 8950598866604086) (lf 28104298121) (lf 28104298121)) (node (lf 33484564149) (lf 9023168513626180) (lf 33484564149) (lf 33484564149))) (node (node (lf 27829018247) (lf 14594747181102) (lf 27829018247) (lf 27829018247)) (node (lf 25950509713) (lf 7260371382986782) (lf 25950509713) (lf 25950509713)) (node (lf 109267) (lf 16237696395272) (lf 109267) (lf 109267)) (lf 130687)) (node (node (lf 48049799) (lf 6554757911556112) (lf 48049799) (lf 48049799)) (node (lf 16257413687) (lf 8949360036965416) (lf 16257413687) (lf 16257413687)) (node (lf 128715) (lf 16240652342292) (lf 128715) (lf 128715)) (lf 201009)) (node (node (lf 8034429470852228) (lf 7260781820802064) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34276212411) (lf 7260373530470446) (lf 34276212411) (lf 34276212411)) (node (lf 17073763371176) (lf 9023164487094310) (lf 17073763371176) (lf 17073763371176)) (lf 219505)))) (node (node (node (node (lf 83589) (lf 213375) (lf 83589) (lf 83589)) (node (lf 7663276583) (lf 6132958833949720) (lf 7663276583) (lf 7663276583)) (node (lf 8950050334530718) (lf 8738941802938414) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 31871060140) (lf 16245759975472) (lf 31871060140) (lf 31871060140))) (node (node (lf 44898955) (lf 17068644167710) (lf 44898955) (lf 44898955)) (node (lf 14914706987) (lf 8950045084254232) (lf 14914706987) (lf 14914706987)) (node (lf 21272133) (lf 8951424037201978) (lf 21272133) (lf 21272133)) (lf 65400551)) (node (node (lf 28089589385) (lf 14592999467062) (lf 28089589385) (lf 28089589385)) (node (lf 8527424342803602) (lf 8738939655454750) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 42567) (lf 17623897145352) (lf 42567) (lf 42567)) (lf 33881665)) (node (node (lf 41760403) (lf 6133644954980368) (lf 41760403) (lf 41760403)) (node (lf 50165427) (lf 8951421621282856) (lf 50165427) (lf 50165427)) (node (lf 117411) (lf 8388194101403668) (lf 117411) (lf 117411)) (lf 220481))) (node (node (node (lf 43324037) (lf 13425300239376) (lf 43324037) (lf 43324037)) (node (lf 31317118629) (lf 7048439709847576) (lf 31317118629) (lf 31317118629)) (node (lf 104131) (lf 6768205439726644) (lf 104131) (lf 104131)) (node (lf 16455422287022) (lf 15968447265848) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 11839114384516) (lf 17477338463272) (lf 11839114384516) (lf 11839114384516)) (node (lf 32123997839) (lf 6766965536346142) (lf 32123997839) (lf 32123997839)) (node (lf 28105870991) (lf 8951425916250184) (lf 28105870991) (lf 28105870991)) (lf 6777925770114281528)) (node (node (lf 22295061) (lf 14182024780864) (lf 22295061) (lf 22295061)) (node (lf 47539861) (lf 6767241756432424) (lf 47539861) (lf 47539861)) (node (lf 23374409) (lf 13075507343372) (lf 23374409) (lf 23374409)) (lf 213265)) (node (node (lf 25543128214) (lf 8737563386861584) (lf 25543128214) (lf 25543128214)) (node (lf 50427060) (lf 8738116900775980) (lf 50427060) (lf 50427060)) (node (lf 61196965) (lf 8174890991509540) (lf 61196965) (lf 61196965)) (lf 215375))) (node (node (node (lf 52240007) (lf 13424497027096) (lf 52240007) (lf 52240007)) (node (lf 5372024291182003210) (lf 6556270813797400) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60661447) (lf 7260786921075766) (lf 60661447) (lf 60661447)) (node (lf 64875251) (lf 16799526607928) (lf 64875251) (lf 64875251))) (node (node (lf 27821153931) (lf 17480964701228) (lf 27821153931) (lf 27821153931)) (node (lf 17064489) (lf 6345165384997918) (lf 17064489) (lf 17064489)) (node (lf 41545) (lf 61974072) (lf 41545) (lf 41545)) (lf 66975475)) (node (node (lf 77335) (lf 17070935568468) (lf 77335) (lf 77335)) (node (lf 13081309170838) (lf 6556685278144552) (lf 13081309170838) (lf 13081309170838)) (node (lf 42571) (lf 16374323245070) (lf 42571) (lf 42571)) (lf 198949)) (node (node (lf 84643) (lf 7471475738044432) (lf 84643) (lf 84643)) (node (lf 8471211551) (lf 7261747651579948) (lf 8471211551) (lf 8471211551)) (node (lf 60657319) (lf 16799270758436) (lf 60657319) (lf 60657319)) (lf 217435))) (node (node (node (lf 27015844485) (lf 13423424854046) (lf 27015844485) (lf 27015844485)) (node (lf 20622297286668) (lf 6767926803721240) (lf 20622297286668) (lf 20622297286668)) (node (lf 31325522569) (lf 8740317266225206) (lf 31325522569) (lf 31325522569)) (node (lf 32943483573) (lf 16248989601872) (lf 32943483573) (lf 32943483573))) (node (node (lf 7259959083474570) (lf 17480965225518) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 13217941770384) (lf 6556821374921758) (lf 13217941770384) (lf 13217941770384)) (node (lf 109141) (lf 8174062599686152) (lf 109141) (lf 109141)) (lf 6886012573489609790)) (node (node (lf 6564361) (lf 7469551592681488) (lf 6564361) (lf 6564361)) (node (lf 8739121705) (lf 7471891276133416) (lf 8739121705) (lf 8739121705)) (node (lf 113365) (lf 12114506833940) (lf 113365) (lf 113365)) (lf 219445)) (node (node (lf 24607806119) (lf 7050087903559696) (lf 24607806119) (lf 24607806119)) (node (lf 25954180767) (lf 6556823522405422) (lf 25954180767) (lf 25954180767)) (node (lf 17073762832552) (lf 17615036641322) (lf 17073762832552) (lf 17073762832552)) (lf 213369)))) (node (node (node (node (lf 83591) (lf 221567) (lf 83591) (lf 83591)) (node (lf 14107824679) (lf 6766277536267288) (lf 14107824679) (lf 14107824679)) (node (lf 17071673) (lf 7473266470984750) (lf 17071673) (lf 17071673)) (node (lf 29150799) (lf 16386957040688) (lf 29150799) (lf 29150799))) (node (node (lf 53288587) (lf 17480961031198) (lf 53288587) (lf 53288587)) (node (lf 32124526251) (lf 8950594840072216) (lf 32124526251) (lf 32124526251)) (node (lf 22825623128076) (lf 8739493974675520) (lf 22825623128076) (lf 22825623128076)) (lf 66973415)) (node (node (lf 28097979017) (lf 13219146793018) (lf 28097979017) (lf 28097979017)) (node (lf 15718443571) (lf 8739489411272734) (lf 15718443571) (lf 15718443571)) (node (lf 60951) (lf 16237697443852) (lf 60951) (lf 60951)) (lf 33878593)) (node (node (lf 49100427) (lf 6766963657297936) (lf 49100427) (lf 49100427)) (node (lf 49112747) (lf 6556273498151980) (lf 49112747) (lf 49112747)) (node (lf 118435) (lf 16799266564116) (lf 118435) (lf 118435)) (lf 213321))) (node (node (node (lf 51714693) (lf 14182422453264) (lf 51714693) (lf 51714693)) (node (lf 31319216777) (lf 6133920906631192) (lf 31319216777) (lf 31319216777)) (node (lf 5840189336398889988) (lf 7050092735397940) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151793) (lf 17617720998968) (lf 29151793) (lf 29151793))) (node (node (lf 23122482308) (lf 12530072972332) (lf 23122482308) (lf 23122482308)) (node (lf 8386960926004366) (lf 8737290388000798) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 16383207118022) (lf 8953900622737486) (lf 16383207118022) (lf 16383207118022)) (lf 33484559065)) (node (node (lf 28628560531) (lf 17068242825280) (lf 28628560531) (lf 28628560531)) (node (lf 64318117) (lf 8737566608087080) (lf 64318117) (lf 64318117)) (node (lf 23368217) (lf 16244139919372) (lf 23368217) (lf 23368217)) (lf 217369)) (node (node (lf 15897) (lf 6556269740055568) (lf 15897) (lf 15897)) (node (lf 97855) (lf 7049404466883628) (lf 97855) (lf 97855)) (node (lf 64342725) (lf 8597240898675748) (lf 64342725) (lf 64342725)) (lf 212309))) (node (node (node (lf 70153) (lf 13216056901656) (lf 70153) (lf 70153)) (node (lf 31590276779) (lf 7471064494922776) (lf 31590276779) (lf 31590276779)) (node (lf 14112034313) (lf 7050093003833398) (lf 14112034313) (lf 14112034313)) (node (lf 8813030826419378) (lf 16245763645502) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 23529857679) (lf 12805219316782) (lf 23529857679) (lf 23529857679)) (node (lf 23802501801) (lf 7048852832017438) (lf 23802501801) (lf 23802501801)) (node (lf 54894281) (lf 17623358165075) (lf 54894281) (lf 54894281)) (lf 65918651)) (node (node (lf 40185491) (lf 17488075881592) (lf 40185491) (lf 40185491)) (node (lf 16930540702870) (lf 7471478959269928) (lf 16930540702870) (lf 16930540702870)) (node (lf 63003) (lf 16386948127758) (lf 63003) (lf 63003)) (lf 199979)) (node (node (lf 84517) (lf 6767925729979408) (lf 84517) (lf 84517)) (node (lf 17062196767) (lf 7473266202549292) (lf 17062196767) (lf 17062196767)) (node (lf 27562537) (lf 16241462370342) (lf 27562537) (lf 27562537)) (lf 220075))) (node (node (node (lf 27017945737) (lf 12528863702046) (lf 27017945737) (lf 27017945737)) (node (lf 46488205) (lf 8738251655375896) (lf 46488205) (lf 46488205)) (node (lf 7614145052117128) (lf 7261199774810170) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8742593090398388) (lf 16386965429328) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 4464141) (lf 14182431890484) (lf 4464141) (lf 4464141)) (node (lf 15449483827) (lf 7471615056047134) (lf 15449483827) (lf 15449483827)) (node (lf 11970669802988564) (lf 12112896221192) (lf 11970669802988564) (lf 11970669802988564)) (lf 34560925375)) (node (node (lf 20574972553) (lf 6062589015505936) (lf 20574972553) (lf 20574972553)) (node (lf 16255314473) (lf 7261197358891048) (lf 16255314473) (lf 16255314473)) (node (lf 67484369) (lf 12251945788436) (lf 67484369) (lf 67484369)) (lf 214327)) (node (node (lf 24607805063) (lf 8950044010512400) (lf 24607805063) (lf 24607805063)) (node (lf 25684700831) (lf 7471617203530798) (lf 25684700831) (lf 25684700831)) (node (lf 62773995) (lf 16799272331306) (lf 62773995) (lf 62773995)) (lf 219513)))) (node (node (node (node (lf 83603) (lf 13421542128656) (lf 83603) (lf 83603)) (node (lf 14105727525) (lf 8736602387921944) (lf 14105727525) (lf 14105727525)) (node (lf 50691761) (lf 8951422426589230) (lf 50691761) (lf 50691761)) (node (lf 17074789935) (lf 13080607617074) (lf 17074789935) (lf 17074789935))) (node (node (lf 72205) (lf 12392097146920) (lf 72205) (lf 72205)) (node (lf 32128197295) (lf 8740313239693336) (lf 32128197295) (lf 32128197295)) (node (lf 106063) (lf 8951012525644864) (lf 106063) (lf 106063)) (lf 127609)) (node (node (lf 14317311564936) (lf 14593536337978) (lf 14317311564936) (lf 14317311564936)) (node (lf 7664323093) (lf 8951007962242078) (lf 7664323093) (lf 7664323093)) (node (lf 111255) (lf 6203875723856908) (lf 111255) (lf 111255)) (lf 67498689)) (node (node (lf 10765) (lf 6133919832889360) (lf 10765) (lf 10765)) (node (lf 33738815147) (lf 7471067179277356) (lf 33738815147) (lf 33738815147)) (node (lf 124611) (lf 9023986704902164) (lf 124611) (lf 124611)) (lf 211277))) (node (node (node (lf 6907426824589445) (lf 17068640497680) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 15966585310344) (lf 6767239608948760) (lf 15966585310344) (lf 15966585310344)) (node (lf 14595424355460) (lf 8950048842350644) (lf 14595424355460) (lf 14595424355460)) (node (lf 27566641) (lf 31729950776) (lf 27566641) (lf 27566641))) (node (node (lf 10611335695) (lf 13217242578988) (lf 10611335695) (lf 10611335695)) (node (lf 12869165) (lf 6415396690745374) (lf 12869165) (lf 12869165)) (node (lf 16383071587470) (lf 31730767884) (lf 16383071587470) (lf 16383071587470)) (lf 17144231350488)) (node (node (lf 28635902613) (lf 14183106911304) (lf 28635902613) (lf 28635902613)) (node (lf 93751) (lf 6556272961281064) (lf 93751) (lf 93751)) (node (lf 65385173) (lf 16386947603468) (lf 65385173) (lf 65385173)) (lf 215325)) (node (node (lf 12817) (lf 7471063421180944) (lf 12817) (lf 12817)) (node (lf 17062723131) (lf 7049679344792620) (lf 17062723131) (lf 17062723131)) (node (lf 27577895) (lf 31718404132) (lf 27577895) (lf 27577895)) (lf 221525))) (node (node (node (lf 4758337232222555140) (lf 14590446446616) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8245948021818506) (lf 6556683130660888) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877872648) (lf 8950049110786102) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31779381) (lf 16386960710718) (lf 31779381) (lf 31779381))) (node (node (lf 27824823947) (lf 13770113454126) (lf 27824823947) (lf 27824823947)) (node (lf 23802499729) (lf 6415946446563358) (lf 23802499729) (lf 23802499729)) (node (lf 28105609360) (lf 6202088480577544) (lf 28105609360) (lf 28105609360)) (lf 51036353652)) (node (node (lf 41758355) (lf 6062176698642448) (lf 41758355) (lf 41758355)) (node (lf 7664855577) (lf 6767928951204904) (lf 7664855577) (lf 7664855577)) (node (lf 128733) (lf 11289873106964) (lf 128733) (lf 128733)) (lf 211245)) (node (node (lf 6345029317903492) (lf 8738250581634064) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17062190623) (lf 8951422158153772) (lf 17062190623) (lf 17062190623)) (node (lf 33481411241) (lf 16243341425702) (lf 33481411241) (lf 33481411241)) (lf 213361))) (node (node (node (lf 7048438653193348) (lf 13216058474526) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62216845) (lf 7260782894543896) (lf 62216845) (lf 62216845)) (node (lf 8177645701662856) (lf 7261749530628154) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31780467) (lf 16799288584296) (lf 31780467) (lf 31780467))) (node (node (lf 4463113) (lf 17478949076020) (lf 4463113) (lf 4463113)) (node (lf 32662973107) (lf 7049677465744414) (lf 32662973107) (lf 32662973107)) (node (lf 8600134121530516) (lf 31711064072) (lf 8600134121530516) (lf 8600134121530516)) (lf 17626476174526)) (node (node (lf 29031214228) (lf 6555170228419600) (lf 29031214228) (lf 29031214228)) (node (lf 16257413657) (lf 7261747114709032) (lf 16257413657) (lf 16257413657)) (node (lf 67221720) (lf 13076581085204) (lf 67221720) (lf 67221720)) (lf 212283)) (node (node (lf 8104385361822854) (lf 7473262444452880) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34275686047) (lf 7049679613228078) (lf 34275686047) (lf 34275686047)) (node (lf 65920747) (lf 13080339181616) (lf 65920747) (lf 65920747)) (lf 212349))))) (node (node (node (node (node (lf 69253) (lf 221565) (lf 69253) (lf 69253)) (node (lf 7661178405) (lf 8953892301238288) (lf 7661178405) (lf 7661178405)) (node (lf 6768549873409182) (lf 7050091930091566) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 62248164) (lf 16243344047152) (lf 62248164) (lf 62248164))) (node (node (lf 19682827) (lf 14590448019486) (lf 19682827) (lf 19682827)) (node (lf 14911036967) (lf 7261195211407384) (lf 14911036967) (lf 14911036967)) (node (lf 61710027) (lf 8739905486232634) (lf 61710027) (lf 61710027)) (node (lf 33353271) (lf 17624997101684) (lf 33353271) (lf 33353271))) (node (node (lf 23794622093) (lf 13426115510326) (lf 23794622093) (lf 23794622093)) (node (lf 8527424343074466) (lf 7050089782607902) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 45639) (lf 16248970727432) (lf 45639) (lf 45639)) (lf 33881665)) (node (node (lf 15899) (lf 8736601314180112) (lf 15899) (lf 15899)) (node (lf 11056284949046298) (lf 8739903070313512) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 120549) (lf 9020275853130772) (lf 120549) (lf 120549)) (lf 215361))) (node (node (node (lf 18106885) (lf 12528860032016) (lf 18106885) (lf 18106885)) (node (lf 14107828777) (lf 6415121007530008) (lf 14107828777) (lf 14107828777)) (node (lf 35395) (lf 7260511774731316) (lf 35395) (lf 35395)) (node (lf 34288279215) (lf 8386961177345074) (lf 34288279215) (lf 34288279215))) (node (node (lf 23053) (lf 14594745608232) (lf 23053) (lf 23053)) (node (lf 25681548943) (lf 6344753068134430) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485730830) (lf 8739907365280840) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 6777925770117435448)) (node (node (lf 7400970914441363) (lf 17480968371258) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10844765592773652) (lf 6345029288220712) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 126615) (lf 16241455554572) (lf 126615) (lf 126615)) (lf 220075)) (node (node (lf 25677346447) (lf 7048713514014736) (lf 25677346447) (lf 25677346447)) (node (lf 50686637) (lf 6767792049121324) (lf 50686637) (lf 50686637)) (node (lf 62247653) (lf 9018903611069476) (lf 62247653) (lf 62247653)) (lf 221517))) (node (node (node (lf 52236935) (lf 11979106311192) (lf 52236935) (lf 52236935)) (node (lf 14376787499) (lf 8948670694709272) (lf 14376787499) (lf 14376787499)) (node (lf 54366919) (lf 8951423231895604) (lf 54366919) (lf 54366919)) (node (lf 12956659812966448) (lf 32005741624) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 4866635141830415366) (lf 17065558470700) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 12868137) (lf 7470927861274654) (lf 12868137) (lf 12868137)) (node (lf 21274185) (lf 28369779768) (lf 21274185) (lf 21274185)) (lf 63083)) (node (node (lf 7471476828873860) (lf 14596229081166) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5588619149531696150) (lf 8737704047041576) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 65385161) (lf 16241456078862) (lf 65385161) (lf 65385161)) (lf 213279)) (node (node (lf 20003) (lf 6767788291024912) (lf 20003) (lf 20003)) (node (lf 17062723119) (lf 7472304129867820) (lf 17062723119) (lf 17062723119)) (node (lf 62770887) (lf 8598065532402724) (lf 62770887) (lf 62770887)) (lf 210267))) (node (node (node (lf 27022135943) (lf 17480959458328) (lf 27022135943) (lf 27022135943)) (node (lf 6051088909) (lf 8738114216421400) (lf 6051088909) (lf 6051088909)) (node (lf 31325523593) (lf 7473267544726582) (lf 31325523593) (lf 31325523593)) (node (lf 33484557013) (lf 16386962283588) (lf 33484557013) (lf 33484557013))) (node (node (lf 27829026447) (lf 17065826906158) (lf 27829026447) (lf 27829026447)) (node (lf 25950507665) (lf 7471477617092638) (lf 25950507665) (lf 25950507665)) (node (lf 108227) (lf 8595175556261896) (lf 108227) (lf 108227)) (lf 6886012574028586078)) (node (node (lf 6414433838244998) (lf 6765864145661968) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664849433) (lf 6768203829113896) (lf 7664849433) (lf 7664849433)) (node (lf 104091) (lf 8596688995374100) (lf 104091) (lf 104091)) (lf 208177)) (node (node (lf 85543) (lf 7471888054907920) (lf 85543) (lf 85543)) (node (lf 25954184879) (lf 7471479764576302) (lf 25954184879) (lf 25954184879)) (node (lf 16042568028328) (lf 16386954419238) (lf 16042568028328) (lf 16042568028328)) (lf 210291)))) (node (node (node (node (lf 99973) (lf 215423) (lf 99973) (lf 99973)) (node (lf 6587436553) (lf 6344065068055576) (lf 6587436553) (lf 6587436553)) (node (lf 8950050333482142) (lf 8950048037044270) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62245036) (lf 16248981213232) (lf 62245036) (lf 62245036))) (node (node (lf 53287563) (lf 17475986540062) (lf 53287563) (lf 53287563)) (node (lf 14910510607) (lf 7261744967225368) (lf 14910510607) (lf 14910510607)) (node (lf 19696141) (lf 8953897938382906) (lf 19696141) (lf 19696141)) (lf 65400503)) (node (node (lf 28097979023) (lf 14594749278262) (lf 28097979023) (lf 28097979023)) (node (lf 92725) (lf 8950045889560606) (lf 92725) (lf 92725)) (node (lf 61011) (lf 6202226456402956) (lf 61011) (lf 61011)) (lf 66169)) (node (node (lf 41760395) (lf 6344751189086224) (lf 41760395) (lf 41760395)) (node (lf 50165419) (lf 8953895522463784) (lf 50165419) (lf 50165419)) (node (lf 120551) (lf 16248973873172) (lf 120551) (lf 120551)) (lf 222127))) (node (node (node (lf 51712645) (lf 13216054804496) (lf 51712645) (lf 51712645)) (node (lf 31319216807) (lf 7470652178059288) (lf 31319216807) (lf 31319216807)) (node (lf 100933) (lf 7471892886746164) (lf 100933) (lf 100933)) (node (lf 17486886575278) (lf 31725222968) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 19364385924) (lf 17480963652648) (lf 19364385924) (lf 19364385924)) (node (lf 6697148857535630) (lf 7048440515153950) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 32132931215) (lf 8953899817431112) (lf 32132931215) (lf 32132931215)) (lf 6777925769845846072)) (node (node (lf 11422413333) (lf 14182435036224) (lf 11422413333) (lf 11422413333)) (node (lf 64318131) (lf 7048716735240232) (lf 64318131) (lf 64318131)) (node (lf 31765077) (lf 31712112652) (lf 31765077) (lf 31765077)) (lf 218385)) (node (node (lf 25543128206) (lf 8948669620967440) (lf 25543128206) (lf 25543128206)) (node (lf 50427052) (lf 8949223134881836) (lf 50427052) (lf 50427052)) (node (lf 64346853) (lf 16241461846052) (lf 64346853) (lf 64346853)) (lf 216399))) (node (node (node (lf 43855495) (lf 12528862129176) (lf 43855495) (lf 43855495)) (node (lf 25144679083) (lf 6767377047903256) (lf 25144679083) (lf 25144679083)) (node (lf 54365831) (lf 7471893155181622) (lf 54365831) (lf 54365831)) (node (lf 65923827) (lf 17624968783928) (lf 65923827) (lf 65923827))) (node (node (lf 21378702983) (lf 12392902453294) (lf 21378702983) (lf 21378702983)) (node (lf 12866065) (lf 6415534129699870) (lf 12866065) (lf 12866065)) (node (lf 21271057) (lf 15968447276606) (lf 21271057) (lf 21271057)) (lf 66975467)) (node (node (lf 8139287) (lf 17483234322467) (lf 8139287) (lf 8139287)) (node (lf 16930540709030) (lf 6767791512250408) (lf 16930540709030) (lf 16930540709030)) (node (lf 63059) (lf 8386956345506830) (lf 63059) (lf 63059)) (lf 208165)) (node (node (lf 85667) (lf 8738113142679568) (lf 85667) (lf 85667)) (node (lf 17062196791) (lf 7472853885685804) (lf 17062196791) (lf 17062196791)) (node (lf 119401) (lf 17623904485412) (lf 119401) (lf 119401)) (lf 218459))) (node (node (node (lf 22722974341) (lf 13423693290526) (lf 22722974341) (lf 22722974341)) (node (lf 46488235) (lf 7049401782529048) (lf 46488235) (lf 46488235)) (node (lf 31329723081) (lf 8951423500331062) (lf 31329723081) (lf 31329723081)) (node (lf 17075377129684) (lf 8389851421921360) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7259959083474566) (lf 13425309676596) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 13217941246096) (lf 6767927609027614) (lf 13217941246096) (lf 13217941246096)) (node (lf 15725791765) (lf 6203875186985992) (lf 15725791765) (lf 15725791765)) (lf 6885977045520137278)) (node (node (lf 14955029) (lf 8736188997316624) (lf 14955029) (lf 14955029)) (node (lf 8739121689) (lf 8738528680768552) (lf 8739121689) (lf 8739121689)) (node (lf 48719) (lf 16241457651732) (lf 48719) (lf 48719)) (lf 220469)) (node (node (lf 23532490375) (lf 7261194137665552) (lf 23532490375) (lf 23532490375)) (node (lf 34276212399) (lf 6767929756511278) (lf 34276212399) (lf 34276212399)) (node (lf 29152811) (lf 16243342474282) (lf 29152811) (lf 29152811)) (lf 214393)))) (node (node (node (node (lf 99975) (lf 11221713563664) (lf 99975) (lf 99975)) (node (lf 14103629321) (lf 7047752515075096) (lf 14103629321) (lf 14103629321)) (node (lf 17071665) (lf 8739903875619886) (lf 17071665) (lf 17071665)) (node (lf 33349199) (lf 16799273904176) (lf 33349199) (lf 33349199))) (node (node (lf 44906123) (lf 11842341328936) (lf 44906123) (lf 44906123)) (node (lf 23802498703) (lf 7473263518194712) (lf 23802498703) (lf 23802498703)) (node (lf 44581295116) (lf 8950600208781376) (lf 44581295116) (lf 44581295116)) (lf 66973367)) (node (node (lf 12114126772360) (lf 13426116558906) (lf 12114126772360) (lf 12114126772360)) (node (lf 7126927893) (lf 8950595645378590) (lf 7126927893) (lf 7126927893)) (node (lf 6165082517612825622) (lf 8384069859026956) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 67501817)) (node (node (lf 12803069781130) (lf 7470651104317456) (lf 12803069781130) (lf 12803069781130)) (node (lf 49108635) (lf 6767379732257836) (lf 49108635) (lf 49108635)) (node (lf 124651) (lf 17623900291092) (lf 124651) (lf 124651)) (lf 214345))) (node (node (node (lf 43330181) (lf 14590444349456) (lf 43330181) (lf 43330181)) (node (lf 12117354301576) (lf 6345027140737048) (lf 12117354301576) (lf 12117354301576)) (node (lf 28641168005) (lf 7261198969503796) (lf 28641168005) (lf 28641168005)) (node (lf 33873457) (lf 31726798904) (lf 33873457) (lf 33873457))) (node (node (lf 23123270276) (lf 13424770706476) (lf 23123270276) (lf 23123270276)) (node (lf 8386960926002318) (lf 8948396622106654) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 14321487285390) (lf 8953901428043860) (lf 14321487285390) (lf 14321487285390)) (lf 9024343486091480)) (node (node (lf 28635900563) (lf 17068653080640) (lf 28635900563) (lf 28635900563)) (node (lf 64318101) (lf 8948672842192936) (lf 64318101) (lf 64318101)) (node (lf 31765017) (lf 9020687096252428) (lf 31765017) (lf 31765017)) (lf 218393)) (node (node (lf 15889) (lf 6767375974161424) (lf 15889) (lf 15889)) (node (lf 8740697655) (lf 7471616935095340) (lf 8740697655) (lf 8740697655)) (node (lf 64342693) (lf 9019453366887460) (lf 64342693) (lf 64342693)) (lf 214357))) (node (node (node (lf 5509489161) (lf 13426107645976) (lf 5509489161) (lf 5509489161)) (node (lf 6556273527833738) (lf 8737701899557912) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 7261199237939254) (lf 14112033289) (lf 14112033289)) (node (lf 125557) (lf 16248984883262) (lf 125557) (lf 125557))) (node (node (lf 27824824975) (lf 13425308103726) (lf 27824824975) (lf 27824824975)) (node (lf 25950510765) (lf 7471065300229150) (lf 25950510765) (lf 25950510765)) (node (lf 28105872017) (lf 34421669971) (lf 28105872017) (lf 28105872017)) (lf 17488499299514)) (node (node (lf 41759383) (lf 17488084270200) (lf 41759383) (lf 41759383)) (node (lf 8668436843023510) (lf 8738116363905064) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 12182189156897818) (lf 16799264991246) (lf 12182189156897818) (lf 12182189156897818)) (lf 203051)) (node (node (lf 5263725831013024772) (lf 7049400708787216) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8470158879) (lf 8739903607184428) (lf 8470158879) (lf 8470158879)) (node (lf 16267907625) (lf 13078997004326) (lf 16267907625) (lf 16267907625)) (lf 207203))) (node (node (node (lf 27022140041) (lf 13424767036446) (lf 27022140041) (lf 27022140041)) (node (lf 62218925) (lf 8949357889481752) (lf 62218925) (lf 62218925)) (node (lf 8177095005538440) (lf 7472306008916026) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16868812368052) (lf 16799282292816) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 4464137) (lf 14594748753972) (lf 4464137) (lf 4464137)) (node (lf 5516420680164066322) (lf 8738252460682270) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 11970669399541780) (lf 8174887233413128) (lf 11970669399541780) (lf 11970669399541780)) (lf 17626477227246)) (node (node (lf 29165431433) (lf 6132957760207888) (lf 29165431433) (lf 29165431433)) (node (lf 16255314457) (lf 7472303592996904) (lf 16255314457) (lf 16255314457)) (node (lf 67482321) (lf 16241726088212) (lf 67482321) (lf 67482321)) (lf 220471)) (node (node (lf 31052357287) (lf 7472850127589392) (lf 31052357287) (lf 31052357287)) (node (lf 34275686071) (lf 8738254608165934) (lf 34275686071) (lf 34275686071)) (node (lf 65919723) (lf 17623906058282) (lf 65919723) (lf 65919723)) (lf 199555)))) (node (node (node (node (lf 99987) (lf 11841665259536) (lf 99987) (lf 99987)) (node (lf 7661177353) (lf 8947708622027800) (lf 7661177353) (lf 7661177353)) (node (lf 67470015) (lf 8953896327770158) (lf 67470015) (lf 67470015)) (node (lf 34288293583) (lf 31722074162) (lf 34288293583) (lf 34288293583))) (node (node (lf 11805197) (lf 12804414010408) (lf 11805197) (lf 11805197)) (node (lf 32124526223) (lf 8951419473799192) (lf 32124526223) (lf 32124526223)) (node (lf 14919441935) (lf 8740318608402496) (lf 14919441935) (lf 14919441935)) (lf 17345866297)) (node (node (lf 14317311563912) (lf 14594750326842) (lf 14317311563912) (lf 14317311563912)) (node (lf 15718443557) (lf 8740314044999710) (lf 15718443557) (lf 15718443557)) (node (lf 126675) (lf 6204150601765900) (lf 126675) (lf 126675)) (lf 34560667840)) (node (node (lf 38124660748) (lf 6345026066995216) (lf 38124660748) (lf 38124660748)) (node (lf 8809174868251802) (lf 8737704583912492) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124579) (lf 6203878945082404) (lf 124579) (lf 124579)) (lf 212301))) (node (node (node (lf 3936775) (lf 17476662393872) (lf 3936775) (lf 3936775)) (node (lf 15966585309320) (lf 7048714587756568) (lf 15966585309320) (lf 15966585309320)) (node (lf 15694935983236) (lf 8739492364062772) (lf 15694935983236) (lf 15694935983236)) (node (lf 25305976197200) (lf 31736254520) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 10615529999) (lf 13426112888876) (lf 10615529999) (lf 10615529999)) (node (lf 12869161) (lf 6556134180149278) (lf 12869161) (lf 12869161)) (node (lf 107089) (lf 16374054823436) (lf 107089) (lf 107089)) (lf 17625670865112)) (node (node (lf 28635900549) (lf 14595423774792) (lf 28635900549) (lf 28635900549)) (node (lf 8470687283) (lf 6767379195386920) (lf 8470687283) (lf 8470687283)) (node (lf 56994457) (lf 16799264466956) (lf 56994457) (lf 56994457)) (lf 217373)) (node (node (lf 33305) (lf 8737700825816080) (lf 33305) (lf 33305)) (node (lf 8740695599) (lf 8738529217639468) (lf 8740695599) (lf 8740695599)) (node (lf 62771943) (lf 16789594468388) (lf 62771943) (lf 62771943)) (lf 210263))) (node (node (node (lf 20573393543) (lf 14594741413912) (lf 20573393543) (lf 20573393543)) (node (lf 8245948290253962) (lf 6767789364766744) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877871624) (lf 7261748993757238) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16271059509) (lf 9023992342046782) (lf 16271059509) (lf 16271059509))) (node (node (lf 27829018251) (lf 14179608861742) (lf 27829018251) (lf 27829018251)) (node (lf 25950510737) (lf 6556683935967262) (lf 25950510737) (lf 25950510737)) (node (lf 43603) (lf 16236622649352) (lf 43603) (lf 43603)) (lf 99680378)) (node (node (lf 48049811) (lf 6132545443344400) (lf 48049811) (lf 48049811)) (node (lf 16255315509) (lf 7260510164118568) (lf 16255315509) (lf 16255315509)) (node (lf 113307) (lf 16239847032852) (lf 113307) (lf 113307)) (lf 216365)) (node (node (lf 8034429471640226) (lf 8949356815739920) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 25954186935) (lf 8953896059334700) (lf 25954186935) (lf 25954186935)) (node (lf 31332864681) (lf 8386959566732326) (lf 31332864681) (lf 31332864681)) (lf 215409))) (node (node (node (lf 7048439726935172) (lf 13215363530782) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8315629705185420) (lf 7471889128649752) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 104011) (lf 7472855764734010) (lf 104011) (lf 104011)) (node (lf 33354359) (lf 17623922311272) (lf 33354359) (lf 33354359))) (node (node (lf 12853773) (lf 17480966798388) (lf 12853773) (lf 12853773)) (node (lf 25146254995) (lf 7260783699850270) (lf 25146254995) (lf 25146254995)) (node (lf 8599858840176788) (lf 8386955540200456) (lf 8599858840176788) (lf 8599858840176788)) (lf 17557085609150)) (node (node (lf 14863981684872) (lf 6766276462525456) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255308313) (lf 7472853348814888) (lf 16255308313) (lf 16255308313)) (node (lf 67221712) (lf 31714209812) (lf 67221712) (lf 67221712)) (lf 220475)) (node (node (lf 8104935117636742) (lf 8739899849088016) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25683648159) (lf 7260785847333934) (lf 25683648159) (lf 25683648159)) (node (lf 62772939) (lf 15966568214576) (lf 62772939) (lf 62772939)) (lf 213919))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d8ca662e88d597d7ddba59a8e162b8832274a83561fc817206b964a5988c3a376901240890163f18ff63d781062b6966632d9e2d041caf6760897e041965d7b5cae21ee9ed57d6c9d22b55f3f045804179bca2222e5e473478d7576edf3e5109e6e76e966e791837a4c58a8638e9e722c08d7235d966626d8b82305965e2f388623829eed0efcb5a0ef5f571f49f5202083617cfde6e38e9f3d7d4c7d27b39e1a7d3c31a0105f3f7cf95467918a9635d8a4e79b9dba59b91320db9e720be83024c5966601580ea5978c1621e9f4b2189f433829cd57cfde462a58d7679b9f3e5959dba59b9e462a58d7634796521e78d9633d8ae27d09f477cb8dd17d0ddba382966d7cfca4e7cec7c674a5db72729db57cdc0427c8c31e0d55e6f7c88e025969dba59b8d8a79b96527ccdeaa7cbd0124059f2b3fd8dbd7c8df225965f271fa9d297c8c3820dc837e4c595465108a862be82ae2c08abe7c7c3567c6c21a0c04eeb3f88ee97c5cffe3fe8dbd78dde364045dbb7918d1676e965a38c8a8635d5f131f89f0f37c8ad20d65f0b3678d9a2d05f0701882827c0c03205a5eff36887fa37f5efb06b896d7bdc9ca27e5ef304e822d27cc9ca27c5eef2d59cd5041c88a2534103040800e0415eeb2d38bcd7b9cc423128b417b8ccca3348b4176eca8638b8afa3458aba37b8abe2ac8b0244c8372551837e0e094424c582ae26d89b20d58a520679db97b7cd9236e5edb2a582f97b5cc323755ed31ae86897b3c7d27b2c2c60d65ec733d8d7d7b0ca9678f5e8f26f8a620969e8e27a5ebf0c781920d54eef3c78eed7aede563da4bf72fd84b57add0164045eb334782c67abc5f21a85eab2b88d0e1e18dd17a9cae234387b63745e477919666335876679cca7a2b69e717a8cd0e1e19e5d7a7c88e23d5e9b3ff8ff97a5d00279d89e97a4cf6e36e8fe24005e8b179864d79cce3a2be5e4726f8cae791966e79c8a8638e9e8a7a495462be8abe3629e965108a6227a8f763ea900a3828db97a5c2ae0be835a19b87c61d85e937a28e3a2a189be7a389ea296965e2c089b60db93157a3cf763ea900a3628dc17a2ce3a2a189be094825a51082fa0bc8b0229380aa25f8d7e2e788e25978a5a21889e27a1c8be7a0cf6a79fcffe3ca5e7b2a59e4979dcfe23db5e735969e4659b9e6e5949e631e19e6179bd65a0dc954679ac75e799c7ea0b19d29798ccae3439e5f2b88d8a3839e2e3749e5b3fe9e573ff9019791cd167918da2794965a38b8df21fe83725515e533688d1638c87ca37c5e47345875e1d88e3219b8cd279194420da95461f89e4f2a18df22ae8af9791ce323458a967918d7d792c2ae0be5e472c08afa0bc88e22ae8bce790cb7e37b5e3f0ad82f978ec9ca3338bfe2d04e973ea8e9539dcffe39d5e374058f0578cc2b634b86a178bce0e78acd8a36e5e270ab9d29788cd16787ccd629e8d75786c31e0d643af01383ad2e6c9127534b972e68b962945e173689e1334b8df1360c39e2e68d81783c06205a4e6f3ea8e6d782c49e1d95e0729288e9780cb4e2f2567359296721d3967d77fcb8a77f4c1b2d78c1905bc12e2b54167059801205b5dff025840177bc3a677b5dfb2da8ce177dcbde147810a1255df30de933177bc24a1989db177ac00e0a05de70d19581778c11605a4e9b3a98e99777ca762945ddb2d48bcd360c0a20ff4d7335c8a363605dd70ca83260105dd32cb8c0d773cc062b55dcb0e6806e19983c93b4ced23f48ead771c0a22945dc32df8bcd220c8522204fb302583f9391cb063918fb176fc856026896676ecb8e2284bf33038bee2fc8ad53fcc2ca1aa4eab3fc8ea93fbc85201d8b7221f4ea73fb8ea576dcada27e5db3328861576bcc0a04c84b976acada29c8af5307c4fa305cc162c38c1d3a2d0163a25da72d58bc5077cb6a21d41db07680220775da31bd86ca1be944d767c6d21bf94d9766d39e3309405765c99a2e89cd9764d66a2ea97a1763c47a11b8b5a2f1555f3288b523374e4f04a8ad5392cfde3f88f0d2f6cbda5578ba658a4a273f98fea3928e4e3cc8e6e22e8a260b95d8b27289fa27d8cae2178d5e22f8fe6761cfc63cc5d832a089b62bd5d7f50b8ba250e4bdb2ea8ba255a4bd72f68b0a2f55d7b2728a72294454b1529d773008c5975cdc0231e9c7d75bcdaa3698b4175add360d988fb0c78041224c892225840123bc8fa28c88ed2ffcbfe2fe8ad5759ca920bf5d632a48301757cffe3da4e7b3db8fe239e492b2408929756c91225e4f633938f61755c9aa754c88e25d5d4f22389aa25b5d4b3688df5751d9de67a842a67b4c6330084bd317cc622c78c5d750ca960c05d3f0c4870d0c1cc0a2b542f30c18a3a0bc5d3b1cb812e12e5d370ae831a0d95d33156840174bcb522f15d2b0c88359749c6b21db9d231798689747ca4628d80f223c5d1b29b86d63545d1726f8a0a27a46df74586de62d86ba61d5d1754594ea1ac94cd1b7c6de1b19851045c1160478ad5184c24a1845d130e283ad) (ReplayFast.packedGroup 6 0x1bf8e1e2e98a26399978e39acada0419d821494e6729b8cb627e87523574a275e481062e98e1e077947a1bfa03a5e180b6355978e1d78ada29b9daa557897e76282520b98a2639a8d5a3f18a223cc88b9355ca6e09689fa3558f6a28a8ffe39982e5355ca6e32d89fa1d48d55595c1920678041557c29a0a79f7256049fb29b9655077ca8a07745274d285de1678525077c1de1d745274d28c16059814269341df80e97920419f9a560836e4d281de2728ada76a9d8225f89b25e1978a222852632b8cba81589f9149ca662e98e1e1498ffe3f68f2a3ee8d5e22e844a32445273fe8dc5077d7925e38cb680e8da20418ba630581de76089b67f48ab62af85d21fd9fca789978a56089867369cee72a955e0d1873e1499aa1077d78e5e481062e9917e5e18bd62189cfa0779cc5815c27a5d3604f1b48d06354603b5e481065e58e0633fa03a51e86fe7cd978e29ca04d814ce3e2be603b5e4979633f8e0636281068138a5629f8a925e3978632d8bae80e8d49813d7925e5810638f8ba6813978e2b68af9813ccfe3818d8a297a04b32da0473528fda810cffe3fe8db580fccfe3818d8a32e9f7636e603b3f6a0373ff8ffa7de566309e9661392ce4a20d43bf0e683bd80cc2520be602f78d883580ac59a20d60270f49ba1808cfe23cb4e873c78e85807c3820df92b9404cd5a3f590162b890123745e573658ae21e78d0e3744efb7958ef9806cd1e35f6017365879e7db601308e835602f80d20c688f9803c37a4d2600b2a29d822bd978625f89b25e28c2e22289022505efb22389ae7be60071b4a0033418d597ffc8067845ffb3d48f257fdc1ce7545ff326f89e514ec53a1745fef2189cc97fac88a22e5fe70db93497f8cc927f7cfde7f6cfe23ef4e433458d75002c00a3e98e4178cc7ee78c5fd733d8d0629482b65d95fd32a480ea08f823a044816a01a806223a9fcf29282f5396ce763965fcb06c9d4d7eacd5a30b9faa3f95fc73ea8f757f0ca8a2be5fbf02681d53d4d0163d45f1b0ab9f197eecae233f9fb92fdc3a22fd5fbb30c8c8e3769fb77ad8fb57ecca1628486917ebc9be297826232f89e97eacc8e3f0cfc63f05fa728e9fa32938d7578cc5f278c5f9f3458df17e6c7fa7895d470ab83560c082fa0649f99115dba61159d457e6c2661465f7f0f486913b1cfc63b15f672729f657ddcd521a7c69e3fe5f5f7a68f097cdca6e26f825a32d89ea7c9c752354565726f825a5955ef309f826e0105e6f0c88365785ca4a29186a176ec7be38d9e151a7cffe3f6469b1a68a4e1a75cb33a08faa4025acf362912f26f8a5e32d912d59bcd9259accba36e566779b8d49598c2b6597ca7e0be565b26f965732d89e9592c7ee785554705c9ef1510cabe7b253171fb9ead44cc0ea758512f7a489e91d4dd5e3f6451b03480be01041070419dba59a851a5518ae60dc836a0db965a51093160ad8a8a0c080ea59787527dd8e3659b8bd633f8d8a44b8af626c9f7e5988fb630b90164048dcd44bddba59a8aea3059d951d4ddba3879669146c10676e966a44b91320b19f2659587521f49ece0d89e1a2af9f36510837a4c581aa06781ae760964a12b876272c8a3629c86a21aa9666196865e0fe825a32d9ace6c28b921469b3172cd65e5929dba59a8afa38d8bd659b8c5e1e98c3272c5f370b19f262a283020be876209c9f551d4c1060b19f2644b913259687527d783820df93165109f9a2bd83020be80be034821a0999f3572ccba272c5f9b04182c676e966a2af8ada7b3835a599965a1da880632d966e33f9e5d7e5c68a7e4c70e3b9cee67e3cffe3be5f8b26f88622785f873629ea53b8d0163b85f837ad8fd53dfd0163df8a2d7dacd2234a8b413c6cf1e3c656534088f5f3f18f5d041d6520419f6a5515d2334186be7485f6b76e966a0dc836e0da965a4c594422a29f6a59b8e363879f757dac36e4c59dba59a9f6a3629ea640490163ed8ff67df9daa7de96657dfddba59a897e26d89b259796622e88c2e31f5f7b32d8db97ddddba59a8b0226d8c162f5965e22acba273f410759481062958a3a28d9f5e5969f3a5958a822a28a72597944259989be09688aa59b8e367c448ab76e966a1b582a23418ae2365879e7da8dd2404901e4058fe23f58e623e18d5a0b988aa28b5f6b76e8e1259a5f5f0df8a8a51041075949f5e041966e1f88e362be8aba2af9f4737c964f2938359041ddba59a8d062b88d8a38181064c5837a51082ae7ce96561e78dd2404901a4058ffe3fd8efa36e9f6e32b8cb67da964d041ddba59a8e063628ae23418106595879e7d1410776e966a3818d8a2b88d060c89f3a1f182ae0d7944205c81aa06b964a59887b230e8dd240490224058fc63f58f5e746810632d8ada5995f6f1799d3d7d7ddba59a9652341965a0e0837e4c594420ab9f7659b87867db9f5e1d45f771d79f731fe9d297dbc2ae76e966a3418e161e19f5e5958d967aa90124058ff678b8cae32d9f6b59989ca2b69f6709e89f9)) (q (ReplayFast.packedGroup 6 0x32d8ba25994f2b0448169077c1de51e899a26197865e29d822ad9efa3ca4fc70b28fc53c9c19a2e64ecf03b8a8e2f0a069077da0a26d97863f397922e889b25e28902222947a29a81e6077840645e91723878ece839978e2b68a722be8e3e8328f263cac36a5604f2730d972e06a8c2230d972e20283620d78a4e2b48dfd3b3ce1e2e889022228a6a0b782da22e8f263caa0227618f523cf8fbe3f989422498c923568c3630a8c262198cfa3b385a53f3da0a26c978a24089b65e1888a51e8a6a0778a860da958265c80c2035821a82fa0e65e38ada2be8e0238b97963628c2e3f3a0db594894182fda0a65c8222305947a0b7833a697597368289b65e189b25e28c162a189022228ade51e8a6a836a0e65e38ada2be8e2e82f979665c8d8a30b89423d58f3e3e1833624b60e72189ff2838c926837cf463dc60db305947a0b7a0d70b699f9834cee27484a272188a267fc60cf3e49025832c94231fa0c73d88fc9551c946551892d557c8b25578925830c2460d560bf22289023808e2e5e58c2e2508f563d48f3e3ed892622b8c7d82eccfe828cd8a3745f532b3897979ac3560c88811682c1de51e9f520b89a0a5e486d65d9836a79a9581682ddaa5e38a862c08e0238b97963058d8a279a0a268260b733da0b32e78d7982bc5f609360ab2da887d829c13a05c823133cc7522784ce733c8b123394b070ae824d002c00a2c160a303b9785827cd96374609b2d5887d825c3da1aa4ff30f88ff1823e08e352609330084b93b3ce463b34b7301d8b720f2608f28888b1822c902250608717c8699820cf52250607f27c9ef609f887d7eecaa236f5f5701c887d7d4cc1671e5ed730c87b23765e3b0f68699767cc2e2505d333629ed5405cd1e35e4fff015805e27d4fe30b28fdf0238a513f4cada2bc4fcf45d917e3758dce1da8d0e75a82c65d94fc70af80413ebc9863eac9262508f523ce4fa73319e39399ca7e3994fa33849fb93e7c2c67d44f1f0b19f5521ace126b343af2d283ad17bc6f676743d70e79d310e5c39617b438f0e383d5125c39212544930e48491126c392126484f2138869251cade25149eb26f89e9278c9be27849ef26f89ed374cae2374434b2b98349375cae23754dcf2b88dcd377cae2377494f2b7894d250cade250494b2b789493bfcf1e3bf4edf3c78edd3e4cfaa3e44f8b3ea8f89397cfaa3974e833ea8e813cdcfaa3cd4e533f48e513d1cfc63d14ebf3f18ebd28bcfe228b4f8f3f88fdd3b5cfe23b54f873ff8f853cfcffe3cf4c974058c953c8d0163e34ef74058ef53c0cf023c84e573e98e55325cfce3254b073eb8b052abcfa22ab4f9b3e68aad3e5cf962ab4f933e78aad3e3cf8e2ab4f873e48aad28bcf8628b4f8b3e28a2d3e0cf8228b601b0ab8359376cae23765d1b3419d1977fca968065df70e79dfd76cc39277d4fb30e78fb132ac3a676c48930e78891152cb921524c630e88c610f2c39a0f243c70e683c521dc85221d49d32748ca974ec3a274e424f275824d0f0c39a0f043bb0e683b90ffc39e0ff44030e7840112bc3a212b43fb0e783f90fdc39e0fd43f30e783f1280c9ca28049f727289f527fc9ca27f4917216891521ec85221e487f214887d228c85622844bf0e884bd12cc3a212c44bb0e884b912dc3a212d46170e98615186c3a6186460b0e98609183c3a618346130e9861181ec2b67505daf0e89dad81dc2aa0bd60732a08af981bca862be602715fa02581ac88e26b88f5819c902249606306aa05f0c887f20d7600b7e08d51790c8065104d2b34a9e417f6ca4e0be4e6b2238a51077c1de1498a7a0418ada76a8afa25f8e6a38b97865e58baa2b89fda51e8a6a02d837a4d289b25e2888a2408c2e22e9ffa2505fdb077852629e8ada2be8e2e5e58ae23809fda0ab82b656097660db9f864d290263d8a0097f6c1de1498a7a0be9de709e8765399c2fa0c0826a1464d572338a5114eccc239945270778d562a39fda3808e2e5e58ae2362a05a305852676089b614e9fd251e836a7cb95823738dd6343876a510976514edd822af8ab626d85d27f2978a2619cea14f853a6a89caa0d79de5149c5260414ffb3628ae226f8db63fe9f8a3ff89ea4068a12373605b3088c2e5e2888e26a896a80ecab62bd5fdb0778d562a381062c089b61495d8b03a82ae7584d570778a865e39d8a077978680e8d563dd8e2e5e54f772668d8a2794f2f7f68f2d279ca5a26f886281689e63dd8faa4028dbd816c33a36fa05724d9eef4028f4b3ea8f49355ccae5e18d5635c8d1a3058bce2189eed80ecf6e38b97967a59f8b3629e917a5ca5a7e24e6726f8e6579fdfc64025d8b5e181de5e38e0238297963458d563dbca5a26f8b0225f88622788f763db8faa3f8900a3d089262a88dc1736c88a24a88b6557de7e3cf4f6b3088c7d3ccc2b60bf4e6736e82627a54d5732b8d75289de8222c41df0419792077947a2898d5629c978d355cd562a09785355c6fe02d8bae3554a275e481de51e8106) (ReplayFast.packedGroup 6 0x3649d218b8c7c60d762df0ae9f398b6cd528b5c69e37162d37eb82627a262cf8058efa79562cb24089498b1ce1e72f62c32b28df5767c99a240888a76748df26688dd8afc36a58f62bb06a835d279c99a2795f930de940d748c5e61e69f9274862b73059d0d8acca5e2999521593ce3659362af659a2ab30d98398a9c7da06a8361593d64e2be8a3628e9f113e2cf8a35662a32a089b623d564f2af8aba1f8964e1f88df18a7cae22b794018a6ce1e6ce62973879f358a4ca8226d8b018a3cba2620628b3648dbd8a1c1ce0d75d230a99d218a0c9162b5627f062a1ef87b834989ecc2e84e62773309b09877c8628775d231e69d2189ccf92402626f240a0c93b6c1e226c81d1193ceda1935e8b3b69e8989aca3a2be4ecb32e8ec9899c2420b3626301b83cb2db83c9897e25e1ee87a6576625f56787aa5f6625b894879e1ed95a1895e25662898e21e997ed895e252601879a56c62531eb87961ec9609893c0ee23b624b01c8881839c1b208e4b8734394e9237c90283948c723788c62944b832e18b8229462472669e85890c92e83789e90e4c39213183ad88fccfe34193bd88ec8627fc600b362a00a374623733f8d06637623333f8d0653b622f4008dc1124c10a14184913bbceee40a622b297a22732da13d3b6dfc63b64e9f3918e9d888df82795621f32d9851886cff63b9deb67954ecb7dd966d1a2c2a2179879e343a0163b986893aaceaa3b2621703c82b675861a386888e5884cd8a1ea9ede7968dd10a5c6ee6c0428b0a580160a2620f32d8d51882cb8a10062077a68e8d181c60617c8ced880c01203d61ff2a19e4587eca5a83961f730c8dd9033c0ce01061f3362853987be0fe25361eb2ad8af1879cd961e98dd1874c11a12d61a3017888183bc85a2b5605b28c89697f9ccc27b74cd33478e3239087d635f8df237e8cd27f5cb7e7c25de735f8d9e3668b7e2d48b41736c7a683e579716d97930f684715e3c3de11b57871f78df1390ce323904f6f1bf8ba63574f032f08d7d267c7d67c28df1149cf023a741df2678e020778a8a2be8ada149978e3878e0a5e4979686d8d1632b8d7e2f08f6e5e1578b3118c3e2d0574f2d8887d289c262289517f01081bb0c781ba0d551772e88a6633f8ae2240888a30b89423d68f5e45f90222a78dcd267c1de2679de645d55833cd90094d2cc2e3629eb68538dd605c876a0d851770778a8a2678ada27d9ef62da91760778a8a2678ada27d9daa23582f145dc87e3facffe0bc4bbf2288a51267c7663fa81de2a28bbe2c0978e09c899e5609fe626d8c165e1887a2189cd53fac1de2a2a1d23fa4bbf5e381de2a28bbe56082ae149a05a094899e5d39fd6296978603c8301267c52607782ae5e38a8a45d83027af831e02a80f24d283565e1814226781ba29688627369789816c1de3feca8a0be4bbf5e381de2a2a1d20948bbe5d38cc27f58a5a29797865e48e2e5e5a05a3fe5fd733089ea5d9de764008dc52efd78e874852609481de09c97665e28bbe5e18a5a266830e7f58aa22794bbf2a289aa03c888e23a8bbe23d57670c389be07789022619fd62968a5e5e1979203c8e2e81e979686897657f5dfd683997857f5c9be0778a8a03c9d622908a4a0ad9766868979638b979232d9fd627a8f727578f463f6892683b8d49878cff636d61df278a0de24d61db3d29025875c9e21d48d49874c1de14982f20399fe5873cd923c861a32b98d8a8339f8545fe02228b88ba0a6a1a145dc1de2a2917645f826609c804214980c60c04feb79295813e2cf8a3fa61cb2d49d2e871cb2233861c32da887586fc166305a10186ec70e3bfcefe40361b738b8e4186ccc9e33861af0ac80f986ac6be35461a73688dfd868c0aa0c0619f2238969866c2b60c061972e986ea35761932a8892d863c0f20bc618b2408f21861c06a21e6183222a089069c1a6010617f06d81c201043d702583d585ecbae801617703982f185cc0e616e822d85bcd1637b616b0398301274c6062745fcf28c9fcd859cd0e82861632ee8b413f3e0223e38fcd857ca4e0c0615b0ab8301855c85e23c61532e78c91853deb63d48d8a30b8dce288894d852c08a11c61472178cae27c600f291897951ec8060d641df51e81de80361433d790223765e872189e867fc613f7c989e984ecae20a88d0e3e290263736137250965237361333ff847d058c112058612f0978cc227a612b0b18d2e20186a1849cd2e2018dfd848c92e3d18e7d847cbc22ee887d846c08203d61173878d8a83dccfe83d61131fea109843c0f60098281842cda237c6107059a1030509a8183fcf5e3a460fb30c8dd583dcc2e37360f32918d7d83bc85e2e788f12efcbbe22060eb1ffa09582fcaa23734fd329c8fd182bcaa624c606b4069e9a7b7600329b86ee80f5efb3628cfe3734f8326f88f623b88862178f8275789e17a0c0320a05a0b22f99737a089e15cbc2be82b4bff3ee8c89258cbfe2588915599c6d6800517b222894545cc05e21e4fcf))) (q (q (ReplayFast.packedGroup 6 0x2e89cf590cca722b689f190bcb262cc8c522c58bc62148b3a3378ce229c8ada27d827a910a43290b9cf730b9cf58d3cb3a2c589da337a34d912c85a2cc88562c989b2912896d8d3cb162c98bc62148b32314a34e2189cc67338ba24ab8c2e4a4634f4a1928a49e8cb630b9d057e8c8522158b262c58a8226d88e623a80ee2f248ab2ce8b262c5a33e8a48cde2f19fa222a927e4a18cb63879d0d22ac8624a68e1e22a5fa32149cd67318c763879c164a185ce2ea91555e1e47a38e8a8679c8b022be8aba91f9fa25e18c2285ba48e8a489b21d3a34e924a499927c86269a6493214a492903814e69a6493382a491926d18a30b9199924c852924a40e735649330b8d8a4a389e649e648f91ea462382a48e1d3a491923c036007815e921c14e6a0578738e8a8679ca47e7e88afa2ae8b0225fa4865e189aa26ca48e32b874e924836e4199072925c14e87764930db9041923ca8638e8b022be8aba921978626ca1b6923a4617e8c01e2ce803e2c5829233b9fa27b6648f3628e0a35d8cf6922df2e37357872cc8b265e18c51921e47e38e8a862be8aba79ca47a007803e2c98b1685ba48a921a2922f380e685d83020a4866e7e8648b38ea47e79c8b3a2c5a37635c8a4e33b866e3fe6487918a4833829d0991fce3a2a18afa2ae8b0279ca4368a489b25e1a432362836a42c90be2798e0a433647b2cc8b1630364773458e328dd64731f7884991bc8522ce8b1629f89f627c827a338646b0db9079919c27a90d64630db9081917d27e4a2886a4a157872c98d1638c9785916ca9639064570ba8a51914c0f223c644f2189cc5912c1b231589696b0c6466c086226b0644731589795e1d78637b64430daa43f4318ba242c643b30d8c2e47664370da836e40c64330da90cd90bc36a42d48f321488562a488f190ae2ee75847371cd8ad5909ce860cf64232738856906cd2e906641f2a589ce2158d1e906c2b629464170b186a9713dc626e2862271364132189265903d28a21892a53cbc98e7fa8f2e324640b066891225b4bef8d78c0e2fb8ded901ca6a09688dd7a4de9227a59d32688c89104d9d2104a4066dd844a67664071049b59900cada27d63ff0f687e61aa63fb3839ea98fdc7f684261632eda1612fecb7e2fe8b41779ca8638b8d1686d8dfa7798df18fcc59632263ef8fb973605d93518fbc18a05e93398d9c126300a365888ca6e88896658faca6e34182a259986d63f58ee21a363e720683da1a963e34f5879a4ef63df1e895958f6c3a212e8b320104eaf04684ad394ce523ab63d72d684668f4c05a0f063bf118a3bd8f3c36a42b63cb0da95198f1d616218960d8f0c36e4fa638f8e3961d3b4c7aa62543973b483958efcb8a02283fd8eecb920fd572f099972d8edc0960fc63b3604817a4db63af1e487b65f763ab01580f98e9c08a0fe63a302283f18e7c08a2e283f98e6cc3230b96852f8cbe22f9a27237063971e487861de95d98e4c7b61e795f58e3c79a63d638b59e96921ea95498e1d3ea2f7c36e58745a72f785a58e0c36e4cc637f4b38eab0da92fd318c126318450714185a73aa85a58decb923ec4e9b3a684958ddca9635f63731e987ba55f6277098a2758dbd35a0db9591899c2ea899636b049854612d4eab3aa84958d9c55212d468b1ae86898aec7da8ae636333f8e1237346972938dee37c8b92155869610057872cca32e5e18c510d4c3522126333014820a8cc5b5318e86266d45b678d8863a1899b658d8db7a18b9c3d8d7cbea3035f6b02182ea7da60bb381a0b9877ca5a877635b2d38b5e35b635709181220105cdb3659cd98d4c2c61f483616dacc2e7678d0e8504bbb2ee8d79236c05e2d588da21f59df16b8c5514ac52a12d4413104840e10f99e5104d9f61049bb1675cba25a859d3675843a108845267459d7675844610599dd675db6a67561d3300a1d1764c1062e99d917dac05603f5207083822625b520348092067da634f00d801e05a5bdb0cb8ad53b7ccbe7eb82623de8ede1945b4f6f686226d3634b30084b18b9ce768d05b6b10b9b3d6d8d5d28b995ed6adc0320a446471919b626da86426ad5b6318f863a6bc46477109aea1919b618d1c0620a46343053833d0f5cb920f5633f2b68a722be4b87372a2322e1633b32e95018cdc072010609f33fa09d8ccc112057407701b807627d632f2c98b32316632b2c6801a2cf82823389ef5250ca9a25063272a889418c8c3622b38a4a25e631b3628a722b68afa3809daa25f8902845901a3cf9e9a8c689258c7d0223d79d9d8c6e14636d61db2408c2e24ba1da3734b6b29c8ada8c48ca21848b698c5cb5e338630f27ca30e7bd4b6b3388b6a27d63137bd89f2092a30f01c82818c2c91201063071eca0d98c0c06201a89f58bfcf8e35660db30e888a240a0da37756578ba965623ee2ea0d8835e0b088f9068c19606880418bec0d603080418bdc11207562f30c8835d8bbca3a29288f18bac31a0ae83598b9c5e65814b070c68b05748c316) (ReplayFast.packedGroup 6 0x3d48f22994ca1a822664f2c68b3e338664b12f84fd871cb0a87161bb86e9edd991cb162ce8ce18bbe2ee0bd65cb2c2a5c9990db969669c7d98fcb262ce8d367f6663b2c58b262f15df711b9df611f663732d988d911cb262158b32216a44598cc2b2100662f2c68b2a0e7839a2f1847184fca5e84f662b1aa869a3498615937c2de0b8a4dd989c86253f662301b83c5987c8e22f5661b26ba0e5985cb0e2c48dad984c24a185660f2669fe1982dc02981db7a1349a5d3e8cba23e866033fba43197fe43297ecc9a3388b0a34d65f70fc83f60278b9597ce09a3fba14997bca7276da0aa90065eb0fe809e1a8487f2358ffe21f65e7165814669365e32259ddd5e3ddae2b540c3030978d835d9ca8355d2f11f846e2e29d2d954ce361f2a5522be545f51786fe1b596c13e8c58a3e865df2e996fd919e46640159d72e999d5826c8d282665db2979659975cd9244b5e032d3a5ca78049532548ad5974c6d66154b672d983c5973cb4e2f1a5cb2c78c0d517d45e1b494e5971c9b224565c32c38b2e33865bf05e894596eddd28c565b73278dae2c3a1b18f8e3e21ea87b64e9658f362a58d96cd53e218952996bce361f59e1196acd0633f96c9969cb0e2cb8cdd968cd9236296e1967dc7e6de844667e59cb0b782e2672659b10c9c1d965c69a1aa82be18565737009c7e31a9c8d6bfddd295c5aef6bf9abe1889aed964cbd673f61e3364a1ce878658f5e1a0b9962cca29525dd32c49dd16a8daa20d19ca9835e0d66bf65871639c0d960ca668b661cf2b9a1cd95fc6be3b241a71bb8ec9066c19a069657b2db83c595de03640665732d78cdd95bc1b225c656b2239ddd17fc49e15841cb2eb886217f41bf06f89760728041959c7ca752614b852847d958cce66c0655f8a28486957614b85280f5957cefe1c4655b1eaa09d955c7ca842655328da10986acd0686a654f02280f9952cb6e33865472e788f5950c4861c4653f3ff82f594ec69e3536537161877230d8836323a5333f08f1191ac7821dd98a58e5e39691a960994bc8367d78dc594acc36949a0c6322652730da2c9948c00e00481d17a7ca8226a9e9d947c59a16892b57f8dfe2356651b1668592041651773b9b162779cc1944e19236f650f3ed8fba7ad8f3e8648dd1226cd322269d79033ca8226a888e23988f601780cd942ccba37160871f9a0853f2cf4a3f26507240888a92f65033418cfe62e64ff32e8cb661c60770ec846d7f6c8562738a516fac152055804133cca7e09aa07517fca5e33c424f17f824d6e6db9a70b84c66fa5a2369489de688424f0aa824d72dca367f640a70ac80a5680da0272d84466e464fb0e9839e1a9642f7279b062779c7123cc0ea90b88f191ac77691a64f723d88ea2d5888193cc08201480f993bd01a7e3870d820c9be3e15fab30b9faa3238a0e8208fb593ae0c63235fab33f9fa9939ca662188cb665cd97222c64e309ea175219c99a2198925353cd4e2848d5d937c99a2e89e85936ccfe32e9e5d935ccfe934cc2e37696528b24cf333c8d5d873c31687360970ada169756c80234b82b682541bf06f9d5943bd0ea43b8041933c2b203282f5932cc2e57f64c71dea4b5930c7f274a626b0d783622afa2690b6c99a0b664bf33f8d9630ba1350b6c86229b9f622e88fda3f99d5e7619ff20b688bd92ecba22668902222a0c992dccfe32d9e5d92cca8226a8af592bc3620d78a3a2af8af592ac2c61ff8361929c1b23138975928cc2e926c9863224acf26c8af628c8a3a25b8ace0d564932ca839e0e88b363148561516cba62e8945991ac76e1de95f18fec85e90c520334b920175cdd7271e6247296a2458ebce0a8534f6f29b8f6d7a1ca5a7a163931e1a391897c7ba8eb5ed73439ed5896e25e372a25974cce0a74c566729b9665325c9c232562b3385a469899cd8a8fe46970278695021c086899452b300852987fca6e8ac61b738ea1fd84bca8686d547b0b194790ebca6284b438b0e283ad923c2ae7ce640329ca401898c672898646b365877a91a647f0ad8ff991ecc2e8c98dd591accfe374630b25d8972227a309919cfc23245ddf2729ddd7c9ccb67c989e1258cad604a89614c5cd2e4c55f7733f9f7678a646302388c22284fab2408fa93ebc9023eb645f0c88355910c2ae0c09ebe146643727388562a58d1629451ef32e8cb647b642f2c98b162f261db0398bcd810ccc27a45cd379f89e95e1e0424065067261a1d922ac8522ce8b165e188aa4198cde3388a722b6a46627d506722a978691e90660dba46a7348e1e41aa42e9188e36743642f387a1168d3d01a73dde9a78a50675e188aa73d88aa5e1a46a22a9cd24195cf721488562c98b162a089aa23988ea2f280f290d5cd3214a43232d836e41c50675e18b162c98bc6387885290c88aa91e9d0e73e9cd238d8ba290390669178d8a0dd825236d90b23fe8ff60ad9eb67e1921122ad78691e88aa38da44a7e88b262cc8c522c58bc6214a34e90ba4324a6927e4a9928e)) (q (ReplayFast.packedGroup 6 0x225dd822ae8ab634ea29238f845e03a89b60dc9db637a98b22a296ee2e99f7e283889664ca19e7a7a6be3118b562f2489738f80ea498926626189028328c2230d98167808272099a4f6291889637fa71e1fd875d780c0ea0bda4ce7f382aa23a88f693da71e780806a077a1730539a717dfc6d22e98ab6341a0063f5a7ca3b898ee7df98167f2874a64c81de261858e7f84deb37aa7a237a8a66229845e2a2a09676d837234e96ee977899a865a17238f99422c0917626c9931865e4fe61c8fc73f1a71985cc99a49892662a29e328669e3e63b80aa03480be0998d920108dbe402a6c63cd993222e89b2221a40937ac45e2a2a0960dc8d3a85ca19638fa29264b96e633f8ba637a61972a2a0960ad913232d96e6865986a7eb87529c6619778c9e3e9bf98e585cc45e0ad9db60dc91326494fc73f69e9a9424e6b03a8d4a2e79132292a2a122dc6ea80f45fb222898222d445f76d836a0dc8ae65448cb6297a7265428a8226d85fa11794da0a98d0637a8b9e2e98f8203b945537aca5e32da2d635245fb52fa7c279f9fad117cd3a76d83720da951232da726542a29238f8d2e7608abe2ae89be42a90ae117950e240a1e253c87ee17ca1a61cf854a1a6445f34b9d822ad8ab226d8a828a48d3a2238f2639a896a3118fc637a80da7a788ea2d5806a2f2978a08f85fa117869976dddaa26c89b625f8d3a99d8a720da83722b99db69f6a1962818a0e29999220c3890287898e699ea68a61aa50a9ce8ff64028fda3d58f223d2a71a998894686496e6603817204ea1719a2ddaa26d89b2648890225fa4e209e96e69c1a4022e98d4e217a68999ed6628258d2e1fb96e69c3a1a62e98c227f761970dc836a34ea6769f69daa25f89b626c9db6865a67a9c48ba29d08d069f78d499d0cba29f1a6c662b5b1f6c7833a69d671362a986a341a6971afa2d999eddaa26d8feb2b68a7209e8fea97b619776a89b226d8a72272867a59882b68258d2e75ea1961fba742869619776a897e26da1962e889b29a5a71299e619761a96e6865a7df9ce8fd99f6ddaa25f89b626c9db6542950e2998ba29b18dc576dca7232b8cba76da432217a7da09e986a9f5986d9f6d50a543a7d72998ba29b5c9029b567d32978cb68b667cf0ad9131875e1d63f5885e3df888623a5f7f0a987ae7df67cb3649f163f667c794298459f0e50a52f67bf2d88b5e27c67470628c369d161ef263888a062a1ed9a5ddaa25f8902222a6c6832955e3088c36217a43232b9ede36d98965fd8d869a567bb29b86d63418f899eddcb236f67b33e38d497aee0ba7aea5d987bc7a230da1ed9ebc0d608b67ab5e19f85078c89607867a738fa291814cada814620f297a20d9e8ccb69c9660f299a60d9e7c0d20bc679b26d80ea9e5e4f629291319e4c87e0bc678f2978cb6354a78b1a79edd85eca6685e424f0c9824d9e1c0e6171830211f846e0aca2099e0c0de9dfc2720bc677b32d9edd8f9e3e61a867771e297d99dcc27293d8a4a0c0665f218a65e860676f249a68236d486f21b8ffe8c0807601e651339f8e863d1900e9446183260a1819dac3da34b88021aa676716885864af676338f9fc19d7e33e9d6cce672767573928d4d9d4cf5a253674f26d9da99d2c11208f6747323a0c625367432e388a23f883019cfcd2e0ada1a62558a5177ec9f677e9ef59cecf3e7a6a7329cde682371673336f8aa2249672f3f090059cac49e13f4f632e88a663e38d5e2889f613c5cf623c56727266a08d9c8c85e23b671f03a85b26fa823d9c6c6ea9b867171bd86ca5b065df2e8a5dd3b4c7b63b467135ba86ea61b670f61a86ea5b966fb2e98ba25b9665f997a6f99c2c8629be670762a86d25b967034e386be4ea66ff094a5d5823c8622e8a08d5b4cba65b466fb29789e19bdc3b211f66f334b87ee869608f299a08d7d7df5e20d66ef341a2d99bac88e26ba4f5759c2b603c9d6571cc86271c61d7297a1d59b9e4b2542608f2788f727579d863f6a08d9b8cba635366df30289159b6c98a24a66d7222955d9b4cfba32466cf26289459b2e68224c66c722289022668ff640290063d48f4a3cd8fc2251892e7fa8c9205c813a02a857208b57cf32e8cb65f366c329c9db59afca8222389aa23a663732ea6359aec6ee1b598459adc9a2162a5299acc85e24d66af0f6a0859aaca728c0a5ed9a9c1466a066a334193a9868c9aa2238a828689e9d9a7cb622d388e59a6cc228674d5f3e3a022357a14622c669734b880237f41bf22381bd9a4c3da11b666b16aa6699a3ca1a3e1668b3f68f3e249668705c9d4d9a0c85e32ba43199fc9b276a667b8b68dc628790023e38d5e99e89028788ba2639667b2e8992199dce3e8cf66733628d9263d4d5334186ca354666f2d38bc599ac3da81d655f364a55d754c9ae75466672e8899a32360cf365a0ce8ac6663261818a94962ff2e98fbd83fc986062834a83fa5253efcc7e8328fbe288a2fd997cf5e3dc5fdf3539fde31f665b3d78f99995c902) (ReplayFast.packedGroup 6 0x933c00e009829293364d7261a4d5909e4263de4247091832d220c0ea1728882a07c9b608f488303a9d620ac82aa2209fa26fa642b8a2890226fa271220e74e03a85ca2c68b2a006a81a22080ea2f2a429a06c39a0e7846d3f1ce1e32e8fc5a05c47e11c808a10068131fe83228429d4a293a3660d9680f33f8d06615680b8d583597c4c2ae38c8d167c468072a5a3570c082fa02080568d543c70168b5a0f1680304984ad772e1760399dca11b67ff27589ca0a467ef2ce801e185829272d86a194fca7e09da53d9f8cca218360130aba011988c3160a9879a0d2650719ca6217d9c0120754a7729f9f650b6d64e0b6974121bca7621b42db0b6973a21a825a5ce42db34e8dca8cf8e3e86f946a9f882d9301cc0612e4acf3d49eb62b3614338da33d82fca9635d5abb6d59b761089b4118ddaba18d9b7d2efcb962ef469334386917ccc2460a057371e3a1f55cac2ae79a91755c8cbc203c9e9d2b3c94e2528a2282f496f06b8ace2ad8abe25b8a4a0d551770ab8361459cda237b4d5f2c884012a7ca960ada07a7b08d1e77f9e4677b846a8e786a50b6c37a4ce429f35797420a78ada5ce916621a81de096a1be51a429f35797423848cfe760973245d946a0a7973626c9daa0b697390a7ca662668e1233f8ae2941888a2a7972a850829a0a7876a74a957145ddd825cc8e122a291762bd89b25cd4d5f38797225ce9daa8cf8a722b6897e26c89b638d97365cc81de9fa888a2408a662e8946a55786fa2178d5e90c97274008cae37157233878cb69c997328a48e36077a7ea0df9469459ce0632d8a5e0dca4c655c972a799a7ee5c951630e0933a5d08a8645891660dc837e55c946a7cc9722751dd469fec31a91067f32a18e2e2be5f33209a7f255c8e0e362a7fa7999f325c967fb209861e1d567f30dc81dd797ca127974c0b30284b59fbcd527e0a2659face1e077837255ca7ee5ce8cb69fa8fda7a69ede36d972a3629f9a5d067ef9fb97269fc8cae32e97229fdc27a9b067f334181de1b28e1e0dc957234ea33e2b68e3e7e6972a1dba2da94b8a66168973276093399fbc1de0dc95725989e661d567eb3878cb62978d529c9a6e25c9973288581059f9ca8638b8afa2c08aba9f981de0dc837e1d795727e694699f9ce2e85b8c2225f964e79495725ca8ae60c38d920da946a9168cae3708ff699597360db89b24ce61bf3628e0a9f9973e38e9e7286fa2925ce89e65cc67e79f9973a9f88a8a4ce836e55ca48e0ab82fa09e876186fd33a38ea1bd9f9ca8a32d886a094a47e5c9a7e679295719f9ce0a1eda58d9f8ddaa26ca31a5cd65eb1a68b22349a5e99f7d20a9f6c2b6347a4f9949cc2e63d6397261a525311cc468e567d3389a289274cd26274623b296a23993cc20a93c64cf2a4a4cd45dc98645d632b00ea3294d2ce0a4d24fcf2968fcd836c9828366307343a305289ca5a2895a0b2969a09267cd2e267600f8038df99f2cd9237067c73288ced83cca3283c67c333099151e2c78a4d967971f9a3fe1aa83ea03e677789798ba1eb981d9dcc7f686960b332ba0b19d1ccc237167434cb80b25bf4dab3698daa8589d6e3468d7991ecd8a36f4ddb3768a2291e567f59f818a5ba673b858a6bb171847d030c5ba03062ef03ca2ed26be6ba52f86be536489726b88953dacb9e3da62ef2a4a2ed9c7c7a262567131eea0b983bc9ce83b66e31bda6e19c3cba231f61ab0ada3e533acb162ce8ce90f7ccbe86a40a70f780a59c1c58a67466ff1658c919b1ccb63525f5b2d09d6e7d6669734b87d637e475332f9fae1d48d4d9a2c5ba068822d99ec57e9d1615f8579019983c66e0bc64f778191317cfca420ac9f3d850cc2e850a089937c2f20c08a4a93d807223a646b3659011801cba6801624b0aa82660bd61d709689e9865c01a00e82810b6e4de0b64a9f2669d9e30b89022228f5a84d8a9e28b4a037bd8a0229d8fed857df8e1c460cf09482e582ac58e3245fcf6fa822d7dfca8a8255e031e0a77576dca3685756ef27da0aa7bd501333f9011596c90226fa0cd3e0c196045822d093c2660934e6b04a822d1abc3a60e786ad37ac5b208b4c471e4a4692d8ccae9b04897223a4a5117ddb60dc845e37a889632d8c469c98b61311ccb62a289b603a8c460bc8a5e094965a79d90029dca7c5311c0ea26d8a5e26f8a8a2b982a63418f8239a8b9e8754b632258a5e32d8dea11783722d8a17609497665964b6362a8d069c1a7d1225cdea1179db60dc98b234188966498a662d8a4fe9a598712d8c99a2e8830e49892662a28b625bb80e69e0a1760c082520998a4a0ac804231189b264c8902222a0ca30d981616e819608b813a054892e0778f4e3a1a341311c99a9029932240888a8328c3660585ba06582392d8cba234186d285ea60e9f2858e63b874a07748970dc9db637a98b21178d3a26d80ea2258ce693f98721afa50a4008f8e3538b9e8a888ee7a79fce89299322d8898673b489711780ea26d8a8a76d88969e0a795)))) (q (q (q (ReplayFast.packedGroup 6 0x267ca960ad8d1e86d8e3a91f9fc2360a37681e9dee2ac88c62d48b821a984622f340af334868a4f389664f892da02b899e1f4a659267d07241b9de64de899e50287a6382a895267c96638e93e102bc68a3348d1e25993e21f380ae0f6a5961a68ca286d40af4b6939a4cb86e626780ad2a3ce3237e8e4237c8d7e3128b527c2499f4b689664f8939a0a2825638e8a8e34789664f8907241b9e4635f9b062d48bb2267a8a102bd39a4b6932e1b980ae040828a09599c5377ccee328a5e9334d4063879406334930a1a293ce501939a377836a4b64ddf25993e2377940a38da87396ba0172ae9fc1377ccba33fa211334c68a25993e241c906e0b187d2593940aa02939a80092d91a2d39a4f389664f893b6a1c930a0c4868a501964e5028d921e78e0693b468b4e693ce1a2a8724c282ae25993e24ed8cd22a59eda0c0940a0158d961e78d0e80582927e3a2ea40687daa218ddda1cd3b64f3879a1a2939a25993e2748a872501a8ab334a8a338294091a2d2da99693b64b6939a4f389664f8868a5939409a1ccd9225993e20c59d2293b9406334940993bc5e693b9e553bee1663bea015950c3129506867364a54174fcd9274f5c6ba199c6a20e9c0971adc6aa19c83e2119bf983ecd8a83e5fff7ff8ad251e496725983724c24967a2a89665018e2aa2893b61b2940a1e1a8664de9ed6161a02da19c9665018e2aa28a8724f387f2a1968ab259940638aa8a2a1c93ce1fea867789a865a29c96237f68a3a1982c641c906ea28937a1ffa809a28c966501a86679993ce140a882502a89fa22a2b1a26c66613f680b2a2a80a45d68832a282c634b880651e9e4245d9e1a2b18af6294895a7ef496725993cea209e664ed5eaf3479eada25d2da4e6828a0959b0da20e882502a8931e18e0ea23e166a22e46a40640a302883f9259e8825028e0e259877aa1e8d963759cda30b937aa0e93f9a21cc324de688338b8d169fc8aba7908df21fe93ce3898965a1ce8724ed896650186ca1db8706209a7d24038f1a20d859a16183724cb937a4c2880aa19a2ea41c906e45da17e9e08759a1cd3b61dba871a1fe166a1ed01aa1dde9a9f449674ed876e259a873502a1664069e9a4549409259ca863458e2ea1c8f560dc930a0dfa7f22c092da2ac8aba2af897e0ab8a5285b83562218966308817225393f9a1cde9a7b7a86f32ba12da19c37e4b64cd32a5907241ba47638ca45a2d4a8664ed8cd22678b2233b68677c4930a79493ce0c5a4769168b5232b8e3241c906e0a9879a3649fc27798aba1f7a16e4dea0fe37093fa3fd978a3bd8cca7db939986ecd9286e683336485e686e67430ac80ca7585e3778d9e55996c36a4c2646b7a691518e0cada79acffe97b5df33628e0a3734eb71e9a4693acc08a2388bd6040a3aa7b682b68ef4ea33458df902be74202d80ae4fb4e572348875360ca8a2c043ff36083fe0278a51125de6a207438f222a4e5063c10a76c818e3958eb1000cea23ad838e0008495454ce0e91e488322094624549df15c0c7da8a151532209462454837e5bc515322094620da956a25b970ea0c8882518836a55a896e5c3a33e8a4971690197013a5c7b66da4ddb3d9a2392b3deb63d48c2e2b383463764883220915255a8e968e06357094a47d3a5c882454956a2a28af67f09d8226c97025c38e020dca8365bc8e365c74883220a3562b6971626f8abe2ae8a8a996956a0dc96f23a58e3637da2922c08c225c089b2218970ea13c88a3eb665b0ab835625b81aa7e681725c3968e5b78ade240a3960c48d9299648838d5971e3828d8a2b6971627997028a489b638f88822119fd13a5cabe2b6971626fa356a13956a0c38ae62ad876aa1996de1ef87ca5b1971e0a98d8a3438e0a374901a409a0823a589020d2970e05c9d4e2799701a19cabe2b6971626fa356a13956a0c38aba2a28d92a1996c60ada5ae44c971e5c0a86b38289e5a19c76a55a82a6a198e361f78b025a389b283f970da19d56a5c78e0a7e1a8634069e9a8a2684f25ba48e5939ece806a2ba5c396de5c7a5a25b1876a5a38ade2408c3a0c48d0e3e1901a37763572af93320e0836e5bc956a7b3a84e5b151538d59151455c58694a51530ab835605c835a7f08e022a28af645591520c082faa1680824cca3aa92c970e9ad968e1f6880a38f63577f082ae2a29156454831a910a3564cc83620e0883e5bc685f1de8dd5a16c2ae0c0a442a15c21a0c68355a14c902260a1f9a13c3820de836e5bc946255a964e923971e5b7a8431e7a841a12d01a3828dd1a10ce0aa106847020a3a9a10cd92a0fdf2e859683b073a4a9a0cce365c78e02a0d97029d39716a0c836a55a68373629d9e7c58f55a0cc90238d971e3628ae238089be90197027608abe7b3a2ba5b1968e3439ed6419901a0cd8f8525bc9b225b682f0ac819e0d561af0bea1ae0bc682b0bc887e76a64d3261a4d16bddaf618e862e7115af76c186226bd46631988611a09cb523588ce1a08c02600c81d5) (ReplayFast.packedGroup 6 0x8b4ccbe1afa2d1193dfae098864d8cdc0ea44ca7420bc82aa8cd693300b803e0b39fd97a2ccc209783ae1ae9e89a4bca7a35f443b6ec843a6e85fd729689e93a8cd163a89fd637c4a8f3458a8da4acaba9fc69272009e4d8eed4760da957d155c5568ee692301c8879a47d48ea46c37a4d75f9717983167e569170fda3b60fc8b2600388f90cbc03600f832e83b691351c82a6505690f0da9591a42c37a259690702d825a7a169030db8965a3fc36e4d368fb0db93596c7d7b65e88bd67648862731a18621e80726c768f73879771a3cc36e4ae68ef0e0935d9fece027f0405f017974d8ffe7fa0d561eb0399d4175acc6a20d4cb385f9d69325e7820104b4b0aba7828d483020be89ba031826645f45eb3418cb217a8c95213c2b68ff45272a089aa87aa19d0e2cb4a21385260e268d3a34a239849d47a2b4a125a3ac1aa92a5ddb3478a9677f9dda35d68e70518935264c5ce039822d253c88a264894da38de5a375600b32d8cfe80268df2a29e49a36c7f278968d70969ff1a34cf66a33cf52860610b38b8d1684268cb380a33da29c1aa595a3023ff822d9b2df721fe8da2293a8a60d75eef7bb8dbd39fce7e3a18f464038dbe3718aa29b262c305c835d803e2c2803486f09f886d03dc05203d802205768c72a18e3a2c066db050a6d9a30cd1638ba111a2fce3a81b5ef37bc9ef5a2eca9675168b70bc9cb6238a375830cd7282f8b9e8305cb372c833da2cc5be21268af2a5a441a2ac7a64069f8e95068a32d48b822f368570ab9ebea158519a25cab229468873138df52a3c7de2a58a8d9fac0e60bf67e738ba3f535bcb5635b67c72578c5d9f0e7c21e887a655b67c355587ba5b8675b0aba809941cb6e941669f29488ce0c05e4f3459e4d996c3a60e7869997aca862c0497b20281ce37f8aca2b4897a2928365969ccbe84f645b3478a9677f8d762d4a7c58d4c0f275861bf0aa82667b660d390d9275830dcb676d825202a9e851e0d01a757a2391ddc7821dd98a1823e7c2618573f5fd973d7cfc3a60e8873d7acd5ea5788cb68235e030ab8355766d3e61629819727c3724bd566b36486e2341966a3b28ff6285a0d1687ccc2a0c59f394681de16385964ca41ef07b99f1682d1e649b86be4834f173c58835670d7f657459bb69381fa67c57f732e8cc258f57335cc97f6576877256757f71db877e568574307b81ea66e573f32d95cd5cecd2e2944fdf0ac8fdd5ccc77678055739698c1951add9a32d8965501e4fe64f8cc261d53e3232808e22845670e783a2159533b67081fa687516332d8cba57349535fd95a61e697dd1fac2b60ab880d0e1c2aa7cf434f0d389510ddcbaa04142db1fa9eb10a7d3e251a91625cf829e4ce83860dd81de0b69571458d3e251aa7e65d091623628e0a0778e3a79c973a0de89e64cea2925cc53e350193e25cf54070a7933a3058166501540b05c9729501ce1e9fa81426a0a1be38d97414f8e7e65d0a1be45881dd06bc1ae8d453cf0ab8302910821683053b72189a094e6e3762d4a4594deca9634582ae38b9fc22ac8aba2af8a5285b9dbe0d54f032a58f014d5c2ae917532f30b899636299d23ed930b3d49eb64b6e08a2888dcd41bcd1e1a8496725986424f3496789f939a190940602b89665028cba41b964a4ed86be9d6496789f939a41b864250180ae25993e24d58ce63628cba8008dba4b68ff69239eb64c2a0ba9c4876a4de9c9e21286ea16d932d4d5c642384940541bc9664f8906e4ed80ae4d5a48e4c28e0238d940a868df864fed01a4fbde9a91e53574b693562e786425018ba24fb89664f88e365028d8a190940641b93b64b686d6380a1a24fe9f2e84561a32a0888e92ca1a226a8ab62c28b0e9a79d4e25a9d7214f8c554d5c9664f88e365028d8a190940641b93b61b58a6e3418e0202b8d5a4048fd61ed87b27ad930a4dea1160c897024fe506f4d5906e4b65357190940697a940a89f939a32e89664f880ae923930a380830e78a900a91f8e8209487468d0935597ac96638d93e1689dec281e80560a4506f02b836a7999309190e27e4e689664f880ae190930a1f19e6678993b64b6828a1ae825641b9356059814e689506f02b89661d193e1190c9664f8830e2a18e3a89f939a02b9e525028d8a1d193560598c160539a82697906e3708cae190862a86d8d7668a9a56344861189fc9664f8874202b59c7a189cd92dfc6d67d840af25993e202b874e2df5073222a27d2dfcb7e41c93cf387940541cd3ce0c493563648b7e059814e3059a5e41b8dc232ba12ea28506f25993e24028e828d082dea2a92d92dfd35625993e22df940638e8dfb0598cd30538c492dfcb7e4c293ce4d589664f8a28a0598ff60539eb6956940a38d8c4b3059a812dfd3564f389664f8907241b964e50283122df81668a2814e3fd900a7ad8e82795a3424ed82c6312a80a0b792d9312cc166974b7f25993e21da87da82e937a4069f8ea19468b2df8c562c38bc902bc9664f8868a33480ae)) (q (ReplayFast.packedGroup 6 0x7be642b3628cfe26189028458c2e5e7a1358b0d79a0db8c16237a33e360896625f89aa4d487424cf8cc27438dc63398ff67948ace4d7629f30589aa3609a7207f8846706577b44b947e5de875d4cbcd8a268890230b932e4c281fe836cf3a24b577b5dea0da5e6816630581422379a822119a4e167820204180f266f61072388d71840c1422689a71836d79a83693455e6e74e5e660db237a0da26aa4b276a8d822ad979a38ea19e4d789664d68c22365a5767be60db8369e729d3935a4d7a31a4d460db0c488de5e6935e4d4a29e2598d9690a57a389ca2895e6ca8a26d80ea937577b30588de38d964e8a48d8205989aa56193464d492ea24099ae873976b3fda289561cc16237a101461c35a0d581aa204512f51f88de83697a244b81de46197a62b883720e095864d3896e5da979a5de8986240a2b2365831292f979f9a390195daccfe237845e5619e264d5896e1da81729349799461d47e44b81de0dc95867e6875d460ccae9fd512f51fa0da5e89182461912e561964e0aba48e5e9977a5da8ff67ada0ba1daa8095dac8de8a2512f51fa0da5e888de44b97a638da142360979e26f8cb6305a10674389b2339979a1d08902878977944bd12e8b0979944be8fe51f8d8a83697a223789b276a979e44b8cb6094a58e91f87b65da62c3362a0da5e888de845901a80da911836d182461947e2a288de83681de38e8d8225f8c16841a85a26c95865e6a2265e98d8a2b39f29889ce3a2a2a91a3906107237a1064d360db51f83720e095864d382ae4de896e5e9979a2619152521d34a3fd547f521a2c251f601f073a05d521e0da077a2c2807948652391523fd9eb689994720dc941625b82c652089864d25487889a74e52188de8a49d82790947238b948aa53c6ca9bbca5e32da6ed8b0e0da0df81dd7c0c0627c08285889c37250560db889a0d989fc90233f8d8a2b89efa84d901a4088a1a3e18f5e0c2a2c28b26227305a95259388dea53a2265238d8a33fa27e05992ba05089a24199a7226a948189fccfe36288de9d3896e521948221a833a4196227305964e2378a6e89f9d8226da74e25b8abe7b3a2ba0a78c5ea5597ba5dd825a34186d6889695783a8c325ea898673a627f0de935e800933e83aa27e2b6a31a92c9351a53cc16a54964ea56a9565efa94ea31695b237948aa318e3a26d816684092b9a55e956a56837a4d6935226aa8c5a56e29225b8e3a5eb6957305964e24e89022618c2ea559d8226d8abe73aa2ba31769573628ae223781660de935a38e9a8266b833689c8dbda54e952505a8f2237a2929d38e3a38d9486522948e21a8cb633f8262884946e1d09475a54c37a0da92eaa54a29238d9595a54d2ea8a4a74e38e958e564a0eb0968869836d47e83aa0d9a52c9baa3160eb0da9586593896e5e9979a83a8e3a5e8a1164069d5e27ea9138c6979d83ac36a561896e5e6964e5e988de8cf979e096a0ea2be8abe8ae8c16317a90730b9d0983ac8de28e8a867ce97a29759779237ce1e23760db0de934d7b1cd0e1eca0d9465c2c6347a0e9237c8de46557b32e79ec5376c9023c88dd9237ce0a23751974658e0a5ef51975ec9195a3dcf7e3d9a7096c7e92245c82f15eccdca2378e1e5939592380a33e5ec8c160db935a8a485ce6c757b3380a90637288de38797b25eb8dca237964e5648e02212876a1f287d6a3d977d5eccdca2378e1e5939592380836a52297b236068f7a3d8316a43c2a683f690791c829da3ec9b236063efa4394890f2c0760f262070de935965cd5922e895855ecc9b2a3e4bbf7718bbd4e6c3d21b09ba1466ca5a21889822229971237c8de465ce2607748df2a18e02a418caea44a33e97a939a4669196237959692382aea1697823fe935e0c48d92094814272c8dc1237d7ba25f8cae380836e4d7a29226c97a65eca1de296833a237539b3809fc22ae8d165939e4e96ba16e4e687de0a7a91a059a35e1f7876a794a2064ba8142162883a693620732b836e4d1904240f93428818d928fb8dc25e28ff63328ef67db933da46e5ea91d9fc22aea16e79387de34a8d164e6a33e8a489b22f38c5a85d8b2e19b8ced881d342364a2069886913a418cae2a18e0297a8afa2aea91a794964e793a5ae1da87de0a7a94a505a9120c3a0fe52089b2a3c694b380a33ea52836a56362078818dc1a52ca628759e76400836a9f2957da46d48ea468e028cf97ba0968a6297aa29226c97a623797b1a41ce0284b8d722e7a9062f097a6a52948e380a5ea8cf97ba096a24690180b25ec89b24d7694b84b8e0235ca9062f097a68cfa5ea5ee897e830690784b8e022a18d763468d722e79fa6041a94a5eea9063fea5ea0c0825225f80aa2389e865e969075ee8e02523a5ea25fa9065e9a94f26da919a52cfd290c8b562348bcd712dbf620e9c490c1c3061cf639f118a39d7e5c2a67e569471f08849a50cfde03e46633288661a4fc7ce8e9693b1f3884912ac4aa1cf4d332c88d32a4dc6161a8610f015a10d) (ReplayFast.packedGroup 6 0x305469301b86660ee464322288623eb41eb240898607a894a3d58f523cf8fb624b81fe32241eb07a81f66748fca24b43df387a4b902cc0b21908d3a0f787d21f687e21da88be8cf884246b869252c837a4e046938cf8e0276a89aa3ba86928c697e546bddaa2a082ae856919e23288d697f9ddd3bae31a529469382e901e3ba8f8e26a82a229b86d67469666801869232b8b9e0f3a432235847a4c6932e5a148bf7d98d9202c86421f487da1f88e1e22f97f260e8d062978cb67a48db6094900a4009fc63e389e28018d4a746885e5a48b9e8bb94b122fc6427d9876a22f40b319080b27d987da1f8876a60988bf384a862827464302c9f660f787d21f687e246b8d965f8864260d8e0a22f464379c8e3a97a86425fa982238289aa343814241998295f8c9be1f887da0f79f6602c91ae7d980b21f487da1da8e0a3658ae20c4a28a3fd9eb63c89e5637589025f897ee30897e638e852546bd38246b982660f89be38ea5ea36489a226a831205098327e0cade2408f2283640b30f787da1f880b27e09382269a06a60f8e3a0de814287794b2824ccae830606b02ca057387a7a180fd4469755f8338280b27d983de1f487da7e09366269a28a21881428155ffb094a2397e0df66795a8627d954470948ff93beca5a2e8a6c502cc0b27d987d21f687e25faa84260e40b37d983de1f687e28cf9e7238080b24e0983e2998efa0de94b13bec7d21f687e25fc8d060ab8ffa09ea57e5f540b37d98d968cf88423809e720f787d21f6876a02c88bf1f487da1da97ee22f94ae0ab8ffa09e8efa5f448bf1f683de0de937d02ce33e3809daa25f8a72229a0ba2998cfe2e8901e4048f8e8088d4a32ba4329b0885e01c88be02aa15a511949602c9365511c6d21b5a5f25115f671f187d21f687e21da97da6028d0e7d98e0238e9806828901e3e39f825fe8ba27d88a6659986be352949a5f18cb60ab919e6005f839638cb66009daa8c689aa5ff5f671f187d21f697da1f8980a34383de4da876a8cf98027d98b0225f8d8a382a0a240681423cf906624d97fe21889aa5fe5f672a2837a52651cf47393197aec2920039f6517ec88a218890217e9ffa251565f38186d680251cf0de944546fc66a95e51b7381a0ba32da069467c27a59743df25b87c61f487da1f8876a0f797da5fc97e63658e0a30ba862375478329885390f7c96e0f787c61f687e21da919e1e08e0a60c91ae90191b51e0c78246da1664069e9a46f91c78a2980546fce3a8a4a28a5fe51b760f982638ea2911e0d1b6096878290198311e0c78285951b746ba1664069e9a46da28a60051b779ca83660b51af60f9e7260e519f1b58e1e3419f36467983a20fa33d467ce1e1da9137362a83d0f7c7e21f683de52c87c652687d2a109495376de564069e9a382a2890f7cdda0f782ae1f487e22a2a63e8244ddb0f782ae44c87c61f487da1f891d646991aa46d91ce3849e564078f8e2a2a17a85a91350f7c7da0ab91320f791b647189da25b8dda46f43df0ab9eda09483de44c91c61f187da1f8a8ba46e896e46b91c10f7d1c627682ae0f7919e2a59eda0c080d2a46803e0a4519f47187c61f487da1f8919e5f6980a60197c629791a31afa03d467d1c61f487da1f8876a46797f25fb97c20989eb9467c3de46787da474a091467c3de1f6919e468a091467e2d247143df47187c61f487da1f891d646991aa4679f824738a5e0f75f8300e801a47189da0ab82927b643df3849e567e083dd471c2ae44c87e21f687d20ab8a8aa15896e0c080be8248b2a2cf91c62289d7a79c8d35a15d1ca79ca63d376c7da37691ca471a091376cade0ab87c61f687e226f8ffa09491ae82491d637691a9824c2ae2a28302a15883e36051af26f8ade46b91da376cd8a0c48dd915bc1aa818a2ba8a985be15b8ac60c78a3a29383fe2c78b9212e856915bc1aa818a2ba16f855e15b831e82469572afa8bda54ca8a0c0691ba16a8c5a44de7233b620b11ba20a11f68ff0aba1e9a02cc2e4c24eef1e78d0e3bb9e557c8c04285f9f219fdcd0e34197bd94ce5323226327222898e30ba3268d8668f3d88f59103c40e6ff5a6f2189a6d40fd04240f92ea7b4c7fe9d64eef3bb82a21799ed1999c27a27f506f689860241b64df202a2c306a9175831c88a260858630da666831a0895deccd69b0572387088762d58d71561ce3a212547f03c9d41174e782174512f14f85d5436d12e51f977a56181de0e090d94d4cfc267450db56181de0dc95864369f9a7899356799a8da1da81720a79d8a0778586237935e4d08d0e30c973693490224d48ec626a852236083d238f972204150db4baa74e56380ea8a490da435a2c25628f268cda6bd8b0c1de2a288de866957a8a7959638ba94e564629f2618d8a4548c2e4c28ff5561e48e8b095865e692e9561e48e8b088de07989a205995868a78e36562932e56562c32b988de5e6836e0c3a2c238e8e364d6935e362a42a4d489aa92c9daa2ad8966867a036308901a))) (q (q (ReplayFast.packedGroup 5 0xa0428f0a3925e186837e42d4467347846533aca865f8461b1868a8a0ab9fda44292163479292385928e29789be33a92960a3925e79992368ac901a7578e763658ae20c48f8678f82527fc906b247833d385ccea4a58a8a0ab9fda442921634792920a3925e79992368ac901e3858ada5989daa47a897e1b88f620e0927a7e89069442ccea4a5828e49787862a282ae3839fda33da88a8284ceb2a2828e49789ce215a41a485861a0ab9f7290d9fda48d92920f08cf61b28e224a38c138838cb69e2461b0a3925e0dc91090cbccd633a42970c8a0ed0a3c28e4a4801e00f861a42d931a0cb91ea991828232e82950cbc7420cb461b777832d185c01e00fa47e1d082910f0cada91b432f0a3929248d861647a8c12442836a42d91460cb825209ea5d64a3432f0cb828e304910a0da90b618591ea00f8b3a18688520078b169008cde1d386760f0a17659951470a38e1e4a44c130a392924518e0630451470a3929218591ea48d914642d82ae467a03e4a351470a392920cb9216341861647a88521b59f364a38f6f900866e90c4ceb29fa6650cbc61647a92360a3929227388560cba47e2a29662094a41a4a3a5d638192950cbd0b648d832e4a3931a0a39292975836a381910a304d64e4a5432f48d828e4a488522cc8b3a2b6a40290c9dee32ba33e3808e367b7929636b8ff64008cfe0cb9eb63e387d28798f6e1a691c20f69145185c28e2ce8b1618786164a38ce2214a431185c03e2ce861e18592360a392922768cbe33a8c1248586be1799c41304c9da00f8b3a187861600782920a3861e2768cea4a48cbe1f883aa0a392923b786ee91f90b51f8c6466b0862618b9b7d119ca867f643c711983c50a3c28e4859e721f88b162ce8cee86d428f1f891ea79c928e0078b3a00f8b1630490b60a3825e1ae8cee3309b01304c7e279c8b3a2c58cee007803e38ea0be0a49cb51f8d8221f8906a304874248d87e241a9bba48583127c49e7a4a582521d3918a04f833e39c9eb67d9ce0a7955bbb1f8906a9078c130de90b51f8ce3a1d092360c4874e4629f664858c121da87e202ca8664a59f8e343901a382a1e5304d2162cc8b262c5802e21285be1738c12470840245187960f49bb97d9cb2600b8d1e0b187d2a3a86aa21285ce0fe5ddf923982322a91095f9cd1e5f8c2c67f656870949ec1599c36e41a531b2148252096a4024a351af64e8c366074fcb1d388dd3bac4620c0494b8c0816122fc6ea1bb9465210c746) (ReplayFast.packedGroup 4 0xa392924a58e3a186931a3e59112a31964e5f9897e36492a6a2f921e2af837a259a2928ae927e8c191c93e5c9be0a3929233a92964c6890238e8ade97a96660c4825a3648f9679d837a88e903a26d9105599c28e33a92924a5931a007861a00f828659957e3382a905599d64e36489be2408e3a2b78b322c583122ab8f963a19e76303825a88e83120eba3424369b2e1d38e0a47f531b240861a2a18ade42f908a0c4964e5f98d9243390a2820879e343a8494a5c61a49990ae00f801e0a192960de90614a5c25a2cc8b1630389869019b1626d92554a4ccea22aa3cd470cc2e1904ceb33a8372470528f26f8862873915f3ce892533ac37e33a915d49eccc27a851eb0e0903133ac77a1db8e16345914633a90a1457c37e0a38ade457861a42f831226f890236491e9457d15e0a3525f1b0a029457d146389a41e457a29e489515f4579237a1e9e55457d1460e09082a3f915e485e7d21b0859a7d751c30a3837e422803e007802e00da41e43b876e2b78e2636491c244489be0c4890247ae2729f451c3214a40290c827a32b8312a0c90e5462c77a42d51470aba435442cade3e18a1a96f50b73658c2e3754e1748982c6119461b214801e00fa40290c8cd6)) (q (ReplayFast.packedGroup 3 0x380a2924954aaf907920e2b78e9244082ae83483123658902050910a2af8ada0d5926605c89be8208aae3d5901a3a1a6ce795833e2228e0209492564c6e8b6360510b7f08e024cb4e93907920e05ea6223a48f5e3a38316364890226291094a4ca863e58e3a3609fc22af9292907828e2b789024c696668898d920c4a08240688aa007803e00d802e43b9f6644a56670a38f962a18e3a3609fc22af92924c689be2408ade22a903a0c48d920508aae3e68e863d1833e9b68252218a8b6441531b38ea33e4a5c8aa444529300d802e80682ae85687da0d5821a0754f972a18cea) (ReplayFast.packedGroup 2 0x191c6ba1799ae918dc7e2191862a18c86353a4da926a686826a24ceb6ef86827184aaf33a828e2b78f9690792924838aae41889022618d9221483123a4926690c8ada335a33e9fc91e6380a2ce49d4e9326f8f9a3e48f46402892636f8862)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3746602165178009931815),(2,276136600307031751799606276),(23,31862131337),(29,15147331832453),(33,12528190827145),(40,15832234676391),(41,3573019804157153415),(43,14593531357200),(44,25954172462),(48,12048634290823),(51,2143558378454864438410),(61,13764334262921),(64,13766483845257),(65,23129511976),(69,17209452206731),(88,11839114910340),(89,45162637),(91,8811239545853579),(99,1025201040685168336390),(102,3735817411837107844),(104,3500961728144154244),(105,2310108438961351193),(107,14250883759761),(110,27824827531),(111,1125845420372546715985028),(114,2310108301123416105),(118,14179607584911),(119,25814925356),(120,3718051850314391178),(122,17208745489),(123,8315624707072527),(145,12803069782666),(147,25146241683),(162,28501422229),(163,54101582),(165,17209448298143),(167,23398997036),(182,17136296487583),(188,40183944),(193,2310084147881922356378),(203,17139789556377),(210,10066995192540174),(211,2309813579994122501775),(212,9020485777829519),(221,11842326139436),(225,2309813013807095421572),(226,1515747497146862084),(227,4264467277848137),(228,10278584881795109),(229,10527968536323602),(235,45656336921),(238,12392635386500),(239,16035842445477),(240,33341933209),(241,31320001161),(242,4421283068725254309),(245,32125832847),(247,16269221449),(252,12530342776454),(253,15829952975015),(254,15828877659782),(255,4439649310553493671),(256,15829952974470),(259,4185540056966254117),(260,8174891275718697),(270,4185544318647553061),(277,2142998696647255413286),(279,13213634720287),(281,33471426198),(292,10488935200347663),(293,4582425770742852750),(294,10492234943714826),(298,4511881036657417882),(299,12805221734026),(300,16105367754923),(301,16103756617354),(302,16105367230090),(303,16105367754378),(321,501162027251140745240074),(326,3500503712831706249),(329,34422234825),(330,16447756654218),(334,8812490697269),(338,32132126375),(341,16449638322343),(345,16378903742094),(347,1783539954434531475089),(361,524773859735926843908106),(372,3465145071915053701),(378,14539545719369269),(379,6767926818665001),(382,1588263248642448392),(383,4294124750164023974),(385,8635867705732787),(386,12806297577106),(387,16655125670067),(388,16654588274325),(389,7472513133932185),(390,33476150936),(397,16791486146613),(400,14786272841),(401,3211774283601949204),(403,4265291905264178),(408,32931145365),(418,8953905079999656),(420,23129574037),(421,17626477186711),(422,25549431974),(423,195449),(427,16930540701334),(439,4474338760936452153),(461,4511354647482300075),(468,4511928665010229),(477,4474127646628019743),(480,8812489894425),(482,1681793287073035730448),(506,6768549871301271),(528,62227131),(531,8668230683808409),(537,44586800201),(538,17077414420),(539,15146926041733),(541,30657319109),(542,28506688132),(543,4115038294071675529),(544,33330098216),(548,13839371951271),(549,17551302418065),(550,15902841859734),(552,15833181032070),(554,51216927),(557,8743636986409),(559,4581578658222993973),(561,8671395412546198),(566,61180553),(567,45154860),(571,15970888681608),(572,8739563109429905),(574,6838846670838916),(581,31461054090),(586,22825624438796),(592,11759150581194310),(593,11757088458443790),(594,3970782156829040269),(595,11759150042456590),(596,1774244524733012934190),(600,8812546560177295),(601,28491950096),(603,54345361),(606,8988951872102047),(612,6802217978109068),(615,17137102581401),(619,3465180459479367737),(628,17212682106551),(632,23380214458948),(633,17211894345),(634,23380214458900),(635,23380213663764),(636,16797136956100),(637,15147331848340),(638,45665790489),(639,16796599290004),(640,16797136145044),(649,3665026609351733),(651,7588219999861902358),(669,16797136153241),(675,4602445886096491673),(679,4620459733508512921),(683,33474315835),(691,14539958832373279),(705,23932512403),(722,1021962346228863578485392),(728,55912565),(729,16310719302276),(730,8740386001479320),(732,26488166565),(735,6777925770106138137),(736,16042699105430),(737,8738251657244184),(741,15903245291158),(742,27835833483),(750,8777846450663593),(751,4439156316495236758),(757,33347178664),(758,8739490763428382),(759,8950045889560593),(760,4088752784299546),(763,17626476174052),(764,16317175407770),(765,16309915047562),(766,4530145099213014178),(767,28604511068208),(769,17273598334602),(770,13973452838538),(772,4511930544059960),(773,121516),(774,32945591468),(775,121485),(785,8949636802314815),(786,17615308259340),(791,34154060974),(792,16448965138063),(805,1792600738592054645894),(810,16861283575442),(812,917894696594267584400516),(820,17615308259373),(825,33350330548),(826,4294123298166959667),(828,28628559496),(842,17626477220583),(844,4168023892818996370),(851,13238136269230136),(852,6777925769841639991),(853,4439754863674731657),(855,16723306172038),(859,4620463864878051525),(860,34425137384),(864,67215513),(874,1187615010387600431993506),(883,13449243308649582),(884,13449243308649534),(885,13449243308645438),(886,17213191735),(887,2263840904057774496936),(890,6169173083887752),(894,17615309307949),(901,8953967874473014),(912,17556950855873),(913,7335878509758284834),(914,13273313110945840),(915,8811239533256331),(916,153353),(917,16042295403205),(918,146193),(919,219921),(921,3843903803834835594),(922,7154541660280456),(923,219929),(925,213789),(926,174877),(927,38307954700),(928,219933),(929,221981),(930,211743),(932,4293701090009443854),(933,4512337623281183),(934,10316311472133642),(935,5282237079677338658),(936,2365785690005681306786),(937,199467),(938,6766276462522896),(939,12805221734029),(940,8212343659765897),(941,1182883713795790499887),(943,217901),(945,217903),(946,2310108438961352757),(947,17138985554577),(948,3465321331036290591),(949,215861),(950,7365512199476358),(951,8326479899172),(952,211767),(953,28398357083703),(954,8212824830325398),(955,4512334934207001),(957,211771),(958,13238136269744713),(959,195387),(960,9024343474786969),(965,11795569483214896),(966,222017),(967,3501596492101915268),(968,14539542086849562),(969,27835835019),(970,23123008132),(971,2309508241847246856),(972,14868009003144),(973,219977),(975,213837),(977,217933),(978,219981),(980,211791),(983,217935),(984,1990149329749390343049784),(986,25320906621008),(987,55937205),(989,17213205065),(991,7444104811786046486),(992,2309813577722072733320),(993,14680279575204890),(994,310057506400483478959845398),(995,215929),(996,15102492040270874),(999,3501596492101913732),(1000,2292091427099270673),(1001,1178133293932367349105818),(1002,7569900604484),(1003,14784695364),(1004,15828877659791),(1007,605580923072842827600952),(1008,217969),(1009,31746601),(1010,25951535660),(1011,7588573698605486600),(1012,67218128),(1015,8670227166728839),(1016,8670227174593159),(1018,28640897689),(1019,52529829),(1020,16930540704391),(1022,40184980),(1023,15147331818117),(1028,1182883750150548782136),(1029,17143959761079),(1039,1691035664729001442320),(1049,4512343406452236),(1050,19526415823892),(1051,2300445387566697493142),(1052,520199608588817691063318),(1069,13449243297348667),(1078,45125676),(1083,1681505132091699915806),(1099,8422282870464655),(1100,27017948305),(1101,17213193271),(1105,17556937981593),(1108,99679809),(1109,4509107805773326),(1111,55318713412),(1112,7471477626825246),(1113,17626476174523),(1116,28506688137),(1117,25543127694),(1118,11757088458445326),(1119,1912738515754624289924),(1120,28635902581),(1121,2346201818696467950737),(1122,13449243297350203),(1125,17135757513375),(1126,7985440267849),(1127,28635902614),(1128,8743636987445),(1131,4582918419585228352),(1133,8743636204603),(1135,32927468164),(1136,17067974217),(1137,6854209963091357742),(1139,6133646054415400),(1146,13420736840216),(1147,14594748772981),(1152,4602378270831834166),(1153,7297072978272909),(1157,4508074730352169),(1165,8813155743287),(1175,11267803901881897),(1182,8738799119925),(1187,2996179136968223),(1189,14594752199764),(1206,3529349439524095696975),(1218,7444458927820415055),(1221,17548613347990),(1222,17625659028116),(1227,17213201937),(1230,3175539957498389006),(1234,14542092235481167),(1236,29222986342417),(1237,25140474510),(1246,17556939292313),(1254,3176379217596145193),(1261,4088545417400840),(1267,1995749392059266837137),(1272,15833585258121),(1275,109379711),(1278,100466815),(1281,8740318624148032),(1282,4582425151189889551),(1296,29712019103),(1297,40184853),(1302,7048439722725912),(1303,3825467605035296825),(1306,8740317004098064),(1310,34273574554),(1311,17138171851414),(1313,13416192328638543),(1361,1580335740439925515654214),(1367,1876599177239366724),(1372,17075375810732),(1376,195401),(1377,33470905520),(1426,34426681015),(1427,66945695),(1428,196431),(1429,6838846670840452),(1430,1173551304082955990554),(1431,2292091978465701401),(1432,28636441241),(1434,2310104793339424309),(1435,26130612778549),(1436,3140420720198703144),(1439,1903479537740120342031),(1441,33468264981),(1460,3609435556244918330),(1467,7755433907398788),(1472,14250881662618),(1480,17625661935813),(1481,110226048),(1482,4582425151189889678),(1483,12599998100115),(1484,6556823548625471),(1485,13449243307573807),(1486,8986886527348374),(1487,4475042307978357278),(1488,6202088480580111),(1491,31862131332),(1497,89456756),(1498,108068923),(1502,33476143764),(1505,51439006836),(1506,4602202692574348450),(1507,4511354645329827482),(1508,8175373657133732),(1509,8176061791425188),(1510,52769425),(1511,13484010922085914),(1512,2310141973264627226),(1516,17625662942825),(1523,7471479774308910),(1528,17624191794767),(1529,17140191948447),(1533,8740314044197406),(1628,4474619545753245726),(1646,8315625267027985),(1648,4475042307978095134),(1649,17213191727),(1650,16237696414233),(1652,25305976168465),(1653,7049266503930420),(1655,4584082397615973037),(1660,13217269096497),(1664,2365369278208000687145),(1666,4474445001523232825),(1671,2308837949382093338),(1672,2253678528049456635916),(1673,8775501788295826),(1691,4618591793285730828),(1704,8317831002759199),(1709,14592727389828),(1710,4185544333147001380),(1715,8813170436628),(1723,8315765930355220),(1725,9019451219405349),(1727,33350343380),(1735,28506688153),(1747,4617678648870463018),(1748,3212766661833941013),(1752,2290753359209211913758),(1753,16241730284053),(1754,4512337623284791),(1766,4403828865614538797),(1782,2309813579510258934922),(1786,3500891359399975558),(1810,8316798579008560),(1811,4294124130061024309),(1818,13280055160880),(1820,9020685474370104),(1831,6414432741911568),(1836,51143780364),(1837,64828052),(1844,26197713005076),(1846,26268053304879),(1853,56002412148),(1860,10280714513697284),(1861,23380216293908),(1862,13238136269205017),(1863,8706509853774489),(1864,8322989976095),(1865,5588619768545176086),(1866,25550470806),(1867,4476204769075349640),(1868,51304488479),(1869,25543124622),(1870,31452124827),(1871,42160649778),(1872,33460399240),(1873,3897948306243662481),(1874,17626474052795),(1875,27836125838),(1876,16383071298190),(1877,31998186126),(1878,17548074373785),(1879,213845),(1880,27017948296),(1881,13837221048980),(1882,5769118764633455672),(1883,8847113526539938),(1884,16248989638712),(1885,16454879108267),(1886,33073499286),(1887,4474618582875257880),(1888,57774737),(1889,217929),(1890,27019522705),(1891,4475677003494018184),(1892,8739491302920748),(1893,16248989610569),(1894,4474338206340382769),(1895,44862053961),(1896,6415121025106489),(1897,17073763356869),(1898,109264),(1899,27295045803),(1900,20493313791503),(1901,64828040),(1902,34276210359),(1903,32130567823),(1904,16455287541928),(1905,8670227170405511),(1906,4113487152125915793),(1907,8283473964521114),(1908,124653),(1909,6838640511356036),(1910,4620462759448760473),(1912,8811239537973892),(1913,17556937735330),(1914,12389946041479),(1915,32932193941),(1916,51304524910),(1917,3284824958128168584),(1918,4476100595728869524),(1919,17625667169945),(1920,21381067406),(1921,7614145051569800),(1922,13219285524139),(1923,23124581002),(1924,17626477198519),(1925,26759229106),(1926,25543126155),(1927,17625670855349),(1928,17626476948149),(1929,25550470809),(1930,51036356212),(1931,51036088385),(1932,17548613347993),(1933,22076165223991),(1934,13081309175465),(1935,29039080084),(1936,34283548319),(1937,17625670332599),(1938,29032788628),(1939,34426712766),(1940,34290893499),(1941,26268053304887),(1942,196477),(1943,8742966166078),(1944,32916668983),(1945,49114783),(1946,7755433907398793),(1947,13081841052814),(1948,65383105),(1949,215893),(1950,33461973652),(1951,195413),(1952,12389946037892),(1953,3665026609326088),(1954,5849088813593),(1955,17076103705),(1956,4511998995900948),(1957,45664479817),(1958,213885),(1959,31192879752),(1960,17076093495),(1961,13449243308617247),(1962,13449243308622391),(1963,8773990497479318),(1964,1002989652964207610588190),(1965,211839),(1966,1959072183070367490191),(1967,21380014731),(1968,33468265108),(1969,4476809653808687),(1970,25549422234),(1971,25952075418),(1972,6838367380127385),(1973,26268053302831),(1974,33460399252),(1975,51036350523),(1976,4494221511301360290),(1977,4602202692570930850),(1978,16317849112744),(1979,87359610),(1980,1154290462286006700283014),(1981,16797136956052),(1982,26268053336686),(1983,17556546614943),(1984,14591654439565),(1985,12392631184013),(1986,8989294401258658),(1987,9024755788758678),(1989,109379706),(1990,7614208122626703),(1991,3898474558921190545),(1992,1792492405703832046724),(1993,2310108438968174648),(1994,108068986),(1995,100466810),(1996,12390349482628),(1997,4511930544058393),(1998,25953123990),(1999,17205419656858),(2000,17623912873540),(2001,9024756325629594),(2002,9023443391261257),(2003,3500504126354689156),(2004,16383070516878),(2005,30654171797),(2006,1107159247597303021520026),(2008,13238136269738552),(2010,13766483585673),(2011,11056284949048885),(2012,34274623126),(2013,4512343271714872),(2014,26130613072469),(2015,24606225041),(2016,4298139150070796),(2017,26268053302815),(2018,45801864820),(2019,213819),(2020,8953892301238297),(2021,1127379273013450795551),(2022,34274623129),(2023,17626477228734),(2024,33338787473),(2025,34425137303),(2026,605636461462897669206064),(2027,45665790517),(2028,10913279717174822),(2029,196465),(2030,99680331),(2031,7261679217876618),(2032,67221657),(2033,219989),(2034,14252096446097),(2035,917765533356060573241478),(2036,7332185676788369),(2037,23380213666324),(2038,33074284182),(2039,2310108304486998072),(2040,1182775521851622846512),(2041,26130603341365),(2042,5912387943879447048),(2043,4619862278976612937),(2044,23376455567380),(2045,8388202044153503),(2046,45673130569),(2047,34426678943),(2048,17077398041),(2049,13238136261865001),(2050,2310319751359134776),(2051,9024754719489166),(2052,1921962380580056539790),(2053,67237529),(2054,25543128217),(2055,27832180383),(2056,215881),(2057,6203864451407401),(2059,13484419343478832),(2060,29031214101),(2061,28673233711701),(2062,56729803),(2064,4511995237001748),(2065,2310143833533370456),(2066,2310143833530216533),(2067,6777925769841634857),(2068,17488089819840),(2069,31763017),(2070,16384415342282),(2071,25144671886),(2072,25144671889),(2073,44581297732),(2075,67236572),(2076,67221705),(2077,6380489240038536),(2078,33468265096),(2079,4403550420481708213),(2080,14680279575991322),(2081,12875151531686),(2082,22967090191942),(2083,4475042723247745594),(2084,4620457456883245129),(2085,14868013200017),(2086,31327619716),(2088,26268053335102),(2089,14313148390925),(2090,12956659001350697),(2091,44578125324),(2092,17144223951465),(2093,17143955517033),(2094,51304526398),(2095,17625670871193),(2096,4620463715187466313),(2097,4511925306425903),(2098,2309720447727211590),(2099,5049280108932901896),(2101,31714250777),(2103,174925),(2104,45789254724),(2105,7332597994431112),(2106,17077414425),(2108,34425131207),(2109,13449243308651087),(2110,26268053306415),(2111,2783832318948374),(2112,31729981457),(2113,9024343208465033),(2114,34290891963),(2115,7049264363806857),(2116,17626476148383),(2117,51304526415),(2118,7047339143139972),(2119,17142474166916),(2120,38273061900),(2121,34288004767),(2122,34273584287),(2123,66974452),(2124,2143793094707680462981),(2125,605636479971939107771462),(2126,605636479688952568639001),(2127,2310108442726264852),(2128,66955969),(2129,15147331807813),(2130,2143431396337335214212),(2131,14539958832373262),(2132,25320073764912),(2133,8177644761321541),(2134,29032788616),(2135,13484006623171610),(2136,4494115958587740834),(2137,26268053306423),(2138,14866129955985),(2139,17626477228782),(2140,16245750538285),(2141,22722979985),(2142,13238136257932841),(2143,3500961729889246852),(2144,44857597513),(2145,28506688141),(2146,14539542086852122),(2147,27022144148),(2148,44592570380),(2149,24201998485),(2150,29039080072),(2151,16383207118025),(2152,17213189663),(2153,17556546616507),(2154,1201753501491362787572889),(2155,3898158517912150148),(2156,17281938999476),(2157,33484276407),(2158,4511579423663130),(2159,33467740819),(2160,32939020485),(2161,33350340276),(2162,17075374756020),(2163,28392169174559),(2164,16447354001037),(2165,23380214458905),(2166,4205462953214157449),(2167,7982888817164),(2168,4511582111954463),(2169,13449243307570735),(2170,17133872688273),(2171,1425710002177061910),(2172,8813161785909),(2173,13449243307572271),(2174,5851912376852),(2175,14595412521561),(2176,7047339142091398),(2177,8737563386861593),(2178,3284824958128164998),(2179,13238136269744696),(2180,4512342869046815),(2181,27025822361),(2182,26199333828151),(2183,4473986771303296052),(2184,2310319753499799065),(2185,17556937454225),(2186,4511930544058388),(2187,110163060),(2188,8949357888204312),(2189,8951423499038292),(2190,45656347156),(2191,8949356814462480),(2192,2092772303756077068),(2193,7158253234184),(2194,14867740567176),(2195,8177095005000337),(2196,8949633556180527),(2197,2347210625015013240895),(2198,6556823548657215),(2199,6767929773030943),(2200,32928516757),(2201,51304497719),(2202,34409627278),(2203,4511172749467206),(2205,8598063376792629),(2206,605636478914483663171097),(2207,1755309488708685176911),(2208,4511847916963968138),(2209,14250479009434),(2210,99680315),(2211,4582706482275209780),(2212,67211921),(2213,8330916687897),(2214,9023986703067156),(2215,17213201985),(2216,15969948344968),(2217,13286388870289),(2218,4583128282420783183),(2219,4583130487890435668),(2220,26267917517371),(2221,17624980324468),(2222,13286388872337),(2223,8740314044999705),(2224,13080230441617),(2225,9023992340211774),(2226,22967090191886),(2227,8813154168373),(2228,8326480686645),(2229,98893940),(2230,4511930552201272),(2231,25953123987),(2232,13287999485070),(2233,55980602388),(2234,49888915),(2236,25550470798),(2237,7259957204163206),(2238,3500750621911618697),(2239,605580922509342982828073),(2240,15147331820165),(2241,2292126612279553583),(2242,2198916836179791387780),(2243,4403268670215762066),(2244,4403268670215775896),(2245,17075377134260),(2246,28621730383),(2247,51438722633),(2248,8388131031955086),(2249,13463399520575049),(2250,4475326264253695640),(2251,32132138670),(2252,37558921),(2253,3627838775069319818),(2254,4474125584639224344),(2255,131285),(2256,38129644564),(2257,14592727393421),(2258,16448965138603),(2259,51439009396),(2260,27022144150),(2261,48050709),(2262,9024343484254936),(2263,62773988),(2264,26267917808238),(2265,32123213455),(2266,16103487917711),(2267,8737565272240172),(2268,3356740709502443052),(2269,17625670865049),(2270,16447352950415),(2271,6766277557256208),(2272,14872047855753),(2273,8950045894310976),(2274,2346093309130715192360),(2275,2346201817042747686455),(2276,6768202503454263),(2277,44849454606),(2278,7259960421178920),(2279,31318429321),(2280,12530342776457),(2281,15828877659785),(2282,7048439326118534),(2283,28398210555406),(2284,1903479536090854473231),(2285,12530342776463),(2286,6556134204797996),(2287,31320526473),(2288,8950044010512415),(2289,3826102573792002078),(2290,8950045084254239),(2291,13426107645983),(2292,15691170269833),(2293,31317904009),(2294,3356741605425482884),(2295,2345840541702659268140),(2296,4582214040905596432),(2297,1201753501491362787572886),(2298,2310107472457124889),(2299,8737565274337324),(2300,12956659806657041),(2301,17626476148399),(2302,64072261),(2303,1995748864086720979598),(2304,55937172),(2305,11429253657),(2306,14321486209675),(2307,8951425934359621),(2308,7472512969771584),(2309,16930540702879),(2310,8986886527348377),(2311,33471426201),(2312,17552508808857),(2313,45775071244),(2314,4512343265943066),(2315,4620284494132324920),(2316,64072388),(2318,17480965217871),(2319,8739494385734168),(2320,3897947000169374865),(2321,17482581367950),(2322,34145666705),(2323,8319481065548361),(2324,15969947570841),(2325,4439156315409164937),(2326,4620461520215697049),(2327,25140472974),(2328,15833180768905),(2329,26199327809584),(2330,109379137),(2331,17072014067353),(2332,17626462249135),(2333,17556947698329),(2334,99680383),(2335,48050836),(2336,17624191794798),(2337,17623898193965),(2338,8813170715758),(2339,25953123993),(2340,8951012270366371),(2341,7982888817197),(2342,25305976184368),(2343,8316999643206156),(2344,25305980640816),(2345,8986336368877201),(2346,24607800974),(2347,27967176334),(2348,57777865),(2349,8743636206142),(2351,1182883712145319038011),(2352,25144671894),(2353,8743636206139),(2354,3717521260913914910),(2355,14595554095751),(2356,4512342859349006),(2357,4512343262002190),(2358,8743630961717),(2359,17546996429457),(2360,14661586334353),(2361,4264467277845062),(2362,11795575534034992),(2363,1182883746090051201562),(2364,13766481484425),(2365,3898442266404266632),(2366,33065617046),(2367,7472305213336128),(2368,8950049109503552),(2369,32927468181),(2370,51036353077),(2371,6651825392858463244),(2372,38285647884),(2373,4403831068123245136),(2374,23129522737),(2375,5921439215804952),(2376,11978433175173),(2377,4582425417591062586),(2378,4509107801316878),(2379,4511579827105840),(2380,22076160778288),(2381,1182467938349742845999),(2382,13414058129674296),(2383,15146913442949),(2384,11056284949044781),(2385,7614145052086377),(2386,17075377105061),(2387,7048441742037636),(2388,34283291323),(2389,17626476151483),(2390,13449243308357151),(2391,4507868166117914),(2392,4475042306634838036),(2393,17626474054331),(2394,16933634019990),(2395,8388202044415633),(2396,16386971754552),(2397,26336771502677),(2398,16860475116164),(2400,4511930552193592),(2401,8316592152140329),(2402,17075360851621),(2403,8813170452542),(2404,4620427987389579368),(2405,4440069733091207334),(2406,4259572931163869733),(2407,8319476778954793),(2408,17479755691560),(2409,2310108438557911572),(2410,8949360035687976),(2411,34291155639),(2412,4583130072620763672),(2413,8954112449541300),(2414,33350343348),(2416,33350342324),(2417,16108462350986),(2418,121575),(2419,33348244168),(2420,2346021459751724148761),(2421,8812355679764),(2422,45665790484),(2423,7472853358531156),(2424,16933632420999),(2425,16241455553041),(2426,67236560),(2427,28640880772),(2429,7614279934628007),(2430,8953906156891316),(2432,32805064869),(2433,8314800612336173),(2434,8315628489306157),(2435,32930869896),(2436,16655125145237),(2437,34157218490),(2438,7297001305481864),(2439,17073757835401),(2440,19661703626254),(2441,3825607232395179032),(2442,3429292609877126290),(2443,17069320000163),(2444,8104935922938519),(2445,8951423231914613),(2446,33347178691),(2447,8953901983034518),(2448,8319478396932137),(2449,33350321844),(2450,1116640115896412990937226),(2451,33350314147),(2452,22967090978895),(2453,7444246649590816282),(2454,49901219),(2455,4265295268322889),(2456,44849454623),(2458,6451201851085448),(2459,17074301029576),(2460,17480565716544),(2461,34156423872),(2462,1182467938350410781215),(2463,55942801),(2464,55896645),(2465,27836125711),(2466,917756237926429680013444),(2467,1584025812222600854671928),(2468,6450858252650632),(2469,17626474054327),(2470,14321487286895),(2471,4439754863674733206),(2472,3465177981416931344),(2473,9023435875310097),(2474,15146925762701),(2475,12875151531689),(2476,44611969036),(2477,8806708552206),(2478,8174685519946376),(2479,27835861128),(2480,64072340),(2482,8987161402359450),(2484,28604509495344),(2485,3665232769356356),(2487,27702154890),(2488,13238136269210153),(2489,3970464051667959832),(2490,3898583416878469252),(2491,8812355678263),(2492,34288006839),(2493,8175236217655944),(2494,7050091137651264),(2495,12956659001350673),(2496,1774172394703680467472),(2497,25305976167953),(2498,23380892887625),(2499,12956661290934345),(2500,26267917508127),(2501,3825467600864838201),(2502,13238136269204009),(2503,1774244517161117179423),(2504,15970888650821),(2505,8812363819593),(2506,4257989643979802764),(2507,195441),(2508,26157995040836),(2509,51058638917),(2510,603190032626888250019619464),(2511,1206199491883191401016985),(2512,52769415),(2513,51036334645),(2514,7330463521511048),(2515,55939729),(2516,14785006177913870),(2517,1182775451479786942512),(2518,13357122403993),(2519,9024265877776440),(2520,17488090857625),(2521,6132545448337944),(2522,17548074373782),(2523,6857167299597082698),(2524,17556546614959),(2525,4582425151164939807),(2526,26130612791867),(2527,24333586565),(2528,24337789573),(2529,1995533114481296093841),(2531,4511926109632055),(2532,2106899606564697879188),(2533,1163550204336611122025092),(2534,7614419918201476),(2535,20574184069),(2537,17488085876881),(2538,4512343405915679),(2539,6204082578069637),(2540,7588573703044124760),(2541,74776698),(2542,605580814634194384466454),(2543,16317309628629),(2544,4582213080711978536),(2545,17486880005263),(2546,99674171),(2547,27025814161),(2548,99648059),(2549,8325814850116),(2550,33468270233),(2551,8774124707282998),(2552,16861284100275),(2553,17556951365295),(2554,7611458537466001),(2555,1002943681208161340304530),(2556,66974428),(2557,8953896057466412),(2558,57750145),(2559,28367202948),(2560,12805221734031),(2561,4492422150445411471),(2562,14539958843383887),(2563,8949361646300724),(2564,9024747865200287),(2565,4187445390393037476),(2566,23666706056),(2567,13836275226760),(2568,14179604701327),(2569,17006657655476),(2570,4115038294068507284),(2571,10947106513543),(2572,2309928664916847130),(2573,17213201993),(2574,27831131807),(2577,7048439326121609),(2579,14784696900),(2580,11429253652),(2582,3898476965178192529),(2583,6886012574026465851),(2584,100466747),(2585,11052161374640666),(2586,17077676617),(2587,66974325),(2588,17626462252697),(2589,109347387),(2591,4512335741351479),(2592,8984613942538896),(2593,9024756330101935),(2594,100466241),(2595,8813155744823),(2596,33325623),(2597,16934710119574),(2598,4257778537478040204),(2599,17077404219),(2600,4421740465164996758),(2601,532949359870470989999062673),(2602,13484358273621549),(2603,4492422150982280337),(2604,17618139963025),(2605,9024338508722836),(2606,4492423457056567953),(2607,65386689),(2608,34290890399),(2609,65380545),(2610,109185),(2611,55460798025),(2612,7570571694612),(2613,23376455567385),(2614,25144671897),(2615,41759380),(2616,13414058936556606),(2617,22825621543441),(2618,24607800977),(2619,8948669620978220),(2620,6062176698646040),(2621,293118359199330690383776790),(2622,34414080657),(2623,17133874262673),(2624,28491950111),(2626,28491950105),(2627,2783833396887066),(2628,8777777462477492),(2629,3429151252303135903),(2631,8948670699469868),(2632,28506688149),(2633,17626476932783),(2634,66975481),(2635,17625670865109),(2636,8670225161075864),(2637,2273315703342698146962),(2638,17618138128559),(2639,4150115391020027529),(2640,1163698193218020208349828),(2641,17618139177135),(2642,17138851086992),(2643,8812355682871),(2644,40184968),(2645,65372827)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s37607,get4 s37607 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s37607 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b850643c828e3f9912a1449101141c372476850622a8fe649d450722a828e26183721418ada499830e0a38ade3628902820901a3d58e9730ba08a2889df1141c37223c828e47a921238085068f3a41e760920e3a59255484e06e23c51eba2f88f1476c37202b88aa48b4fe723c8b322c98d1638b91669f98c59385c7f684247e30519a710a5ce160a5838202b905a1f8927d385c29623c828e2cc8b262c58e165938e3a3148c0e3f997e24204fe7385964e02b8fe6493837a92390cd3f9c28e3e6ce0a4cb4e1741880ae48b87e23e6429723c829602b8e163f99276a30922d3f9cb162cc8c0e02b828e2148b265938e3a4938c528a48fe6818a43a7334e1702b828e2cc8b263728c522c58b323038e16818922e30b91d9385c9862c58b323038c2e47a8e16476922d47ad1b2476ce3a9204e172c58b322a18c0e5f98e1626d9ce9385ce164849147382a835385c7b23858d8a8c14e1749587c672e42970a38296144ce268a7429723c80ae0a3829645185124298e2e186a29248fa40648c451347a88f10a5c8f202b828e2cc8b262c5802e4938e1619e8c5281884022618e2630391da90e85861df9d0a73aa52a6f39cba2ba85120a5873a6f951eb81891e94a6c18a30d9aa94a5cc2e3438dcd4a1cd168fd524716fa94547acd168cb9efd2abdeb689948f323c80ae4918a8a2ab911a0ab9e667e6a63d2abc37222a926d23cc28e2ab90c623c926e7e89286901929a8cfa142380a8364ab4aaf41e8aae0de90c5450c3228b84aaf41e8aae0db91192abc0ae49187e300d802e4d5a8da07540af2ab87e202b914238292ae59388aa44651432ab91420f09142214801e00f91e9450caae1f883120a3910a4a64bd3365a0f51f8ce1e0a380ae1f88aae4508bd24a5964e850836a44452970c48852007803e47a8ade4a551432b783c20c491424a5e42a4a9514359392952f4c85242fa43232b9ede3648ff67ada0f685090cd1f8d1420a3448f0c49011101d64e7b38bd102bcaae02b9fa212380ae101828e1f883120e08e2a2a0965a65d927d596cade596908165de4229e390515e8c69e88347e310187e24a4c382259528b0c48142404815e30399751f8c4062ab83c21f8527f0df9031123caae10180ae7e8848d462ce1a46250b3171875d3e5c2c69da40af2ab84060a38852007803e3e580ae42c91eb900a43219b828142cc8f20df90b290f90be222898e93951e70a8a7b902bce260f080ae4a691430c4910b26f90133648ade24097a102bc8562738a8a90680ae484a78e49f40af21589ce2a2a41a1c1898e2998ba2404921e1b2837294d9112472880a0e0917606a80ad404ca8a007803e00d802e3648cb68118cf634183727f682ae43b4f971018aae0a38f964a192ae386a31e4624f971018e2a2cc8b263148aae98e828e2148e3e3648f964a28ba27328fe78cfa40d3e5ce2a8ac8c2e4069d027a68ba28cf9f7a49f4f8b0df90cd2f4c2ae98f4bcb06a9e0123cc37e43147e30df91e9123c38241e44071018aae387926d101c8f210191422ab926e27388561f8848e0ab8a8a7f6a41a33d83c248392661b48c11123c48e2ebcf9a41847e312387e241848f3440848e141c36e418448f1018aae49b828e23c848e4408506117926d123d14249b828e2eb8e027e8848e2e992564838a66222898e85e8fe67619fea22c80b642b83c29044baf450926e214801e2c98b1600b838e8a4a33e42b92562f480fe9048bae02d9a0523ccaae49b9276384828e2ab926e49d8f8a33f8d961018bca23c82ae2a2925698f888a2608902a3aa13630e91b12f2c28e2ab926e49d8406450801e2cc8b262c5802e42b9fa22f28c522e98c2e49580fe02d9a113e2d1021179102141ce020e3a3cd123cb322c9a8ea316a125101caae0a3910a418840642b926e2a29f7e0e38e0211791020ab8f9698f438f360a2928cf897e49592662e8838d122c25a975440744290622ab926e6a28aae49b840648386d60a88d061c191e629b910a418828e2b78b3200d848e98e9256222848a12f81aa14192926648f89122c28e44290622ab926e29b91e6101920e1b5848e495888a98e82a22b7848a46c81aa16e850615783ce4049293380a269404c6d60a88d0629b8f8a8fa99821c2999d141c76a20292763658e12404448b49b920e341828e2cc8b2600b85021008c5a122448f2ab9fa1122cc362b7a63a4959be26f199a6222898e1448a2e9d44407479910a41884062ab926e1c1828e2cc80362c99292229898e98e9a8aa3a91b212f8c5a30d9be27378486123848a07785c670885066a9821a68482e27205a93384845d6a2d10265fce1e1175823900a26290c56670c5a1ed4a4d2562ab910a7e89061479d10a4188aae49b8ba27e89255442caae1f88f963e6c37a42b4f9749b89ce2158a8a906920e3418f960f08d924998cb62978e1e8114f972e78ba291492551f8c28e2ab926e49d8c2e365a3624068b322c98c520798ade00780360c4815e240814265f8f85) (ReplayFast.packedGroup 6 0xdc9232a36937a49593464d7876e795902a3c6a51a20d525745a91ba04190da22988de0dc92324dea8da8b0876a49788de3c18f0a7ad9e9a899a28a5e0523345a91ba04190da237899a9468baa324916e3ed957e7ad8e16899959545ac38245a51d31f99ead45be4669f4516b46e8106209837240f91d245a916e55ea8ba1d951d34368a96347a8ea7b0a07a35e825202a8baa2669e86236a432563503f40f9341472c9b283951bb46ea12e47283820dc957a7df92e9472c8de0dc95961e1a88d46ee12ea3fa8da46583824d793421e188de4d79342a1f934546cd7aa30b97b944ae3728f79781153c54ea004e572d58e55424cab22be504711c840a04145a714285a535be5ca7ba4c5754f8c2e54b4b3308a822213f4b273308cba5ed40bb5d68cb65d5407f01f81f202e4b1769784ca6f5487721d84d21329b4921dda361319a41216cfee94189f1215c6f61b29551214cb0a2c38c551cecab625a41d3009803207447371ce873500dc8768708d6d00bccb69c2401f00b91d22c58b3230380ae00780362c9923226c89aa411815e46e8bc60508ba269d402f2c58b32303802e02b8852007803638ba33e97a91ca26c89aa057904646e8142927402f441904600b837a424402f441802e00d912a074925646c80b202b88562168b322c98c5625a89aa46ea01a2afa8be91b91d281591c9495d1060e0904548cd1d202b8856216896a2c98b168d792327e88bc676591b948cc01e00d9046057a101063c51e06349535cc8951487ce2259a4bd33848bd10e2ce1283d40a703180a5013c04e0e25213298a8d5480ca728e051ef386973547ace2e79351df298a1d5476ce067be4c9b326a82544ae44602b510791280ad04cc1329b74c0b04c8c092c7c5463ec8b1e8da50f3825a78543bce127ea50e71fba73d437cade99550d3261a52942fce1292f50af2979f253f3ce1e3f350a705fa6b53e2ce069634ed3384a4d5369ce1e9424bb738aa6e1274cada9aa47931e48ed1253cdce594894d1a1c682714409f100809e771455b2e28462a4fa3bd115cd1a2e2a375114cb0a2c88d1a2eda92e33b444f014816110ec25a534442f36989d110ac4e2059442720480b22084423156a379107c1aaa00441b70f8686717440f103841a115844e11299e5106c40e6789ba21149bb1103c40e106841e10899f5106c40e67a842e6ff440f106842a10999ed102c40e1029aba106842a6d6440f103843a10c84426e9440f6d09b3e1139b45102c40a105840d318c3a28ba8b3a8f684ae00b81c223e4baf2b58a420d64b3b0e8801200d812623e4a57a0084ae0c7835d27dc3b619d498b2a480e20bd45531548c6125ec2c698a453f389878e83e450731389790d9cc4e0ab880a073897a0d98a467d4438f2a5a1590a5c29201082b2399428f9fe845d02bc28e0a580ae14183720db836a41890ae1178e020e3451329789be2b7888aa3d450722a80af14f80ae0a58506144898a49390a627da0ea48f49f702b853e0a58506144898a49390a680091de2148f6d262d0a6593837e48b453f1419e660a3829614185122958a3a34e89f614f964e1f190d23878b3a433898a40c4b3b2ce922683a921d2cec6d63418e1e8a592a6259898b30b898a89f453f27d853e1448bad27dc53e0a3829614185122958a4e34e9fa2818a32e7bfa43a27d83de49549f734e801e2ce803e2c590de33782861d091ee27d9c9a42886be42649f747b9c9a0b79b3114fc2961448f8a14f8e222098d3a38f88520078b3a00f8b168cf828627d8cde90b453f1418a5629383222cc8b262c587fa869835e3168c0e14f8fe73f9882a20c9c0d3f9dc0220b9c5d295c5067dc8a553e2c6fa1b290a1295c506144829634ea63e2958a723e29f3a74a90ae483926649d876a5974f8b0a58d3a141a63e29c8a561449d2a1da8e223e2921e42892261bea0093e2c76a2098f8a1b28e2280289f70df90bd144c5060a58d3a0ab851227d8a8a3f949f71419f9a144c5060ab829634e80ae2cc8b162a29fda27d922e14492020f086ca388a6ee48f451302b924e0a589f648b85120a34f5b3d6901e8c949f70ab8a8a7f68d3a2ce8b26593924e34d83c291f923e094886919cc9f219c89f5437df3a28e90d31d089ff214801e00f828299189fd3f9de6698f4f8b3e29275273c9ce7bf4ce384489cf2939f71141c506440829634e89ce0f0837e42249cf0a5850644080ae43c801e273803e215803600b91120df908a2a28ce21b286f61b890ee43490e6906a6ae44a90de1e3a4b5338c50644091120a58e220df908a2a2801e00f803600b88f244aa4229bb90ed23cccb63888cfe5e89e2d141c852141911290c8b3a2c5829634e8ce202b874243c450727680ae43c829634e828e0078b322ce80362c5850623c91067e8903a05781423038cde32d9a7d23cccb69974507308850630b9129141ce369594297141829623c8fe602b90f2794912a0a38b322c98c5230b9e5244a8e3a2cc8b16303a4813f9c296)) (q (ReplayFast.packedGroup 6 0x254837256c49532418372568895256da4c693895ad241d5a66069a92607424742c9f7e0398a8a091a1760c082b2199a209091d1ea5e39f7e0918e3659442472548246241845d254c95256895a656795b24879599091c37260641232b18246045812208b578f03996c72a2a15942cc5ce42c54cb7df97da2a280e60b5a16a17395a285d82b20aa90ba8829806438980a3819f8640686667a68da65f150e301ba142199829142ece3a8898426212508f26884293a6c00e17383b688242d702ca2ea46a801e25b97fe0b5980679ca8c6a2b980226d949a90197f90b5c96e5ff964e6028e9a8a497fa26082d53a6ce02845a31a362901a80d9801302c2ae0bd4a2f02ca01922cddf27ed8c7d0b5ce122e88cfe2b88a662228f5a3e3a0227d88d4a7fa88b232b80aa217a43260089be28b829a0b5a9525264877368873d133c8766d79bd21339a4d1ddcbbe1a944b71dd95ee1db96050cac4b630284b20ca8ad538cdd3a5e349535cc895238c87961eb95f538ce71e57746f31b19da21bc86c253a4d9b90c9f569b04bfb3898dc5242c12607546c71b1945676894611b1c6c65ae86d65bc46c71b19da25b144472d1844674449073878e26606442b2a98aaa7bb892d0e4ce1e268a28a050900a3d2a33e24d892e241890a3878d3a0e49a826bf8c166a1874e45843930798c1e10a816613a84f270c9bee1309b9e162859e3a683912b2caca2aea05a2bd4b633369ef52d3c9b295b46e716f823d191ce1e54e428f5f8828e368876216b84df38da4710a3d7e2137828e1f5a6590a3d9a613797e20a3909659390e10a3d9a6137a1960e68b1a0e997e20a38d9a19189da33b8635191c6e6380864685090b9191c3a609586468cf92191b9c3121b982560e683a638d9af66b146e7423909e42e87962d8a831137d9a66a6828a1b997e20a38aba1378b4e0da8bfa5399d229fc95392fecaba0988bfaa2f997653a4bfb3308d866644b4f0da87d638d8e323398b4e09894aa54e87a232ea2c52d3cb4e52a953a1e88cba6c24b4f330a2766ce87a238794ad137d9a66a686e65f8828e53284de5938e3250d943a0989975137d7e253299a66a6828a1b984de366825638d964e38ca6965fd8ce66ce9ae23878c764469b2a6c88b4e2fe54cb6699a9a0a286e65f8828e3688d9a183964ea4a9a89391c4fe41146e75f8964e66997e22ae86e66808e1e39146e71b999a65f8828e38d8d862ae9ac28cf9d825329af327994c16b0c36a9fca33e574848a5735a030da9ac1391e8be53346e76699a1266999ea50744df66997e20a38d9a3688aba15c9aa61d8884613b883a13785ca17084e66ba860e6809b163688d9a18399a65f8828e1b99af26cf9c4a188862a3919b8d6cfcda2366860e6dc9c3a18c8e4671946e747386e670f85e6525837a4d95a036809b326bc91ce6cf9c461b9c6b61b994956cfc70a6d35b3371a9b921889c51680da129fca072566954e0408bd66bc9a016c5da126b05af31e887964bd837a5085aeb3668da234ba5969a58b920fe80260b2a9356b0ce1e9fc95d16aecba66784e472aea7f23915aab29ca30d6a9d64e5f84b6f2dba8156a6e1425f85a8b33997f66a2943a50da2d25085a8b0959af26c086ee6d850e30da90e1690d54e0da9449684c36a681c36e4b059eb0de92f1679c37a4c359e394e9edd669caba59697e1664c312179879a1c399833bd8ff63705977387a5d5189db821899b6d5f8cda21d657ab098825654457a30049e815dbe37e0de97570db94295cdd61a59ac36e4f9565f952a60149fce1e59b428fa4a927e3688d862ae965e63c985a32e8e1e36e900a4009fc63e39fae63b828e57d8da263c8a723688ad22ae8afa51e8de2625a01a74694f10a3d8f20da94f20db828e4f0565f5978da22ae964e59695be0da94b9597caba5968da2361965e32e8e1e36e900a7f19fae59a964e850960159acda20daa14253f565f3689502593836a5814e478508ce538cce32366a1b64cba911000ce460004cbf30883dd097c6ee0978cbe6c052a74a99e45596ce367f04b572d58b5227c565321285ca1d8557f0dc95d14d1c88a2eaa26d4cbcd162a1a12e4a9cb5235f527f3689257209875946ec51a0bd516b29c9df9228cb8e228503f29f9df91d5c31272c9edd0ddc8260dd8e161d7437740f916a32b837649587567a883725d8a06255e4757495916a40f90da32b88dea3a9ec21d5825278a900a4019fc63f09fd60dc91ba563525740f83765e0a0620dc95950ddd03e30588261c1837615ca51aa3f9f7e2058fe51d5d03e7dfa5190ddd16a32b88de40f9ede4018fc24029fc643687567a891ba7a5976e2668c927df837546ed03e436916a2a58ada33583ca8cf9daa359897e48c91ba041523303985ba11f475732b88de7b7900a7f187062099e965ee8cd61d5503f2a5903e3458e2e436a7f22c088a62ae8dee31389b940fe8ee48c83720e0903d48cde6245a51bb2378baa324516b45a91ba04186c20e090da22988de) (ReplayFast.packedGroup 6 0x634a47e866a096216822a987970e2eaa6413bbe33e76a897e38090b51cbddaa25fa33e38090b63bb8ada9d39e72187967a76a89b28cf8e0285097f65fe990e1ef9e661cb9636317982e1ee9cb95fecd8a8a28ff67ad8dd673687aa60ba8ea58d57f779c9daa26c95323bb8c3260ba8ea65d472f1d19e7218797f676a89b216fa74e2b6967a85091061cb97ad3bbde7276a89b225fa33e38090b654c98d23bb990e5fe8c3260ba06265dc36a58d57fb76a89b279ca33e380897e42d98d23438d8a9224a9b84d8a9a84e50b730b8d8a240930a3ce8ff69db48731ea90b51cbcada27288727c184ce1cc872e274c1322b548735a48ada90089d29b0a5ee21c84ce970a1c61cb81327d643070c1a6c24809d2d0c1cada29c89ca0c180163ff9d2e6aa43077c182827cc84ce092883e1cc830618d57f776a89b22b68a729d389ca5f1cfee01d965e900979f90c8b2e32786355a8c076216a57a280569b85aa1760aa969709d82955a4cb1a9938d9942fcae23658bd2240979e42f567b29ca5ba9ef8d99302d0023694b6730d83dd2c9ca8a302440f102840e0168b6502ecb2602e4063018805608c567708e805208d567300ca3454ccc9ca8c09de105ac11a783400f003802205a4b5398994f500cc0322d4528b006803a0a4455b15686a50bbc2ee9ffa455473ce760cf513b85f88f915be8ea15b81aa9eb4ffb0f689793ecc2b678e83da98a86aa0929cb5116c45a70343bb0ee86929e74e93266886224d4e570de93a1377c312377412f12ba80204b8355377cd9612187a6857a1e534cc79e1ed95bd33ac262095953d2c5cb167004b832e097c61e797c12e0c7a61ec98412d4c01605a46276bd86266b14a9f1889c5518ecb962e0840918bca9e18e9ada18b9bf118ec63a1889ad52a7db566d49ab128fc0126ad445b6e184c66f743bf11683bd214ca967914687240a1f918fc79e46d46375e89f328a0460f2e2a3a60ada07a7588bd5182cd2e0b186aa170e1261088361144c27a0bc407b1d3883a01e42cf3649991074ccba3628c328d3a36101ec84616b85ca17085721308746139807a0748d320b3860a5b585123828e1e5c7460b6ba9e11144dc6a6e49b3218f863a72f9dee6c342cf4c7836e55341d320981d20b3913a5a596ae387969a14487968baa91671a9bc218286850b3e33e33982ce14488810b3e33e8ba9652182828a18d41d359c968e59d86be32e8e1e9d7407b1d185ae17084c220994ca074807a59c967a5a49676382a2cd074cd1e8cf8a8686d92a6377407b17085ca16b87462a794ca139807a28d8a4e28f8d1297d860e2d48fb28cfa5ea074828a69082ce18d885233b41d33ec8ffa0c080560a4802607480fa26a8c5e3a4a39a7134b53a55835901ec5c217285ae1d18a9e53284e601e8cea8cf8e562d496b25b296e25c69e8a5194e5797aa7c689a4b53a2f8a862d48ab297d4ceb2a5838e8dd9e7a0ab80569ffa69ea504b538ba860a2a18d760b38cae5a593325a68c3233a80930c4a1b901ec5c217285ae1d18a9e53284ea139a33e97aa8be2a18ab235f8d763958b5233b8b222cb8bce67788c623880929f889aa00c82aa01e8fb1024e8be2ac8a8697d94ca1828fb202482ce3a4d31e5a5954e30c81763a4407b0a2807a0b3931e4cc969a4a296a50b3cc3271340932a1a5ea8cfa52207689aa4738292024a1ae0b351cf97aa8be2a1895aa254fb34cd836e55b4a9f5328a9e5a88d1e34ca7c26ba8df134ce2ea0b1836225e8d323ec4a9f59e97f659d8a9e47357f71e7879a5a4954a6a99f9d5b5e7c28e256a35a887a61e596c95a8d6b61ec96e1594e01a558cabe7f054cb345828e37c544f532944e50454cb0db92b6513c36a0de92e54ccd1ea38296b142ece2e0a38d29112d0ba10f844a6d650bb6ff84366dd4aff2bd8afe2a18e3d3a5cd8a343a33e3809daa26c897e37690ba3d5901a3a59f8637396d6558a0628e650bb362a33e3809f1542cdf8e74f464f660a865144cd3a193954e5a696960dc82a6341879a5a790ba69096aa2a28cb646d96b238d8b0242ca29226c96a214496a542ed696553969a36490ba5ac8e067cb9f8542ed54e0dca1425a7464f19396b65558e1e42e50b30db90b142ec3725b386be3418cba42ea1425b6826284f50bb968a7aa5b8464f19395520da944e387966e3fd900a7ad9fc69569fae5b296c22b6965a0dc96b9193ccba74886be179864e559a8ca74886be32e85e619395662b683123418eca8b3a1ba29b956e1db9412596955942cd3264c8931e4cc9d224b94ca7018a1d277588752d6c0e61739dca11b8b5a11e4953183a7e2329a0bd109e8227ae42477df824610989523e2df7e0398a8a85a85ce85d82b20aa90e288249532a29f7e09180e6856880d241cf6240042475e390b27df80e62a28246241a16a53290ba212a1760ac8e02882866625497f256d983e74897d5254e25a37697c25fb8cba3e249077df978e091890685d80e642c9d420aca20a1998759241c906))) (q (q (ReplayFast.packedGroup 6 0x1ea8316365a4ed112c59604f9a4910de062a42441f2019de5104ca8a8668f1e015a47d0ffc0e685642832409966048c37a0da896625b964103fdce69739cf1021c36a59040179d38a722b6808600580270c196a1005e33e211a74e79c8ada0218a7200980fe0048ffe8c0822e0058ada04887461d3967a97084fe15184bd048cbd63058b1e1338106764844a67b99f610c99d9005cada29c80fe3ffa30208b8016009a74e79c80862f5843676a89b2850a33e272883e0a08c1641184ce04c83fe1d0872a04843ff0058012301841e6f642838cf883e8509e721d1874e32a81231a68ada59e8121054c1321cd41232f5a33e3808a72272a1c697e872e0ff84125aba31a5a940ff9d3a5ee00981522b69daa26c9e7227280fe048a5c232741239d3a5ee19b802503fddaa26ca1422b68b0e0098cda2d78b129d3a5ee054843625fa33e38080fd009cada850910676a89b229ca74e272a6c227c8d9a01c8b0e2c680260a084721d0a61612c81222b589160458e6912cc7d2595447329c80268508ada9d38d9a2c28b1227c885e79c80862f589ca34d83fe104a74e79c808676a89b225fa14222084725c1a7d65c444730219e722209daa26ca31a3a596bd0a0ca722b6a74e366a7be2c48b0e27ca6c201c815210d9daa26c897e8cf8e0285080ff272863636b87463579f061cc84cd009ddaa26ca1422b6a74e3668b0a2c38a722c68b1227ca6c201c8086054910679c9f6a03fa46275e80220098d362458f1e8c389ca1d0a6166f640870548ada850910676a89b279c8a729d389ca173a62e0a0830621688be9b08d9a01c826e2c28b0e2c48b5611f82228be80861d097921d38f1e76a897e8cf8e028509e7230584b21338671021c5ce11ca81636d80860c7a2b922fc306336887e74b485b3db828119cc67256290b656546732b9836a0c3948e522a42a52043073fb86710a0e74e2b69e72173815276a89b229c89ca3bb86ea97b88be0a0a74e29c8ada10d85ce79c8eee1baa5ee59e815276a89b2272885a5e597a27cc83061d18b3204c9dce12f43072b69e7259e9daa25fa33e380a1421d88306357d75e42d97510a0e74e29c8ada1739e723bb86ea97b81528509daa26c89ca21684723578db6090828136dcbbe2e58d35357ca722b686ea97b89ca2c48b2e3668c9f86c8635216ddaa9d38a722b685ce79c8eee1baa5ee05489b2272885922fc47e216cfee5e7965d054de7229ca74e3fa8eee054a74e79ca1422b6a33e3809daa26c84363fa967a3bb8a725a8872e25f885a42d9885216e74e79ca1422b6a33e3809daa26c84363fa967a3bb8a725a8872e675a31a5a99c7e1b4984e8669b9608aa5991cbd892622a28e62096b22999c7e6e5843210f8f2d054c5ce825a16a03981520ac847e11e8d5e597415316fa74e79c8ada3bb9692850910629ca16a03982aa48c86ea9a2969a3fb815260846eb01da13110dddaa26c897e8cf8e029d38436362872e32e8cfe21688be1ba90b636d96fa4008a662e8a7b122fe74e21684361cb9daa26c897e8cf8e0232e8d8a2b68a7242d8db64008f8e3d8a71a5be485b10d872e32ea74e79c8ada1878eee59e9daa26ca1421738e6210d872e32e9daa26c897e8cf8e0229ca74e1bb86be22f8ba28c6885922fccfe36288b230b8db64008f8e3528a66216d8be825951d10dcc9e2168cba9d39e722b6861e3bb967a76a89b2850a33e29c884610da09639886ee54a95362e883de73e8c3652c87ce5e5a58a78e44379d38ada8cf9daa79ca142187967a3bb885a2118cba26c897e380843602a8e621ba97065c48a662e89fea5608dc510de74e29c8ada18796a28cf9e72850967a3bb885a3278846866843622f97064a6cba271f4c9f2168cba9d39e722b6861e3bb967a76a89b28cf8e028508a722728c9e5a896ca4a6822a967970d10dcba67079a0e10d9b955c3d6ca32e970696aa5814a6d6ca4a69c915b2c6ea1af96c94a6c61e970a1c697e8c520ff840a5b286be95c4c9f216a74e79c8ada1878eee5a4967a850910676a89b229c89ca173929a5c7a16a039969a0ac847e11e8fee597a4322c88c9e5c3571f54a94ee2e886be71f529b32e861e1bb8e63724a5c28718c5295c485b76a89b28508ada9d39e721878e625978b222cb8c523fba4323278a7259e8eee21698e24a685ce5a49106272a5721ae954285a80e65a682b211e970f3e08401398e74e2b69e728509daa187967a3bb89b265a885a638929a173995e11f80aa48080e6094954229a86ba0a882e695c8e62308a8cd4a6d95e5c78baa1ad9c7d216de728509daa26c996a240a74e657888a2b68eee59e897e8cf8e0229c885a5c796a22eaa0ca6e58c2230d983e16f9c1e10ca571216e74e79c8ada3bb969259ea1424419daa26c8a72272a0965f185ce216847e5918ffe3c74eef2b68a728728b56366485b173996a5e5847e317983e08692991cbe74e79c861e5a48ada59ea1424419daa26ca33e3808a721cba85a3bb994e58da1a2) (ReplayFast.packedGroup 6 0x60c7dea21414b38d8f6d002c0865e685be00289b206ca0e6360a8c608d80e638d8bd6656996e3079d95002c5be3648a8a0028e02360897e599964265996ca240a93a21298de1da814a3ce8ff624b8dc20538cae237a0be7e9874e33da16a623971a1ad9f95052c9023648ef6437a1ce7db8c6e623971e662400b8a2900a3d28ff63d484de590929e4a8996665689024048986860917a24b886627089c63098c2a06081860528009137c5be137412303aa61903fcf523d29545021c122259814202180fe799832259389a2169864654f94e63628d0e419952e5c094aa2b2c58a30c87b29438c89169e90a048c08603f914205c9e660c8964e25ba2ba0d48e3a048953a54f94e654b975252a412302180fe0d48e3a380964e0c8a2ba25b833644187c674a8a4a45081727998f2e2ae9f3e595812216980da2b245a735798ce6529962343899a1694d5f2618d5d048c336048996e65998de0368a6e24089861b58fbe2e7a2a13cbc08603f87c674a8a3a4508af60868ac9357e2ca3d79022a0d91da6554acb1d088420a2a0d50d4c7c674a8a3a4508b0208783510cde2ae30b8c3260a40ff02180fe50da90219194360cd8aca52a46471919e523574acb2b2953e3628e977cb9d312b2de5238d8aca54ea29217285ce5168c16964433716f8aca35785be2b2953e1f0874650d830e2b98c163a595228a49d8238e8ab65609fca0cd4e97266a83654b89b206c9aa12b2ce363e149f326a8b0103fe90a02180fe27c836a589a29238e87423a54ac3053906527cde5238da2923cb8e1e65540ff02180fe0da8e1e382963e794964103fc08603f8e3638e836a560964233f8ba2a0d899a22c963230889f226c81b22d38aca1f085be59d823615a8ab62b0849e7784123048879903fc8a60218f2e0da9642a0d899a58c89b297a80fe2e895813cbde5276e8f861738f2e8af4f871f288493dac7da073a26939acf863d5901a4b64c9f40690223e18f5e994410b0db9631021c086042964e3578c9e3829919357ce0a54f4c9fa428473364831259396caa2f8abe7b38e0225ba2928ae96fa38298de656983a1e58c368608f567e39f6ea198fca62340870428e0a11c979e0428c9e5178e02a2fa29297a8aba26c808650d953e548952e47aa5ae1f794e639a94a9021ce0297a89b236497b60218e0297a897ea2f8aba85b8c224378ff6a1b8dc1327c10a38795810a0d89e63f9ec6642410b042964e0a094fe54f83123768ae28a294e63fd82c61f49eb60d89442736a8be52a953a073833790a952d0a0c10a0a0a8be2afa8c625f8336a42a8be2af9ece38e964e25ba2928ae8a1a642a83663f4a1b376a28a7968d5d0cdd64e646831236481228a2837a6598ff625990de8aea2a90a0c10a3278282a428d8a2b8896e28699166428cfe90a83364194a1b0c48ae237698da90a98cd0a0d64e65b991a0a098de0c48d920488b7e36f99666568ff626190123d490de0de8a1a30d896625180b226d817292b4c9f042964e1f49ece510830a0de896625ba8ea760879a2b88c56645a42a6424c572b8a28a3fd9eb6736983690a98291e6d96e659983a2d99959169cba222c410b32794fe50d810a2a18e3a8a290063f085a65398dda54f8d169fca5ea2ae8d7e25f8f6a85b45a78a290063f08a8638e8d1e35f8b9e0dba8be97a89662ae897e26ca5ae3158c7d042cc9e54e94fe36494365e788268a28ff640290024018e8a3bd9eb63d28f8e3f0a55a54f8e365e494e61e6a6220db871204289668a495222668ba285ea70e03f8c9216989b2053892e240952d5e4cc9e54e943653fa28a3fd9eb6956953e4018fc20db97922594c9fa4297c63278a8638e979e97a89b20da960257a9632376901259099ae2fbcd168d68bed5f1d7c63278e3a0de836a97a896626d89b2589a83658c57c7327a8be2ae836a96b9641327c36a58097c65908c9e37695e95f1c36a58095820de896638da2925898c9e57a8b7f3418b7e8a257b70da96315e7c30e0c49601327c37a0da958225996028a28ff64019eb63f097925908c9e3a591da2f487ce16f8c2258c874e2d381b276b85695e4ce369a587d65e4a2923088572173a5de320579730581666a0579338d88495d4c7b23b4571f1d38c155c3c1728e5464f364864d5bece0a65956cb3878e0a65b56bf32ea0455a9c36e58f4e973a595cd517d45e25956a336fa72e8fc569b0738361599c7dea2c565f02c9175562c7d299684112dfc69e2df55838af9539517c36e0de9435253cc2e253506f0c4a55d3e8e8aa7364f6f0db96413cbd45e2f5a5de7224f1f2698fa13a5d436590a00258f4e6b0a99665357cd5e6374c9f32795ad398e7da907a8b936de2ea85f836136bd8da5ed98361e5a55d357dcda5fa4d3703aa1d9327dcda5904c971e5a541301c2ae7868c952fade6658549f330c95ad245c7861e397e922fc7e619c485b2b18bbd1cdcbea13f472f1ef86730ad9eae41b4637171a6f512cc1ce02b4473580836a53f4317)) (q (ReplayFast.packedGroup 6 0xa4287fa0c88da229b86d6499926225b83f68bc9f72273965664c8a3a2908a4a30889621918aea649890226180da9518fbd0eec00a0ee469323d88ee2918886217a7723088fad169c00a62c951263b8312364837a0da8966585896e64c85a6605861730d8615191cade34186d62e8898e7d8888a3f591e63d48941169c80a16946178a28986180d0de3fd45a706aa4ae2df850f26d99250fdc96e8a499322d999250b5c00a10c82d6143832600284320b5850e0fd837ea2794fd143c432544850e63b836a2fa450f0da9616a428312a3a896e31544333898e1e64f42d710c82d60fdde660fd44330b5800a5448432a4244aba42951110ccbea117993d0eec15e58542d700282d60ee442f16190d10b5c00a0b5929200282d610b837e54f442f0fd88060b1a28aa3a896e3fd83623d481720df94aa8e5952d0fdc37e0dc94350b5d512650a28a3fd8f520de89660b596160b18806a3a896e0d898165c399310eed4fe0df98ed0c9c37e54e42d70dc815f0da9511021c846693400b05782d6a318e3a021800a794a48e0ee8e0a5908326491a9010c9ce0a63796420c987ae60e43bb38e800a0ee896605087465e543bba318e3a79489b24918336317884274243273829642637983a0c382a60dba0fe25989b25be42d705780861cb8009057c15e0b5850e0c983ba25981425b2800a1d188465e543bb021800a923874612a4327021979a5b2800a923832617385ca2f58c1610ca5de2119cfd0c9c3ba021979a2a296ca002a48e10ca2360c9a5ca99b85a697783f6103842d169c0e685aa6327634327021979a33996ca0c985a69778bd610b9cfa707857e5f345a72a280e685da16a08f82aa8d143bb5b28086002a48e1f0874630583ba10cd96e58fa1a263643bb021979a88d85a69778bd60ee9cae7079c7e6e584325c695661ed96c1169c0865e691062a280e685da16a2d6a62e28f9e0e0aa82b201089921b9806e06c854625f92321338b9e5ee91b222c450f1d0800912ac9660508c16059836e6938596563442f5c6968a5bf8c3226688b1104e74a08e432725f89b20cd8c5e1e69d067238d4222c42d7021800a057874236887ca9548e362af874637c884a9598d2272d8a3e184852a21d415f021800a1d08ce6185a47e2a2a19a015829218083269ff82b61ef869a2e582d6259814228f815e9238746305836e69f973e58f42d71ef869a2a2a19a91f8742339842e996a7ce7df9b1e2f5a3a61d18c161a48b7675b84aa2d0428345899c106bc48615d9a3d052c5e242c9019002c14a00281ae382964e64641af052923e48e800a021964e104991a6278d8a34381ae259814226890666428aca60081ce59741af593991a48f923a02184120aba2a65e6896e0a082d5052c14a259808606b800911cc31208de5120cf41af26881420c482ae06b8e027f096525938abe02c96ca0d5858a79e838e05c825202a833e396820506bc9a205083120aba512511833d052c1ae021800a0528e0a37282ae8a98a1906bc00a11c800a02182ae8a98a8a5e6964e25ba16a6568336659971a2669345061c0d29df414b1f481ae99680ae9d6400b0528966061814a259800a5e7808608d89a20508e0a376a51257aa3560cf4237a40814b002814a5808d8a38282363a5980108dc00a38280862a2979a63f899aa0d990a26ca8c62bd99162ad8cfe2e88b4e30888b1052c00a365814a08d95ae382850b36f83937969cd908dc0865e6839237296ca08d44df0ec90f108dcd9636f8ff67ad9d329569835052c08600285be0528e0a37695ea9f39626a0d96322679f7e26c81b258f8bd67658c1e08d414b00280865e7979a0528393a31899e26c8e0a37698c2a0d98cd052cdca5b2814a07a8dda63641eba18a559052cdca5b287aa91f87ce7df8252a488bd6052899a07a9716a0d8baa65889b272941eb1ea8d962b8a55a977901a409999e7288e7641a8f91052cd966558dbe796a559042c14e121857a1358eba3b08ef63d2a192325400b0028086042896605281870db9601052cf6e2688d925968e362ae836e0e495ae58f858a84ba47685b8cae2e78c22370a72e321410b0028086042991a6008a8a5e6a2265968e363e299162aca8725b68bd6977a5f6387814a627410b021800a5e7810a5908d9260e87a25e6995a266818638096ca360899e26c98de0cd99660a99071061c99a1e8a28a3fd90063bd8f523f08712998996626ca8c665ba70e2e8850a324410b021979e2a2979a889965a38d8f8a2ac8d82a1ca5f625f89b20428186387963d061ce1e60d996263687a2a43410b2f5810a56b963e7ac95662f6814b0f49bc9042cbd68a28ff64018f523f0810a172814a97798369989961052dc2631f99aa6f290121439829042cbd63058dae9779cfd002c0865e7800a48e923e580991a2a3965a38d87de6458aba37d8182308990a0db83de259979a63f400b00289660218a8a0528afa2ae81861f78df606091ea308810a38796a5042c1ea04241873db8965) (ReplayFast.packedGroup 6 0x20997e237b8c222708a9684b8d7e32b8cee2e790ba2cb8c5aa3e89c5203ce2e4cb47eb0e08a1a270861684b8cca32b8d1638b8a9635f932e2a383723458a9635f882640e90364be92ee3a88e260c4877286e880e1fa85e21a98eea1834a8f38ba9260dc903a40d92fa4bd9ee63899ede1dba16e4038d9e3c6a16249792e5286c9c20e08d1638b91663088e161858a9635f8b9e84b8cae271c37236092ee25f8e261618c8e9cb8bf9185cd1638b8a9635f932e7f08aba34a8d3618582f1270ce2e2a58d160ab937a3609fc22ac8a52231a0f1264df0a85b45631208561148c17214849632b18355251cabe0d54943330877e1aca52d23dc6c20f4998e97d9bad11cc4720df88f6245c38221948f7389837e23da766a308e2e0e0a7f297a92ca2ae897e85b8c229f4a72e32248f720291e9219c3724ac447311ca8c238b896e8a48e2638b8a862c0897e9fc8aba0df8e2e85b8c221cb88261d6831226fa12e32b88660cea1de22c486734589da38b8a8600d89be219886222cd012547486738b86166c4472f53e864253d46472cc846d185c66e84b45a73138b4d11cc372345837e2a18e2e97aa29284b8d7e26c942e32b8b9e466943110cde9a3cf8bfa277a731071c1ba07180410eec14225942d72a28806510947a84991767608ac676fa41903fc2d600280fe64f83ba60d847210c996e386878e4a4896e658851e6459e664d598da05c8d0e934451f240898630c8ae20c49cda3658c9d10cc2ae64f9f7264584324a48d920c4896e185996111cd93e0dc963d0eec2d600280fe64f83ba58fa8da645847265b8e1a1de92920aba8ea25b81aa63699620d59b6a2af9d82655447300280fe64f82d60ee963e93792910eec37264f43270eca17603980c29e082661694247259a8ea58f40ff0b5800a0c980fe11c92920dc8e2a09183ba25b88b10eec3720918e2a31783360ee8586147972a38f8d820879c35147ce2a22c43bb60e982a56b89165028ed1091ca8a38a824625b95ae57a858634186ca1df883694b8f063c3973e3b88f8e0ee9f625599626039a7829ba4247091872e7e6978e9c5858638a8646627851e64246471618e2a1dc864620d472f1618e2a57a96321b2851f1df898630da53220d424738a982a56b89867e68246600968a1668ba645b447303f82d60c9800a4a483727df847238a8e3e22ca29225ba5de2f58c5e0cd9d0111cdf7e2a288f6147896e56b95661618471147ca8a7df88f6219872e14748f79088d2e0ad86e21bda4fa5aa9d4655948677999e325598fc6573472f1618e2a1cb8ff64038f523c688361da8772580990a5c391751cbca8a9088e2a8a28da648e985e7519601147ce2a5a2982a56b859a2e98986799916e60040ff0b5832638a800a1cba8da14780fe0dc95ea5598856341859a2e98382259886622cd64238f8d828a789b258c4867a3683f658c89862408c927f88fb63ee8a0e2998f523cf9626251892e03a89b682947c32ad9fc903fc51e0b5872ea36832638a837257a8d061b2838225980fe59087861f0a4da57347c303985baa36910e4448a8a093a1761d2a7820c0958e068a68a290859208e9e0e7029bfa2ba872604540ff0e0896603985baa368e2a1fd83f658c8986240879a573973e369a2da3fd900a28380fd1e6c5ba1d28c163f9472f0c982d614792920dc872e1e696025b6989e937896e1b0859a2e9991a642890226190ed1e6ca8a0c4879a1f082ae93781aa8b0910688d83561da8abe0c69d8221986ca486a441219ce2a20d8f063c39eb63e3a2b27d899591f0ce2a57a95661db92151e6c5721669566453914a937896e06aa0125c6970a25f90bd1cbc3725e3960200283725e395ea38a876e1e6872e130875d1e6d5ea37696411cbc0e62a2a4de57a9112443958e48795ce0eca78289280c2169dbea9a2451f0c982d600292922a28e2a117a8ea7df95661bd859a11ccba60ada19a44c96262f5899a6ff822a71d43bb0f49fb280143270b5800a0c996160ab83ba6508e3e7f08d822afa01a0d5876a05c8ed264c896e07389aa25998163c799250eec2d6002832658584327e698ee0c48d920ee98161698966162a88262c879626881428a284723fd900a40182523bd8e5e3f08b261c499d202a851e08146032579fbd169cd920c4896e185993110dcc3618043bb00282d60c996164999262202a7590c9c00a10c845ea4042d70ee83260ee82d6002843210d94e60dc86ca50d85a653f8382259a06225b94aa54b85861df8c3620d8f063d49eb6899953e1fea2f205c86e7261a2c9169c37250d86ca10c876e0e08966191883616194aa1698dda54f4647a1d8f09169c96e54b880a06a836292b835e29389b62b48dfe32f952110dc37e0ee43f71fd89b2313a4a6291a1a50eec00a64f95120b598b210c83ba6508e3e0da961610d981630c9ed60fd90222598fc29c1443700298b2a42836a585843681898ed10de2222e8a29264943bb002993e0b598b2544843216983ba10d9816)))) (q (q (q (ReplayFast.packedGroup 6 0x276924a582a8ba389896ea3f98661dd96e233086da629859a94b89421daa2c26024c8b5558c5657e47770ab8a963478e627b09a2676289d609287752abc11e2ab83720df8d420c48e0e36283720df8ae226f8c8a8a7a28a27994323fd942e7ad8f2214f88fe7f29419322ce0e25b8c963228daba18853d325ce0e3254d433039425322c96ea3a8c89325e29e37694e1303ce0e25ba29e53e4b9b38395da25ba29e6264aaf047847226f837e0dc950650f8312389896e40495351f0c48e63542bb1ff9ec9047c47227683720ae8a960479e660ad9ec281ea09619c913209480aa1f98d3602a8d5e350411f0ae91060dc811e1f088ef23b88f7a22853e899959d23bcd8a38383728a789e64548ff67ada26643a95e657881b203aa6be2e6a3351f0d106209896e818972a789a8fe8ed876a0e684de1e6ce0e8a791526138aae3fd44df3838cc2797a1f10e6e8fe2a5a8ba762a15a2c68b2a0e683a22cd821693c8c0e2f384ce391411f0ae8a960dc8826047879a57c95b6207877e13788f655b44df56d877e1618a96389912244180e685d9d4276d82b225095d69e084de7759596305814e699865a19b816a2ee8daa1cf479b44188265ca9e26a3fa3b61da879a209972a05ca8fe25b8e2632582623308dc6402900e7f18f1a88e9d8a632925e5c1479ba3f8a96a2e9d8a8568b1a2ca839a45682162f38409047c2ba0dc882681895f2389811e55b859a1b0879a1f095d60988cc2371900a4019fc63f0a23a27b8c9258b885e2e780ea26d88ed1f0c74a0dd8c160539a5e700822671e479b25f899a2618afe58b87c258e411f8188e26448910627680e616ea17675082aa04795d60a4a346330806e08b823e48c81b226d8b9e58e919a58b411f0399d420aa82b229085ba1d2a7821e6837630580420689dd69a28592047823a70c87262ba8ad50aec3720df82ba799943e3838d8a279a29e50b915250ca4b23fd8ab67ad9fca14f94190aec3720df80620ae896e8188d9f3228d5fa22853d322ce0e8a794a50aee8925084063276943e389896e818953631794b22618c361619156322864205c8fba54aa45e10c89b60ae9b1a0188285350d5aa315954934dd56e315962d27adf8a27a4c975f5842e6224b771618941169cd1e0ada45a1a8447311c88261698759228c91e27b44732dd84727e688962dd9f9a2a285a611c89da22882620dc99c22fe900a7f19fd627b962a21780ea26da4f5321c0eaa0748a32dd9f9a169847255f45d30c49a1d169c3822dd85d20ad8d2e1698e022288c8632548a32a291327f0a8fa0c08ab22ae80be29488a237b4c873808d2e200a01637c45a70e084722dd85d23278a8a0ad85a63259f7e44c82fa0c0825202a837258a8bda89145a711c8b761749e3232183123278a8a90882b634ba4fa26f88021a8837217d85a5327ca8a90882b634ba4fa201a759169ca8a4c390120c0963614689121694c9711c8b76174a88231b4c872a282b64f49f7e5b782fa0c0913209480aa6408c572eaa2452b1c65613348970e08c6d174ce2617446932a282ae7c745d30dc83822dd847226f85d24ee95ee7e6896e628848e63445d30dc83821a48b7611c85d24df930e1df9f9a4f48d9232182ae8d489e64fc45d31a485d22dd8a8a13784722208b762258c567e68ac64978f0a3c49e9a3f091c625ba7d26438c369264c571b08b760dc847256c877e0f4925e94b8f063c28f123b88e763cf9d5e7a68fc27ec8dbe2aa8aa2325833a3154c970cfa23a7fc962a217892203a89b685488ed31fca8a1374897161859a5a346932dd847222584721a483720e085d22dd8c7e12d96064c3911a4458326321d2162204c7f937880a41d907a9d64c6f0dc930d1a4c74a174cb7611c869217497725fb837257b9f9a2b1906e62845d31a485d2209875d174cb762a28472209824e7e683820dc9116446959256c930e1df814e1748c6e3c2925e220a1769e080e60c0825229282b28d08042944897e261a40a58d4c6f0538e763cf9e9a0cf8dbe3718aa2315c9de24c45d3564814e2768aaa10a89e625f898658a963603aa6ea1749fd1225c8960dc95ed225e4de0e093b91a4cb7611c89be31586920e083724c396060c48d92279901258a889658d46932a287f60e08372564930e0fd879a58d88820538986240892e3cf8fba82a8b9e2f680ea26d8691315c826a36875d30ac86258a4c2728d8a4e9fa4ac72b198a21df98052fac586168937d2dfc9da330a5612ddc4720df8b7e11c837e2dd950211c831226f8e262d9896e40495312ddc4720df8b762dfc37250e4b773898b7652b85862d987fa25ba2f254c81724344b778188b670e092dd2d6c2c64c54ad3085a2f12b1c7721db97ed2a3cd2e201a41528ec80a141a2ea02b9139141c80a14181ce2938361286ca3628e9f0d271c7fa75247eb84487fa2939e6d0e9c7fa0c8873d00ec3724bc401b0e9801a00e839a0a1867511cc47227188261fa8759271c3821fa89da2038e163458e2e) (ReplayFast.packedGroup 6 0x77580421298875357c8260ac822e6fa8765350c2ae119a7da7b440c734782c61ff86ae33580c609fa6c1194e82274d404f013865132cc27e09b913929eca7a3359ef1311cfee13f4c3b2368d792fcccd681f8b564054b9b389a29e63347c31f098a52d9c9ca9ef8bf1258e7da9078e65106c41a6ed43a30e783a215740c70b180c51decd1e78744df7b79865031cd1e031403b389803911cc37e2d942bb0df891500ec472258803a32c82ba1de84dd0aecd4232c82b911cc3720e0837e258803a11c939e47d91f257494ce2e6896e2a298865f48c3a0ab82fa094a8d2762987d11cccb20dc8382258803a11c8d42311803a2588d5e350838211c8da917eca5a26085f936ac2ae2a2882638f9fc23608abe8068356204972e78fa19a09c821a41d907a071a29e4ff4d5f35082bb00e83720e0896211c8c463508382258803a11c882638f9fc22af8bca0ae93ba37693d132ccd4232c83720e0896200e84722098e3e3578c47311930d357cd8225f8382258803a799935605c8daa3fd8d5d36acd8a7ada3ae2cd9eaaa3e98d1357d1522584d430dc83820df896200e92de50e896e8a7953132cc3720e0837e258803a11c8d42a368cb24c34d434b7a06250e478f7ada0a11dec78e1de980534dd8625f4851e621419f067851b0ab9ebe25b80ae1464cb32098e3e3119fc206a82ae2514c472098e3e8a7a8fa58d496300e8472209837e0e08372550940e59189624aa92ae62482622e68c4660f4c8b2508ff5311c96e65a8c36a34a7a66574b9b2a282ae06aa3fd258ca8a4aa92ae75149432b7a189146c51a01082722c948ef0c38312581484f21398a61dc97f1213c77e1db98091e1d3be1df93811b6ca5a87c456730c9c3514ec78e38685867b586b280b41bf30c85863868fba4068c8e82d91ed028c0a21a9411f0949e3d031c7fe1a886aa17d83ea32c403b0e0853a3628e2600e8a8604780c606f85661de84de0dc86da0ada7da9079ec281e80561e1901a4629cda37593764d88c2286f89e64dc92ee0719d551e1e07a0ad8d1e1de9f8e7a69d3e78b85e232b860f1a98d7a118860d1b6ce26a188b35159cd5e4da41bf38986da0df8daa4af40c714e8d8a389803a047884e031a7da9079ed2159877a13783727b092f209c8266a1d901a4628dd64c18c22279930226a81bd159e7da9079ed2037c3724be40c7213853a389803a04787860dc80c637692f5031c7861de84de38980c60379386159931d037c2ae1de8e262a19e7a099a15a09ca876406a0a223b8cf607089623f740c71e1877a1379e7a0ab9d4203180de389894248d9385250c2ae099a46a40688ef899918a413905245f93b11e1ce264e99056416927a1e1a2664e2902a3c6837249792fa4c982ae9e09d4286f80c67c8484f14e803a047884e34786da1de837e245a4aa0b187fe46581ce1aaa51e4b5842214b8c2e704484f38986da0df8dda4b146db0df92c914ec38200e811e11c884e1b693d64e08772161837e4b88d920c48e262a189da0ab88ee4e88cc214e894286e8a5a4ef85e24fd8d1e68986a651f89d602848ef4f5837e4b882ae3648312420907e38989be79ea1be09c901227994024fd81ba9d08041213c11e11c803a1b693d60df92e2364908241f8e2621393a27f9853a3fd8a162848ee27499ed24ef484f0ab908241f8a862099e7a86fa15a094827202aa17e0d58abe0c78afe010897e9d080c64fd93362ea9e851b0cd1e213403b23b811e1b0838200e4b970ad91d100ecb963118c8a2e6878e1378039322cc8a27688bd322c3724bd927a4bc4c47a369e662dd4b973628e262e582b67999eae1f98b9a7cb853d2e6c3724bb4b972e58372a2492f52e5e8da2dde88a2cde26614f93651b0c3821b040a32948b9602846c31b09e6604784721b646c323b811e11c838238993be1b093a20dc9312a368b764e046c34ef86da093908241f8a86209a8da4d582ae79e93820c0827216181c65008c5e30d86424fd80f24cd85da1b09c0523bc11e23b8aaf0df9e6624548ef04788ee0e0a8920df92c523bc11e11c83820df92e11b6c3724c4443b0988439159de3649741370ab8a968569eda034928a4f39656a16881206aa011047caae047847227683721b685660ada7da7df9ec281e913209480aa1dd8c8a1de84de3838d8a0dc910620988ee26c8afe2af81365cb819b27995c504dc312034851a06689128c28c22375901a39d9f8e0cf871204e848204d48ef3838d8a0dca29e2799621159c6da0dc9106159837223b4567441882625b8b9a1de84de1e6839b0ab896e4418a96a2ea15a2ca839e2cd839a314972a0d585662af822a2bf4b9ba3f896e3838b9a49ea2661e1902a1e68f1aa2e925e44f46db0dc89da1b682b67df9ec281e913209480aa34d877725b87751b6c3721b68d920c489be35095f2311a7d2389900e40489e63c6963a58b925e3b3956d350c82625b82ae3508e027f08abe4614d43a3f89be8a2901240398d65c48f1a1db925d1b6d106)) (q (ReplayFast.packedGroup 6 0x11c94ea43090c654089b29f48d920c4876e54c8ff640390de3c68c3649794ae386888112dc4b657b930e50e96069f4a4e24038e2a220453f0ab919d091ddaa09189b29d380a68cf8e0225f83720df8ada27280c22098e3e168943a58da4e224088822f68306166a6d1091e33e0dc8382030882611c930e7e68e3d06dd502533a2ce55040a7209875a209a33e0308e3e3809daa25f83720df83822b689ca06f85a214f943a445911a9d389b258a963624083063d58fba860839a3088c3605c95b29dc8a4e2918d2272da53e184826a06d82463249dd60298bd9185c25297b4603196865e9b045a30c8a6c914fc0c231b42471fd9e0a21d41bf030803a14f81be0e0837209145932d58bc506fcada14f80c206f82c61ffa8ea0e0847292aa2ea94f907641ea17d06fc0c222580c20df837276aa33e9d3943a58a897e26c8e027df963606f88822f6859a45b960616496469bc8c2289b459330ba4ea767453f030803a03f8ada29c80c220983820df83722be853e4df94ae56c82d638f453f2b68a722be8e022bd83720df8382030882614f82c638f8d2e51ea1262019d7a0c7836214e860114fc97e030930e50e9d8226c9f7e06f96362f68c3689b453b20182c6760a12676f8361148e30201d84fd0e6c90236b43770ab9ebe46e41bf58d888a58a41b7166859215c87f603083a20dc87f655a95920298da904de33e25940c30dc83820df803a2a180c204d89ca2b6a33e76aa7f238081b606f839a4c492ee0dd853e4bd901a34782b67b0a07a7a69d7a3f888ca78aa3aa32b80710e6c8260e6842f2b6a7f22728a8634782b68258e1602886aa1c688190e6cada9fca33e3809daa25fa67e23d963a56d890230d85860c18bfd06fc1b62b6a7f20cb9daa2728a860dc838220981be0dd92f634782b67b0a07a75ea53e3f888ca8eaa79686aa61277b8b127d5a4310ddcada9fca8924c441bf0d38ada9fc91060dc81b68cf8e0276a81bea248df50d3e67e0cb9daa2a18d1e0ad9ec281e8e1675e86aa1a993e21f98b2298441bf9d3a67e0dc832e76a897e8cf8e022b6a7f22728a86575963a58b89020c18f0a3d58fba45e817206f834e57c8d1e0ada07a8259d7a08a956e009863a4f8434f44886b2497883655b859287a80e60dd82aa0ac8e4506fd12220b81be3248baa55b43073cf9e9a249a6822fe41bf0cb85ba35741b70cb88261d69e660e081b606f8b768cf8e022b6a7f20cb9daa27288264e8875a168938225f9e6678993564ef878605c86b220d8f0a7a6915636f9402361834d06fc32e209a8da1d641b72b682ae9fc9daa2a188267af896206d9f1a5ca41b7818832e495413700e837e0e083720308826259813638981b65908d8a8a7915258c8ff626c9eb62bfa26614f8ab657a95ae22f8b4e5808c22a1741b738b86168a4a5eaa3e828e589897e58ca16e22289023088c3a3eba0ca22b8baa68680e6559413704d803a0e089660df837203088261dd89c25ca81720e68e2625b81b62e6a29e1e6853a60a41b7389996610b983904dc03a0e089660df837203089c244188261dd839a8188135030ce5a2b6a33e76aa7f2380897e03092b250f89b242d9431030ddaa25fa33e3808ada9fc8a8606d80c234781be0c192ca9d992be4b88c32736901a4089e9a3f09e2a82c8c8d0c1cada2a188269d38bf21d641bf18688260318759030c1b68cf8e022b6a7f21868826030881206f92ca40ba7664b192be4b883121db8d922cd9ea214e8c32406902240a8cae4b09f8e3b18f1a9b0870e20d827e1a0852223e41bf9d3896e2b6a7f229e8306335a3fa39940c306da33e3808ada9fc80c24b292c637692e1030e33e3808ada9fc861a0c190ca53b95069f4876e40381be3c680c249794650c1c96e3258c0d06fd4d253b9506179a7d23bf9d3d030e74e2b68a86335830681fa6c20308bba09f826e0108a4e7af41b706d9e662728a862098e6233581be90ca5f62178d9e4ada7664b192be1769399367cada9fc896e9d38d9e399d4b254d952a30da84d398c1b67998ada9fc8a7a4b192be4b8853a4b04a7b8cf8e022b6a7f225ba74e36794d253b94b254d952a1ac85861df8c363c5a18106fc1b676a897e2b6a7f22a18cd629e92be4b8a46a06f4a7b335a6c209fa4327999daa2b68a869d383068478d9a35e8b0a293a816087a45d06dde662b6a7f2186a0621fca4c2817902e4b192e28ba82c206d9ea229e8cae6aa4e5b50d8966389896e54ba29e54fa8c238ba7f253f8aba0c4901285b8c3a66b4e471719fcd38acf1a4974e1b06a880a16e835e2afa8a5168c5a21619381230cd1e2a1a1aa77b8f3275992010bfcada90088c20bf4e172b689ca760a67e2ef48c33ff88c203e40739b0a43201c8d1e2a1a11e35e42cb0b283e21a94e0f2b6a6c26aaa31209086a5357c0e685da1ea33c82760688d5d37fc58694b4df726c89b6578a8365794df33649f6d30ece2e3458a868d6a35d0cbca96335827a0cb82f272d8c3936bc98245e4dab) (ReplayFast.packedGroup 6 0x493a2ea0dd419f4ef95f261592225caa2ea06744331b288f5018c03a388883232d8382297886e030882619e8e3e018891634186ca354a13e3f68d8225f8431018c8320df838201892e119ec83200e8e2232d838219e89462a29e660ad931221581cb1bd81ca44c962d251de6621f49174ef95f261592224d5824e06748f73928d5123cd49a220cd06220489700e837e88c94ee54188831b2868121fc37e50f486f00e80c201380fe219dfae79d8c09215d56e82595f120dc9467f0483301380c203f46fb0a2a5611b8c262969453f416905636d936914ecc2e3238fb63d49eb68c942bb06c94c5029e10e480409b0ad82d62018db5013e33e029838229c803a03088260dc809a1b886f6013966238f8c9e4bca096553404f00e809a1be83728cf8e0276a897e029804e0e08ada030882638f82ba50992b27609d7e20c916d0aecd2e76a8a722b689ca0b1947a201a126138831e0d88a523fc89569da853a075409b029804e209809a5988759026c03a0dca33e3809daa25f8a722b6809a0ae9d8214f809a0dc804e0df94250aec2ba026e33e0298a722b689ca03088260b1809a38f853a5ce409b02982c68cf9daa29c89ca030882638f947a2018d2e849831e0d88a52255809a075a76a13846f326186f1182cbea76644b712da7010b5c2d6a2044e32018609113cd1e4a9444723c80390e9cda20e9416b1388169012c04a111420b082844d030cd3a030479b0ff8b4900fc03e9fb476f2a4a69d1bcce2645546833888c11186c4623ac44373878ef90c1ce229de40a78cf8e0200e88260298306117843618686829388855186c0a6013882600ea33e38083061179daa9d3897e2b68a7218695da20b95e1186c436029804e209803a8cf8e020c1845e76a89b29d3897e2b68d3a341861a1d6a4e229d8bda32b99e1186c03a186879a57f4437029804e209803a8cf8e020c1845e76aa74e25f871a2b68a7200e843614fc37e20b942d10dc37e11c4307029804e0e09daa2b68a7200e9c9e0dc92fa1db921e0df92f22198a7609e8cda9e4a401029cada29c803a34e80a60f082ae94f83069d39ebe5bb827a09a96920a5430702982ae0e0803a0c1919e12d4307029803a34e88268cf8e3e14f804e0e08ada0aba53e3809daa25f830692c84364e993b24e183124048cba2818a1e8b6443700e86f20c48d921db921e412939628ea28a10d93611bcd0564e28a3a32e86b237f93690c1c0a600e8d3a0f088268cf8e3e14f804e0e08ada0aba53e3809daa25f8a721bc830606e96ee5a4826a071804223e889e3799d791bcd3a64eb938632e8ba267843070c193c64e4876e48743073418a660c18eca412939628e8ba294d93610c1d0564e28a3a2e88cba1ac936a161a755029c3828cf8e0276a8a7200e8d3a20980a61b286fa1bc909e42892c69d389b25378e3e5388e1a8319495029e33e00e9daa029a74e0138e0225f8ada29c837e20d837e76a89b29d3a33e380897e2b68a7200e8d0621b8312364876e21f8f8e3d8951e240a28a40483063fd8a063c290de75a8d5921fd0029f4486f53e879a53d483753594de20bc9068a240a7029804e0e0a33e3809daa25f8ada29c803a34e882638f837e4b292c640b876e20b8f624b4a4b221b92d628e89029d983063c2883520bcd921e2d00236f478721b89b9029d256013c04e02982b68cf9daa29c89ca00e8d3a2098e3e439a6f29068b8e4f88301029c04e79983828cf8e0276a803a34e882602986fa219a74e26c845e50b8e3e50c8cbe9bc40a700ea33e380804e79987869d39daa26c88261178d3a38fa6f2308837e50b80a650c47872ab804f0e0a33e380803a209804e1b286fa1e19c9e1178682215a4e2508478734e88268cf8ada2728785013e33e3809daa25f8ada29c803a0dc878a21fa74e99f804e57895e62998f622e8888a2409002557a1462fe404f20b887e99fa74e00e878a3418fea9d3803a0dca33e3809daa25f89da2209622571890232e8da63f1900a4008f4a3b5892e249833a053804d220cada29c803a3d89f624008fda7ee830521fc03a0e0878a20b88268cf8d3a38f83723809daa25f8ada7278d0621f8bfa8b68ff640290022838a663d48f4a3e393022ed8d4e92c92e62e79306240a08a2498c2230d885e4bb9d1e9dc487f32b8cba29d92f120bc78a00e83728cf8e0276a897e0df94222458d069d389b250b94321e6df6224083063f6478b8cf8ada272803a34e88261e1c5a238f477748082f11c6c6ca1be94211c3cca240f45834f5858260246535e8865277a81d51acc76e1df93691a0c6ca1b895b918ede2a7b79609186c37257e459b16683721df92ed166c78a4bd44b71b286e24e144730dc94250bdd2d642d92e1091d39642d93a106fcb7260840a72618ada29ca68e860403b00e80c203f8246029a33e3809daa0dc837e0e08ada29c81be03084b611c82ae29d827a0bd8cda21fa40111cc0c206f83820df83728cf8e02029824612d882638f9daa25f8a72))) (q (q (ReplayFast.packedGroup 5 0x1bd9ab9047ce22047819e508871a9bb419f3888cb6202a06206aa4ae26d877e9c994dd047ce22a5392c5037c06200e8e2220c8cb60e0886e0308376037867a0ad884e7df811e072956d037c826037819e0b595f222096090b5cbca38f9561067ce22a538915037d3124efa23ea3686ca1a093d5018c03a388883232d8382018819e03782fa2a282d60ff843316082b69c9913257e43ff20c8382018819e03782fa0b58a8a00e8e2216092f90bec8320e0806206780de0df803a3888cb626f886e01380c20be83fe507941a50987720c4830697580923fd900209485e23bd8f8ea1994162ed8586504833a0ec85c619d9afe9c99012693942e50c81562a080ee9ba43ff0df803a0b1880625ba12679083623089d8205c872e0c1900a7f1802e52886f254742fb34b837e00e8e2232d92b24af92ca0b188061dc809217886a1037c03a3888cb6297847203782fa5cc885610c8d061b2868216195a10beca8a00e8e220ab896e1a783fe1bda15a0be80e6094a5d65ad43ff00e8e2232d83fe166a5d50ffd7da6268c3626183fe7f78ba65ad469f2a28e2232d8d061b2a13e166c25279240df11c803a16680de22092f5166ca8a00e8e220ab859a4e9a032975459b3888cb62978d061b286b210c8682161936911cc37e00e859a1a78472508871a34186811a7c03a0df887e161869d21fc8f2525477f3888d061b290ae1a08b511a7c96e0df803a38889be1a794d612394e11a7ce2232d8a5e34186ca10c86821df9499166d2c622092c9067c06220c837e00e8cb60e0886e067859a7e69e324bc9f7e5538bfa1a78bb5166e6f23088e2232d8a5e1379e6650685862fea7264029002401942e7f18f8e3f089b62788bb6320885e5048b9e89344df4b08b5a4ac419f0df803a0679f9a137859a215c03a32d8bfa40290027f18f8e9768bb6094a176554459b388a94d137c03a0df819e7e68e2232d8a5e4bb92f61668855067ce2232d8a5e06784de50694221df88571618431137ccb629787fa0c8896e0d7817213794961bc94e1137ce223548fda7a68bf9067d2c64af877e9d98431018c03a388838220c806206783762a2884e0478582582411f00e8a8a20c886e25b80ae137900a7f1811e97644df00e8e2232d9ede137924a751484f2a293d6160c11e975437701888320df803a0e089be4b8887e541896e0c48d920c18c8a54d419f00e8e2232d8a5e21b8826225884e2048a8a0678d061b2843284f86821608252582924a) (ReplayFast.packedGroup 3 0x55395ca308898624086f68bf41c300e8e224bc92e678c86f62e999e24be419f34b88020ad86ae2a2a4227b4419700e8e22065a4dea538855065c03a388886e065a94e4bd41971408e2232d8a5e2029f9a0d991768ba80ae07081960c190023e38d522ed904e4e18c064c841972a2a01a2af8af60ab938a14f827226289b9047c0de01888320df803a32d838221b804e0478802067a8ea507908a42181ca509831236483063fd90023bd8f8e2ed94129da83da16e82be1a685e21c584821578196068a2fa0eda691072ce229ab94128b58bb5067c03a38892b21378f964b292b6)) (ReplayFast.packedGroup 2 0x47c14e13540c32e88539018d17612ca759013d4429d8403b00e806201380c203f844620aa4b5037dfc23608abe1a440630dc803a388883232d8382297886e01880de0478a8a0659d5a06781c210c9d5a3889e320fda6f2))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,141381939357200680925007990306),(2,55673428),(3,45161095),(5,55935633),(6,16796054013592),(7,51207214),(9,7755433907409061),(11,45665790537),(12,45164173),(13,4620463861115490501),(14,65),(15,1958874377359690117782),(18,20080191621641),(19,4584396165375409817),(24,13080231231129),(28,17143954763433),(30,25950509608),(31,4758337853920645636),(33,9058627364085772),(36,8811678561842),(38,4600509985552413316),(39,4439649310553496743),(40,2272848032462062309526),(41,7508039349379209),(43,105667),(46,8740317011438124),(48,2310319750283825712),(49,4493092856303804063),(55,34401497745),(63,65120340),(66,5505491426861),(71,40277924394),(72,7297001305485969),(75,6556273527832214),(76,54105771),(77,34397530128),(82,51452345403),(84,7755020648674987),(87,7472301445513247),(90,44903053),(96,9024756330103471),(97,24333591173),(99,2002345645007969798),(102,1847922567045941848094),(107,1626380856105914081804),(109,1201771839935802180136472),(111,28635650213),(113,1912738515754624294532),(116,8813170420271),(122,8813170423327),(130,23123008137),(141,8806837266444),(145,1201449382201932686321680),(151,8595173534886425),(160,8740317007768094),(163,66975412),(165,917802228369371332678788),(174,1663364844381114230808),(178,16929599869575),(179,7979392592415),(187,4438520929086411396),(189,1201449381216770267820048),(191,1021999329330505582715014),(197,4512334934207007),(201,1792600950456353108625),(202,4511847916955588779),(203,33476143769),(205,8951426734153300),(211,8775570506461841),(212,17618139168401),(226,26267917808207),(227,33461973640),(228,26199333828143),(230,44849467918),(232,13080368858766),(233,17548612031647),(238,28491950093),(239,16035842444965),(257,4475184080966464665),(258,15966584522793),(259,4277587614244097065),(260,14317311563400),(262,8316592447844407),(263,8989152118654111),(264,32122162831),(265,3826312857559310479),(266,17200854540),(267,2300463472057859519121),(269,25854794574409),(270,8949220450544149),(274,12113433090577),(275,17625666400439),(276,9024343348439209),(277,17625666899609),(278,4258095196422569005),(290,8812355679769),(291,17201405499),(298,7472301461252160),(300,26218413711),(301,3465180458405622288),(307,8315629300946989),(312,34273579167),(321,34279874207),(322,8813170685487),(323,3826419231399907392),(324,28635902600),(326,3266316945465090694),(327,8813159413295),(328,2180686582855100617861),(339,13150429730447),(340,32126883471),(342,2273153679652825934985),(344,8386960926002219),(345,4620072010825621551),(347,913172348584087846721669),(352,3897559349431937595),(356,4475784624112511688),(360,17553049613983),(361,4620461521156008089),(368,4600369248871464598),(372,4509449119886901),(382,5851777866760),(384,55929523),(386,8738941809258545),(387,603209014723209327892835465),(389,28640872469),(390,16039733436553),(393,9019453372170293),(395,6274934910249520),(397,8175235813941896),(398,6854421067176405022),(399,8743636203063),(401,1116409351345677996214417),(403,4085655701051930),(404,974563184882908608667791),(412,8775502729670297),(417,5851913687572),(432,8773783800074905),(433,4474338759325807144),(438,8813160993333),(440,4511930544058421),(441,44857597454),(442,4187095888100938373),(446,4475042307171708948),(451,2291817547998121767572),(461,4313721689099290764),(462,16384952213190),(469,8811677755404),(475,8671395410424470),(477,28640883348),(478,17625662189237),(481,3970676333407969413),(482,110166138),(483,28398357113918),(484,6768205724679711),(486,1996020207478249176729),(496,2346454020271432574006),(504,8317824275601937),(506,17626460667534),(515,66974437),(523,1040916716170090538890808),(525,17613566848142),(532,17625670315673),(534,4439156040803366550),(537,31762997),(540,13449243297347103),(541,8985096728695962),(552,11970669397682189),(556,974654912576335614063640),(559,8775502325964441),(560,615312449188450280218639513),(571,17067436208155),(577,1801254670434604534501944),(578,7259960828305030),(592,28397539991066),(595,1182883749941030953486),(596,4620459733375084185),(606,3429292609877130898),(612,2365785690349556040866),(625,17626474051231),(627,34288006815),(628,8811239546902170),(634,4512342593284628),(636,34416467657),(637,8597448950098053),(639,8740596324591768),(646,17626468547743),(651,13284240077358),(654,17546997218948),(655,28501420683),(661,6697835918612127),(675,34273578143),(678,158763969405764287012009438745),(679,4620001779502049829),(688,4512343406452269),(689,4257778744039118893),(690,1182883606588974440972),(692,6697905037320841),(703,34149081280),(709,8315629294612525),(711,11842745355919),(713,21380802696),(716,4258763493333869193),(718,25546276491),(723,16383071575697),(725,16042431721685),(726,17548613347999),(728,8072368540183188),(729,16316100618906),(731,2263913597650434350249),(735,4473914199233292820),(736,3357094071376838196),(741,8773783801650841),(747,8811238468959898),(756,26267917524539),(763,17626476960472),(764,4493340662768430773),(770,110162485),(777,16996433733777),(778,4474618578575067678),(785,4258448484060189836),(789,5850964174856),(792,6697835649908356),(799,6380351801078417),(801,13836277326476),(806,33216123572),(809,161921789160684080065631732701830),(812,1968079734653359570581),(824,34426680991),(826,8951419473783317),(844,3357022184479157812),(845,1173050259414548238626868),(848,17135757508249),(859,31870783656),(870,32809003720),(873,99676725),(874,617470062916791842435042436),(877,3501490389229841540),(887,4512342854098477),(892,21586252688949),(899,2273352648788817300632),(901,8670227573058705),(908,4511847916958734507),(913,917737791182355970986118),(917,8949219376785433),(922,310085877600954822724195354),(932,44582605324),(934,1783395803992955359365),(955,17073758900404),(967,4476740126137873),(982,28879257640521),(986,17620019797663),(994,8985301139927697),(998,33332753),(1000,4512343390969389),(1004,3429292609879495321),(1011,14820947135599112),(1022,1755797816258301607570),(1028,8807119615514),(1039,4476100595317551764),(1041,8174892081563692),(1059,17186955788),(1060,67219667),(1065,17200602641),(1069,14654461747279),(1071,4476741070124570),(1076,8806708829710),(1079,14539544233811482),(1080,17549413919378),(1081,2355858382584357416601),(1084,3897244069986906769),(1089,66684561),(1090,8807522268698),(1098,4582213355589885484),(1102,3501490389229839492),(1104,25953123982),(1105,33332809),(1114,8742383975229588),(1138,14248599954056),(1139,55975618572),(1142,51304526446),(1143,45664479769),(1146,66974398),(1152,28640880777),(1156,45656344601),(1183,51034486325),(1185,17626476934831),(1189,13449243308629559),(1190,16248966779448),(1228,8811240354044045),(1299,11566118412328),(1330,17626476936372),(1378,13357530562201),(1428,34409627289),(1431,13284239809582),(1433,17626462248593),(1434,8738937776406559),(1436,14592733424269),(1438,8742040377856180),(1445,1007656643328518358901386),(1446,14250479009430),(1448,4511998188476945),(1455,2310143833530216501),(1457,41759368),(1461,4582213494395928104),(1485,8738939661774912),(1493,6766277536264209),(1499,13215385854016),(1509,17615309307916),(1514,7472301440264725),(1631,25807876639),(1656,4511930280605240),(1657,8736601314180121),(1658,6344063994313753),(1665,6343651677453848),(1668,12389944682527),(1706,8600133710196882),(1724,1847922355939709315096),(1740,1210709359427564370160176)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b88ef61a3952a871a5c21c583ce92c8c5215841bb074803a0df8a8a0e082ae11981ba11c876a45da01a0738abe2bd897e13998461e79859139c03a139a2ce62c98ae5219fe5139c03a63b98ea330934a3fd9e2911cc4e600e847261144e700e84e6625808e62c44e700ea1668b3901a17d98ed12cccc278a41bb13982ae2b681ba94f876a45d84b236d44e700e922a482a2ce47841bb44d81b911ccdda61641bb76a897e0ab8ada94f89ca2a2803a625976a483920a7ad934a82898ae33d81ce06e8a520d5889e7d3446700e987a49c98ba63d85e6119994233080921da8061119c03a62e987a63da67249d92720ab8ada94f8db61da84710e0c03a0e041d30748746a36803a57095de5878d0e36293fa3738c22119961687c8a5a5839296584a4b222389aa1ce4467362803a76a897e4a5961299f92fe050908e36fa5120cf83ff40282523d2a6b290043f78149615074c74607443670be8009074c03a53694be546942a36287f2817a2ea05c81ce54381d25448cc201e9e290c6deb64a541d32b69daa6aa897e32b9e2a8eb8ff501ede5a4a5407399d9511007c01e01c807a074875a00f899e56f959a57595d21e98371074c75a91f825200f899e074899e0c695b267196050c6e47e0948cba6b3863a0028ff60059eb64768c3256892ee0508755074d60a5918cba97587560028016050931100fc2b61f4958a11983c200f408f87c9fe6284878e3fd407b01c803a01e94be507949252e94d27b387a62af831aa2f94ce0ff8366963407b01c808e01e943e5069426074943a86d8cae0e4863901edece0b187d22af831e0c683620b5a8be01e950252b9cda4069e9a78a9fe60d9ccae6aa800901ee8be32e9e2a3fd900a4009eb67f18f8e4769fae0028a7227f9aaa8caa5c212f8c32526a71a2f4807a52981c692c967a14842d77b38abea2f82c61f483620c690ce43295065508cba59b900a4009fc63e39fae0028a726aa8caa9c6807a519897a1a8809632686ea3e7408f00e94f252799c6546407300e82d679980721d195c101cc74679982b600e95a658781d258680724bf913210b960e1b6961501ccc323478d8a79982b62a2803a0c09ec201582ee01c961619c8cc21daa8e278a4073023858a0798c3276a88ca8ea807232b9e2a4d490050b5c74600e9e6650a401f0b5875a0fd801e208853e89685860d995ee56e8e3a254884a15c84e66cc4367007853e161a25a0d9859b37695bd161e25a0dc453f57c95b6575960a8948312a0c8cba33083b6591401f14f8586007859a5f099c6610459b362859a79e8e3a79c8252594800a810876a02c8cc2284a34e87d459b62899c65fb401f161853e166a2ce00783678b38366859800a40685f73309cf5007c2ae1da87b28069176601801e46aa8050d9c01679c93d20d99805161c53e0ab8a8a34e8cfe98f858617897c2610a86287945e332ea58e78a876a3fd9eb64768c32469a759161c586166cb8244d458733f82ae0be800a2b69daa94f897e157e2ce0ab8cba9639e2a1da87b23fd91768ba91aa4d281c65ff453f2a2844648898a6615922614f98e2a319e7a79ca85a094800a4ef8142330875514fd226615922259b900a7f19fae002a33e20fa759111ca8a11191fe61991fa5f5831214f9892a319e7aa16897e09493a2050823514fcd920c482ae341853e002a636297a5d681182528a38ba62c980f25ac453f2b6801676aa53e4e8897e4298142944988a0cf89aa185444711182ae14e800a0988cc214f8312179a1ba1da87968069176007983e475a80514fca8a647924a493a8c6a16897e4f5814210a823514ede72647983e364879611cdf6e3bd9769111c2ae2a28d3a34182fa98f800a00581c30ab8ada94f9daa1af8d062a28cba0708312364966e3b2a8323fd8a0a281876a1e58f2245da2ea47589020719831070cada4f5980a4298da6644900226a81c264143f70b583f61d64433508943e507a2ce50943f70fd844610c94d6671949510cc3f606da8c679c800a11ca2ce10c949a26d89aa4b290a653e444711194d652594b6137c7a6120ccba9634447111847337694b9111cd3a8b3a33a52687b296344338b386da53d43ff46d94b90fdd4b253b950653483121e5a83232e8cc206d83b779c80090e0d5de57d961e8b395c10dfc03a53c94be536a2ce54642d71d182d50dde05658b436734383650dccd8a7cba0b90d9c9a20508ac90b5c03a0b595de569836658742d700e82d60dc9e264d5876a05c837625b837e607994664ea8fe5bd857e43443770ab8376789876a00e837f3629f2e362a1663758c325f7437700e981e61e93ea2688142429842a944993a0cf825209899422b6a53e92ca5ed0dcc03a52794da546836734387b23629f2e82842d734e82d6789876a99d803a93fa58e0c1c03a940987a62e99420bec6be1b842d700e94be52794da5468cba1eca34e85942bf16e80e62728f8206741cb0e18301070c99a3d8419f0398cf25a5a175065c26617d8b05) (ReplayFast.packedGroup 6 0x89e437f3628ada29c801676a939e4e1939225f86d63d887890dcd892615a80e1b59f36002801639543371f4944292c9d820b19e1a0d89e6606d81d6194a5e234991690b5c49e24240730b588a6436837a0cd80721f49e667b394420c29d8292c940e4f5940229b86ee3b28a1e4044337362a0021e0800a2b6801692c82364ff41a736281a50b5c37a0cd90da29a83720d987d279994420b54373800a1f24d6801600243675ef935e5dd80169fd83650cdc2d20cd87d279994428ba82d6362a0021e0800a00581b66aa93d24df8cae0e49edd0b5c2d20b58a720059daa50393f64f5897e1bb890659b433701c8d8a800878200280164eea2ce1d193d101cc2d21d1807200582d7002828a339878209781a7364991d01cd40e88f93d629b81a5018c00201c8061074c98e029407300e8072570961e3628782585837a4bf823699f961101cc03a01c987a362837a4e3896e61b81c32618c2e4c29f29029ca6a34381c101cc1d2029807236287820b4828a095803a62ca2ce63b837a259896e8189932317833626191461439b19074cada029803a07482c6347837a0b59d8295a82364f742d702982c63479d7a00e9e6676a82d60dc896e25693c292aa28a0e4936d0dcc03a26e98eaa3aa28a0e498110b5ddaa25f8d1e0b18d8a2728a860b4893a4d28bbe3fd8dba32b8e0d074c0a63628ada00e837a0749d824ea8d0e08d8dbe4f78ff626a9eb63739ed63089ff64db41d300e81d24f6896e648823726190b5074cd8a00e81d225b93aa8b393c236f8ff67ada1667b5876a4db81f3073a2f1074cd8a00e9daa26e914662b8dbe7a6a2ce40698ea7b5a06260441c330b888a2a640a700e80a665080c30eb8cc25d940a701c803a62e86ba0de9daa4fa89b21d68ada64e8a860c8a0622d9981e3178c367234063000806200e95c2587a002586406301880737998759018c2d200ea67603f828a5018ce609691de6c09e761b7900278a8305013cba229989a633f894e3d6888a030a02207c88b9007ca667d88ba218a8d49000c00200e81de00785020138e3a01ca33e7f08abe4368a2e029404f01390da22981c256495760189595070e8da1d8404f00e81de522948e505946e1f690da8ba8a6622d91a20419472799804d007c00200e81de0a7801e38e80728cf90da02981bb9238761029d57656586da563407300e81de523803f51b9e7243686da002401f007807200f959255d959644a848100fc03a07790da00f80a60028a5a06ea1f25d68b8246d974906ec03a077803e1119775029c03a077803e4368016029975a5d7933e2e08f1d029c03a077803e2a282ae98f80a606ea2ce178977106eddaa25f8ada0aba53e5df855e5d840a700e81de0059776070853901cd48a51d948e137946d007c03a077801e92390da564957656588a6018ca6633f8d8a65c96bd007d48a523941651b848279987b251c4003000801d013c7da3fe40030008062013875a16b8e3aa4e404f01385ae01c80a62a2a47e8668252015a7fe045800a0a089be18e8ff64029fc6745a5da27b960623b8d921d5891e3c8411791f8a8a86680561f38fb299685ae0ad8ada00583c276a826a98a83ea010a3aa12888d690ca5b696e91be04584fd029d42650f941e50e966e32e8ff640290027ad9fc63e39fae0028ada005a1169c69432513a4b20f68eee029847901cc5aea3a803e92a81ce01c81b6002828a3398d8a06e94ce5319f7a3fd9eb684541bb330a1f20989ae229795024b781fe1d541b792a81ce02b87ce8ba944200f82c616b8a728ca9aaa36d8caa1a8a62a34985468c5852101cc03e0b594d1013c03a013942a57d95c25868a8a59b900a7f19fae0fd404f1ff804e00e94f252f951659b900a7f19fae01c406300080621d18d1e1f9803a799942a0ad86c21aa83ea19c82b634786aa00e8a8675e8e160bf92fe02cc142094808f268908e08d406300087461f9803a79995c2587961a3628cfe32e9e2a3fd90027ad8f8e3738c2202385fe0f68061023c5aa018e71a556400314081d206e85ae06d800238e9e72212800a1da80b2018808e16695b9023c37202395d90dccd8a3309786859406358295f217495d5000c002018837e56e95d234c83710dfc37e57b95da3628cfe59b8ff64029eb67f19fae0028ada84595e692c95e20e0ca662e896bd0dfcd0e8b396063628cba0be91a236e800a2998ff62b695fa7ada4b29328dcd000c502018960a57c911e44995d6591831236485e659b86be3418cba3fd90023b299e23b88ef617a8ed62828a162818716192868e2f88b461058b7a0004063140965e1f681ce924806106dc4321f6958606d837e36283820028a5e7dea1f23fd94b63b994b906dc1b653a43831f6a2ea2b69aaa32b8b863629e2a3fd9eb63738c220f38466795838252e446753aa11653843cf1f69702073a3210e0c1b68b391a2299a11653da4b253e437f1f6a2ea53b950653495420c48d92179a2320be86be59b8eca0028ff62858a662b69aaa)) (q (ReplayFast.packedGroup 6 0xc583f70fd93850c5c4824ee83164f4403f028850e00f9e720028e3a0db8522002a1f233087462848a5a88494f68a492c9148cd8a38e92c28a49af1143c0a214394ce51b8cfe148800a32da2121d194b9148c016684450f028850e5228d8a32e8dba4029fc67eb800a005a8f1143c36e143800a098a1f23309ace284a2121d19501143c0164b784821ea87464b2401f00080a20c3801e534975e0bf8e3a79c800a26f8746619836e4e8a8fa40498890bfd8920bf834f0db93a10bfc0165e6800a8159881007c002028801e2a18e3a0bfa33e002836e0d9834e4d790da5e684f72189b1e3059cd50d9c2b6347a19a169a45a1569dfd0d3c74638ea33e002826226fa8c625f830e330834e5e685caa3e884a1da8366a0c87c10d9d9061a199110d3d3be4f5a3e2a0c42ff0288e3a0db92e2005a292002828a33aa5b23309b3a8709b11007c00202882fe2a2834e00784f60d9935e5efa0963f1810513dc00a098874610b979a0cdc336139e5d6815990510bd40e97593d50cdd95e647809336489e5007ca8a272801676a940e4d7897e32e833686680aa1d193d6045927e4e0900a40087a23cd8f8e024a71a4cda2164fd8a662e888ba288801d0cdc01650393be74883350d3c36e00042ff0289542523836e4b880160028cea9758746541424b00581230db92e1028c03a02894be61e81220bf987286898460ad836e4e39f7e44c9ec281e969e61a825209242ff0d0803a86898460db834e4e3412300e9876117836e4e340a3048842e13980a213d424b02a8c55028cd8a0ad8d1e2a182fe0db9ec281e9a2601582ee275824a785850e02887e61d6450f0ad803a7df947e25989e64f642ff0ad8d1e0d0803a2b69d7a0d382fe0db82364f79ec281ea4b2227a3aa23085010bfc3420d38d1e0ad9d7a2b689ca362a7da9078a8600e836e08d8dbe4f78ff695a889a2279eb61409d323338cc64db9d6e2d086c224382fe2b5827677545032b68a863668b5635e44f710b803a362830e2b9836e4b384f654489be87c8cc22848a5a78a950a3fd9eb63c89d3277c88fe5278c2e7f2950d13dc03a0db92ce2b68afe76089b2542914654344e7048842e38f8d8a0c38ae600ea33e5018ce603f9e2a66c8262137cff64028f223a09fc6228833d11ce33e03f442f0d0803a54684728f0803a34782b67df9ec281e91325bd80d20bb992e221899a2ea8a26650834f0d3842d0c1d8aa45198ad072c9e62a8a1f9048c03a0778122072836e00e8d8a86893aa8a4a33e0afd8aa27998b1072c03a54681ca0af836e4faa2928cf992e6509b1e71c41cb00e99468cf8305048c03a0778e3e07282be139836e00e8d8a86893aa36f8ff64028f527ad9fc674c97de16c84de0d18121137cd8a00ea0a23758a1230ba1f262ba67e62c42bf00e9272546927662e86b65bd836e4faa17687a80e617182520aa82b26fa8e4608f817225f89b226d84de64e992e1a19941072c03a0778e3e0af84e60db81ca89787b64ea8d8a16c8dbe3fd900a0d18f527f1812312798ae99f812262c98aa098a239127cc2e1b941cb1d6836e2a1803a0778342362a1a29f7920e4ea849e36f881e1c887261c78ff60729eb662ca0a2284a1f1139c03a86894d90afc03a0778e3e0c3951a62e82be0db93ea12787ae60785b20d184de65082623308dc64028e827f1833e7f5813a321992d137e67e9d39daa64e992e25f89020e68f563cf9e9a9cd8925127dc5e30784ee13d9dd26969bfa6dc833a6be861270e86327198d662d79c5a8d78c6a71842bf00e98ba0a9927649c8a861d6830e0d0876a20787221c9871e0db93ea16c81ca65082623308dc63fd900a3a28e827f1834a0cf9fd605c813a64b80ea08b41cb16c8ada9d39daa0af8b6600985229ca8b32072447b0db93a911cc03a651845e8f044471b595b910cc98642f441730c8c2e60443eb94998e90edc58a159419b00e80c30de92fd01cc03a018c37a4f04003000806201c8e3a03083b65758d8a0de92f2005a29206680090edc07203083ea36287820ed43eb5659e7200287821d18d9258240c30b49e72002828a096837a0308e3aa2f8abe7b383ea105896e8ae8c5e6cd8c3230b97c9105d3864cf87460fdcdda4e243eb79c800a26f975e4e8874625b98661239889030de7203080090dfd35e0cdc7464f5407301c833657495d60dc800a0969acd0dcc01667a433709580720b48336002828a339828229889ea09796450cdc07200599e606de00201ec37a4c4407301c82d206d88a6436807a1f49e660cd94420029d82298825a0df89ea0de946901ec372002837a0f69892614939e362896e36f807a62143db096a80e6b3a5d27cd439337698610dccada0059daa92c897e0de824506dc0720b48372799837a06d800a298825a0df89ea6b3946a25ba8ea34d437f624a5d661941b71f4a2ea5109e660059aaa4e7933e4e8938a32ba58e06d87a64d8437301c8372362837a0df800a26f8a620969ace61f98524e7896e621888a) (ReplayFast.packedGroup 6 0x81b600784c21d9800a0968a621d88e3a0da837a0dc83be79982820f6c9ea57543bf002825a29883be0f6828227a43db25b8d8a6b398526218d0e2b043bf0f698910dcd46a27a93a106dc00213087621d9801e02881b6799836a0dc41b700084c21d9876200780a20da837a06d80164bc41b7028837a8b782d22b6801679c9aaa4e893864e78cae3438a6e1b5a2d902ec28a12c401f00080ba00780a2130876209582d279981b60a2849e0ef84b33399b3a113c36a0a043bf1ef8a86347a1b635f844e18186260ef8699127c00a29882d20a284c21d89e6638e8ce6097836a87c964506dc4c21d89e6606d448338e84030da99e506de33e38e81b502ec01e02880ba000432b0539a5d06fc4c21329b2e2fd9ad102ec2d202e81be0a28e3a09584c23059b2d06fde7202ec0ba06f81b700581b60da837a800930d06dc01606d940e0db964506dc36a06d41bf06f80bb0028a620b4828a095a1f202e8b7d06fc2d21308ada29c801606fa33e1d88846450a2de6aaa5c2306832a25284cd0cac3228cf883e2b689ca13087320ca8bae5c081310eac36a58643830da961d0d3c4d26de419b0da8199092c45677642479eda341033c3d268e40a3028800200780ce0928a8a0918e3a79ca8c60db836625f834e0e0a8fa3628dbe3fd9eb62b39f86613438386893850d3de7200282620c383aa12c42470d3824600283825e68401106c9b269ca1867304403362852212043831308c160db84c20598ce651a83f5091c30e0059daa25f836e0538e7e091833e26a82521dd434f0c383820d380090ead00a3a0a3410e0c4c2005a33e06f8166305814e68d87622119a5e13386221ca9a550aed3ba0e293b1092c24a38e82ba362814e36f900a6848f4a79ca2920028e9253042bb0928e3a13082ba005800a0a28c160989b2d0aece3a79c800a0a2826206e424b130824a5338d8a33f8dbe3fd9a123d49eb60058dd29c4800a33983465248cb63059aae12782b9092c24a002828a33983a9092c4c22b68016059a33e3058086092a4b208d92d5092d2de4b48cfe362838106ec4c2053816668c40cf13080ce2a2824a1008c161068e3a0d981ba56e8d0e362814e4199a82572a8fa059441b1308c160028ce606e8282574814e8159a7e571979a059440309284c2305800a0988a8a330840238e83666cb9d0e725a2621988a9e6e744031308ce66ca96720fdc14e69f43cb6c79a6d092c4c2005a33e0598c1606e824a02192f1092e33e13080160598c1606e9daa79c8d8a36f8ff67ad80864c38cfe0e0838a4c089aa4c1408704f859602141bb13081b9033c4c2092800a0a280ce38e8c16a319b2e1d8833a0989a8250781660849141033c00a0a284c23398c160ea9096533909a5078d8a33f8cb6297a58e053a05681190661da9a7e5308b9e2e994c68ba81663c980ce51243ab1308c160988cc26ca42ff79f802d0bdcba2811424b00584c2059814e8cf8c160219daa25f84c215e85964af92b20bda01e1d8411708d950d007c01e00040a300081160c384c2007824a0288e3a79c800a0db82fe4e8979a13d98810bfe8c625f9e720028262053a5128d040a30bf80a2002830e0d3c26233083f68d040a3005834e2b680162a2830e130814e0db940e32e8dc64028e820cf8252028903e9b08b2e0f28c1a6d9424b007814e534830e092800a33a83a90fdce864038dc5092c24a00743ab0cf8e86403a745045c002130803a04594d261e81ba575411700081161308761045c01e0459e720028262a31897e0e4c14e94482fb10aa341045c01e045800a33082620bea48e59183175d9a5d90bed43e5509e6688c82fa53b4117007801604583169239daa591931225f8cba04f859637190024018f8e3af8fc29c684da9bf956e0ea8b9e2e885b611f80f258b43170058a722b684c250f90ce43295424b89e66450a2de04f94ee85f9aaa1afa3029708c1a697411700780161308116923a33e4c495b604f8576305816602141172b684c250f95421f19e668b79f3a53b8b6a6aa82c21afa1c697084023068419007c4c21d94003000836a00740bb1bb86ba63840a329f870e7bd403f0db92cd007c002028801e00f8a8a02e8e3aa319e720d9897e00281164368a5a87c97468309f8632ba34d045de722a28e3a0d9836e1d19e720028e3a04583f65e6a8fa4fb901a7e1984a451984d045cd8a26f830e2b9826233084de78a40bb0008116002831643680ba2969e2a87c89ea3fd82527ada47e7e197450c5c00a0c5a47e094836e1d18d8a6b3850a87c8cc22848a5a88499025e693d10c5c36e00283161d1850e5e685220e49851148cd8a33f9ace2978cb6094a04685d99d5143d46a4e7a3e2963450b4e7979a120c9e661f4317098a1f23309ace2969e2a3fd9eb67e193ba5e698c5045c0160008d8a04590da0db935a4cf8cfe0e04117362801627283160db8746045850e120938a1429361143d37e67193d1120ccfe1208cba88487ba4da4317005836e1d1a3e2))) (q (q (ReplayFast.packedGroup 6 0x1c48a2a342834a0639db200183950d3e47a3fd9eb67e18342064a07a0dc40b700e8e0202d834e14b87421d38e3614c801600289be152943a59196061a68dda57b454b5b1896e540848e54c4533305816614c96c60bc80b24c3453307e92dd14bd61a5b195150d3c03a3808e3a38b8a860d381c250a961e91e832e0bc900a585825209c9fc688ea79a58341c35b1896e546950e36281c10d3ce2e38e803a38086c21d2820e50a961e4bf95f60238dda5a18371083d6c654692ce53ca47a3768ff63e694da7ad950e736a83a52740b738080b6083834e20f87421d3884638d8016305800a09685165918246564451725b8016002874e8358286436a4065eb434f00e8e025868e3e25b99360d3a0621fe874a8bc981a077817215e90d10d3c98649b875e63c8d920c4a28a3fd90de30d981a16c8155083c03a17d874e2118c16059837a8359c02697935a199834d02dc03a3808e3a38b854a1b2961e362a47a3fd900a4019eb63d28ebe3f086ea57d874a0778c1605380b65778d0e7b5929637395a65848c2206c8b4e75488fe583899a24b40b767e820e569a6ae821955a16380b6700a4a2583853214b9d52584420f0539a5e30c857a3759c02047820e1459a951bacd8a2b88a86376847a57796161b9cada9d38bf11b2c96e1b2a0621d28c5e0778c161b6993a6078c36089c57a70a814e2619cea0899a791b6c74a305896e8188c5e1059c8d1b2c75e99c896e44183ea36f8ada5de8cd614e9daa90ca74e402827e25f885e7d5974e8268f4a2498b0e2c48b1a96789029ce96e91abde661a4c2c61a483eb99c896e36f8ff61ab83ea63d46af25b83121ab993a44299411abcae211e84b1152ce2e38e803a38086c21d286ae15280c11b0c1de1aecc1605983291acc5de69346af0de85c34fa93c237693a9152c2da0e8c2c699c837a1a493ea4f0896606acae211e415720281aa18c83a205588f90f8c96e02b9e66a3a8a8e0b18806849875e0e78b9217083e2152a2ea31685c60ec9bea1cd469f26899a213b99851a6ca8a866469719686a11a4cd1e2a189ca2b68bf23359daa23190151a3d4f681594fd1a1d902645990e601868330d864119ed63612fa06519cc65a78e465363298de1a198d507ed9fa07e9a5d0ebccc20eb9e9654a464b3cf9e9a9cc463f1cc89d118ecc2e265a3f118cc1aa37a43270c98c7d18ad90e7679901189c996853462326887e1185e0ce9b046070da845e06445ff117960e5858d8a17f42ff541952a54f82fe8a245ff0bf9f7917dc37a4f945e3178896517ad51a54485e3362a57682e45d332b89f5172c5ae4f945b70de9519169c5a625d45af0de9515169c97228ca039166ccb62979f75008c022880456f00e936d05bcd6235a8d5615b41535ea94bd009ca72009413304c815205b458711ba20a1a59dc515dce0a4fa456f03e81022a58fdd124c08208680f9078ca829af81e223a407f01f8e5212445674bf858a56945639dd95de56987b2587455f06a880a89a455b2af8aba2029f45151ca8227c418b0ab883505fc27a480417705fa3b205d818a4f7417f4bf961205f95a512fcc2a58f416f05b84bd0ddc37659040970b1869a9968f9e0258361091cd8a6b388ee0914287005874213086660a1818645d8c623ca84cd0a1e2ea13082867c0801212bc56e12b84cd0ddc376591453f3629ace11e93d114ec66a1998a01125ca561258c0231883ce1e142f7362a47a3fd900a7ad8e820cf825a0bd95324a5846506fcd8a26f82f654c88ee5498c2e26381bd148d2de0db94390bdca5e33f8cb612e82f68849d7d12eccfe362a0490bdccfe53d8d8a0bd44972ce84b9085d8f211795f500cd1060b484c200e896e799a0621058c5e72382e268580560a1965609080321c7849608584cd146cada25b83228189d8276a841631785027238a4e0b883560869a15132c03a64aa40664d44c76af9aca1319add093c32e0938322132450f1179429142c03a5858f7658344f755686d257744df9768f7a79d8e86400833e2aa9f79134d78297597bd127cf7612744cb2a29d8a25b82ae856a82e0d580aa1468172498925217e925912cc96e00e84b264c851ea3a98150fad8ea0fa89864c244b300e8dda62c449f094948e5e097be09ea5d603f408f050808d11ec25a26f83128a28ff64028f223a09fc60cf891e484444f795977295695790f6cd8a296948a33f8ba281243bf5448cb6545437300e847a577421300e95f60db93c106fcae239a41bb00e95f6577a21a78a41b700e95f6585961a18f95dd064c03a5d592cd02ee40229c8adaa0a401f00e81424bf400300780a200081b60ef84c21d9800a0968a621d8819279980ba86d8cae0da83d902ec00a09682d202e41931308766002825a0b4828a1d88372064836aa3199ea56e95d626c8d0e362814e41995c9064d142a3181ba818819208782126b981be68c4373002825a0b4828a3399b066cea21e1b386d65ab844e002825a29887c6212837a17383710efc0a2) (ReplayFast.packedGroup 6 0x2b68a72272845e9d39daa168960e25f95c23d88c09012c4c20a3940633980fe0a2845e012896e0c89f721fea2ea02b9f3e0b082d66fa833a698404b50a90fe43d95c28a582561e08ede1d48d0233e99ce3638b463a780490a5ce0200e804e18d800238b804601f875a545812b04a8ada27285a20ea412b61d951609582d501fc75a0009f9a01f845e5708cba369900a4009fc63e39fae35380fe2e8a74e583407f1d680027e68a8a1d9828e586830e01f8ada9d38eee59e992a33c926a49b82f20c09c7e67e82760e18baa22b82965bc9c6e12985c6311407f61d993e5018ce60988dc64028e827f1833e7f589ee04e992a24889b673b84ee08f4047013863638080021d6876600e804601f81290b5d4061be407f38b8e020b592ce8df9e660c89f7227387fa4ea835e0b08d067cd807d0b5ce2e38081fb0db837a50a94be79983227dc89ce1fe94da0d782c234186e201fc0fe76a8b6a257807d04ac0460138636380800238b803a172407f0b583a5011c03a013863638080021d686761d9828e38b80027e68a8a0bc83020948a420ad82b2090804613b84ea01f80fe2b683c209d81fa4e3905e77580422b5812a2448fc66a5932a16a817501fe22a3418371011c2f22a2830209082b20ad8a42094870613086ba4e3906241793aa341a22a03f8ada76a82760e19dd60108ad6129812a2448b6626e8fc62299c0267e9a5e6f59a96011807d1aec0b20bc46777e68e2e5cd46370138e0238d80010e0c38254645b7073950d0f9c5b64fa40b70f98591018d76627e404f02d8d3a18d80fe2b68a720138e3e00e86ba0188da21d293320778c160ca40630189daa26c80ae2b6853a25fa74e38080b6013845e1808a7234e8e3e00e95f663983e23d8972619d46bb01880b634e863603f9daa26c80ae2b6853a25fa74e380804e117860229c8e3e00e87061d786ba1c483e26788cae19d47132e7a6ba9be4677272867681f827e2c28b1a9ef8b565958a3a379809e11da6fa71f46bb20b960d18dc0b6018804e34e8e3e00e8e0218d845e32d86ba1c3874a305a6ee724866e835942a0f894d91c3d5f653c83e27cd8d0662546f781598e51aed6c61a685f518dccb61c1848a97599e21d782522e78ba60bc863651545f79bb95dd177ccb67b799e24008ba63e396ba341a20d134c59604f9c2e3079a21018c0b634e8e0200e804e38f84d217786ba03f9daa25f8ada29c85f61d284ee01883120dea28a66590024048f624f7a4b24f645f70b4875e30585d617da0d61fd9062417827e1bca37d177cd3a17780fe14492ce17d84ee13a81f917dcc1605981f9177c6f6177874a17d94f1177c75e17585de9aba6ee53693aa5b1836e57746f732d8706678875e17d8b9e2e98ba24b3945654285aa7a7949e429950d134c0b634e8e0200e804e38f84d21ae80fe29c89ca1bd874a018837a1c38de63aa8806202856e1c483b211f846e2e2809d1c3c03a01380b634e8e3e1348e021ae80fe0de8eaa1c3a6c232b866a6788b9e2e9847e4ca470f417906276a8a72272866619b827e90c88fa1bc856e1c384e21c4d32a97da0264ea470f11f846e77d88d20f99da51bdc1de305a0d67008166199a6051aec2d27cd848a341837a8df93c22d693a9134cd3a00e8e02134874a1ae80fe76a851225f92ce53c83ff8a2808e05083fd1aec74a32d85f653c99e22e78ba69bd945517dd6c60bc82529758211134cd3a07785f603f851213445f70778cb6371900a7f1a5da09482f2134c29e4b3404f02d8e021d0874e38d804e005800a1668d3a17d86ba09684de05384d11aeccb629795068a299e24028b9e2e89fc654a89e226da721013ce3621180b6380874e01386c20de86ba4d7442f34e825a0de842d1bce2ea44e46c333f8a6e91e8ff64009eb63e391da3568c222e78c1695c404f1d3874201385f6523829e4b845f72a2a19a0bc825209e800a975a22a34198a5013c74e1d085f607a86c2166800a29c8ada76a897e013a47a3fd90027ad8f6284592d292c92d5013c29e01394750a7c5963059c01013ddaa25f8ada29c8d8a4368ba22998f620138eb640794820a791da30883cd1b0d2b2505859604f9c023079a4907ac36e07a92c917dc2f2094827a6b380090d3cd963e843478e495dd02dc0b60d385f620f87421d3884638d8c160d0836e71788aa0da83466a586c21b28a8a1a6a24a061a256472a49206846cb55087aa54046c34b7869a8f845f702d834e00e8e020db830e4f9836a5458532077839705382f20e5825290945330db93e61d298f28a2900a7f183972a282f2094827a09c80fe9e6a23a64a434f00e8e0238e8e2e0da8a860d3951a0db93ea0cb82f2650825209ca79a64b899a072434f0c38ae6362a47a3fd900a3a28ef67ad8e8274c9f860d3818e077875e305814e8d082520e582f2536439781e85f26659a5e5278f2225087e623f950e7859206472418f0799f8618784c21d2800653c869a62540077e18d8a0c387aa21c9d3e8288dd6)) (q (ReplayFast.packedGroup 6 0x2cf8cde00640670038e0238d80021d3874201d80160028e3a2118046305825a0b4806604184e60dd991e0698ae611e41076b381068fb40670b489b608f9f02672400f01d8e0238d8e3a211883e00396c625b801600289be000874e1d0854a297806a01981be7b384ba0c28ba222c868d01aca8226d9d8208f823a2af8f2a0d6806a781406726f854a06f8a5e12e8ba21a38dda537400f3808e36000874e01d883e211874230580160028e3a003869a03188a62a089b6436823e08e81127c08f2a019806a23a81e22928a46785a6921aa865e2c784229459b9a13189de7058c7273340c706f80c650b952653d8cfe32da211031c3da91e900a3d2814e3a4400f01d883e2118e0238d80021d0874e005800a26f8e3a031823e08e800e3ca818601a813e9af82f6541848e54d42f7362a47a3fd9eb611992967e1943104fc23e0198002061874e3058742005813e8398e9a3ab83f22f5840a41196d611640c738089b226d80c604fc13e06fc2fe550413f06f8aa604f83da436413f091833a0bd40c70bc825203181070918335031c00212790d9025cd9281140770258076011803a380810638b80025b1813e41892ce4fa8ae2362a47a3fd9eb60c5874a4f085c211e9cda25980c615b43170778166305814e058c2e266f413f0de803a01d8e020418e2e00081621d281de04f80965b1951a91e900a40181663058f4a3f099be2688f9aa3986229bf88ae5438aea9b94163041809601d8161083c2c632b865e78a86a23fd87fe7ad9cda52741633808e2e00e837a08341070258076011803a3808106000875a07b81624f941ef7e69e6626b41637e685ad041c0965b18076011803a3808e3e04192ce4f986d64ea8b5a84a93c2180848a03f410701d8e3e025804600e8e025b18342041874a2d687fa273a2f244ba3660f583a6195846e1b185ee0de852d041c75e5b18106201947a0b184e284a944234ba66a3fc831e0d8860207580fe92c837a545815b8159509041d6c60de951653c85ee36486c60ec80a276a897e0ff40a354594da34180fe0ef8a5e7dea0464028b9e2e89fc611f847654289e216a8a82224a155025c096380800238b8076011803a028837a4e386ee4f940b358686ee57040a30258076380800238b804600e80a20db961a50a95c22a286be86695dd028ce020008e2e011803a4b393e62a2a19a12d409701d80960b4803a8df837a025c0760258e020648d3a14482f203f82520c5409701d803a5cd8e2e01d803a3808e3e0648a860bca19a094808e10540773808e36000804605680761b5874e1d080a238d883e38080b210b800a1808c160de93be420809609f99c902cc04605680761b586fe29b874e1d080a2211883e3808cfe362a0ea0028602305837a02c99ca199827e318816613340b3436904204193422e88096811827e1744077056874e1d080a25b18e3a38d884620f8e0201d948e4b890ce54190ca165813e0c48d9236f900a4018e827f18ebe0cf84d6094848652c86f202c8a722b68c168c0808502cc5961d3800a2978cb627884d219795726fd870a70340770568cfe1d3874202896c638e8e36211883e380816229c8ada76a8c1602c92ba40c902e4b28dde4af86f28c0807607ac49613340b32b68a7238080b216580868c081ed02ccd8a33f90da2e88a668118cae02ca6c1058cd8a1d387420029ace7de8a5e32d82523fd900a401856212ea58e7ad9fc63af8b9e2e88ba6476a1162788c6a05892d27a792d5058c74e1d0813e13484d6197866a55c9bf611f870a514415b1d3874202896c638e8e3620f804638081227e4874e0568c161d387420de907a41d935a4f4834e6728cb24df415b002825a2b887420de853d048ce024b79542540948a0d3a47a52b8ff64019eb63f09e5618e94eaa0e9531028ce36380800210a874e305874218080a238d884620f8046380843201ec11a1bf86d6048836a01e41230da837a4ba92fa4bd92e60d39e3a4bb411b76a897e0488ada29c8d8a07a92b2505942604f96a2165834e6938c22506a3020568162046856910cce3a1208521028c42a38d8e0214482d202841ef05881ed10ace3638080020028e3a38d884620f804638087421d38c1617284022978c1605985ba32d85621298dc64029fc697689e2094885e835a6be05392e24b292d610c898610a45cb1d38a8a86682f219682f20948316059a36e05384a66959a6619f93b916ec40287f8cb6371900a7f1a5da0b785ba2e884ba048c12250f45bb4b4836e50b45634368ba212e842e52344031008521113d7be113977d0c5ccb60c5450f64f992a606868264d44ef1439515080d516544a6ee53641ff58685f658541ef07b9a8d07dc1f65d0933907dc20207d81fe66d44a716599b9105d2fe4faa1a24ea43c310591ad0d1c34616e85610d1d2fe4fa87b64ea42974f989664b3825e4e3407f01fa38e62e407f1e48345013c6ca50e404b39b8615011ce0200e804e18d800238b804601f875a1d982960128387) (ReplayFast.packedGroup 6 0x3058e0201f80a603e90d9046c252a3740bb2a28ada09e8b6202e40fb91e8ff67ad91da29784ba0538c6a69340a72298a662e88fea12e800901fc1663058e3a011814e0219a664f4907a41d87aa9d6930d011e36e463813d00ace36380800200a8e3a38d88461d38c160598046047800a2b6853a982a91d011c07e1d38166305874200a8e3a38d884620f800e02a80460028a722b6853a3ffa60a43688a6040a14a846a62e98e88f9011cae20598e02011859a2298122436825a112853d01fc74e0598c1638e8e36211807e047800a2b6853a98295960db935d011ce021668d8a048825a298a20636f837a3fd900a4f493f239b834e0b9937e011829a5a640477ad8d8a4ff898e02980460ae407f1d3874200a8e3a38d884620f8e0201f800a10c8c161b0811901fc59a100402b38d8e020008e3a38d884620f800e38087421d38c16059802a04e8fea002811e01fa8de0ab9176073805604b80822c580fa98b859a04fd1929d6411f0598c1604f866a7248cb6047413b229a4b226a90da2ad8b168678552753407f3058e3a3808fea0028166166832a8db402b38d884620f80ae04e807e806a75a45d831e00aa492075413b1d381663058e3a38d8846003813a75c9daa8f5800a04fe60a436a0565ef413b1d38166305874238d88460038aea26e88a603c90da2c5a60a8f4999a2c3a61638c407f1d381663058e3a211800e380807e75c9daa8f5800a982813901fc74e2a28e3a38d884620f8e022ba89ba22990da1d381663058742982853a01f800904ec59a8db411f5ef829e503407f166a47a3fd9eb601f93fe0db963501fcd8a30b929677c8cf601f810f78f82b61a5407f4ee829e1134077546950e08d951a5429512470950d01ad60e586a0565854067362863a3ed9eb6189929605e95dd011c2c64d2400f019800e01d804600e8e0201a8e2e000807e1d28c16672866e043896e8188c5e0f082e2685410f0778c1604399ca07782d234782e205399be7c0a74e140410f079836a587a47a5778d8a0538ff61b38d0e7ad955a828834634390667b5961247295a501fc076003806601a875e01f8e0238b800200e869299c8a8644180020fa89ca2b6977a3359daa9d3825209fa07e1408b0e2c6a61629396567af881297186322b5813a0c2a7b60cf407f3808e2e00e836a01bc00258786ea57d406b01982d20038076011803a3808e3e01a806e79983221fe89ce8bc807e02dc9ae1b7407f1d28c168d999ca196887501bc06e0da80b101bc74a0778c16672865a0ea845e1bf86d644090fa55695de053a6ae34ba6f21fb82ca329816101ac076003806638f82d2011803a1d6875e01a896e0f880ae01b86c617183b2055846e8829df60b0836208e83563798aee26d885901bc2d217b86ce62d406b0038076019875e1d6804600e8e02085806a11786fe1b5848a55695de03f85c60eca07629c8ada9d380b611f406b00e83a9019c00e01d803a380806638b81c2380806638b80021878d3a003804600e806e1c1874a077806a50a951a2b9830e362a47a3fd900a4019eb63a08ebe74c9ea68d0949e5368702094a6ae3bc977a5158ea6544858e26f811e3c8810e2f9849901addb62a18e0238b80020bc866e35e8b9e01d851209ca79a0c08a4a0a6a24a00e800e01a80a215c800219682521d281de441830e8b98e8e3ee8c92320897e3088afe2ad8aba2af896a0f0807e08c813a05a833e1cf8e861da900e0d2a47a24f993901fc1a214d9f3d01ac0763808e2e00085122a182f209ca79a76d866e35e83020ac8a421998252892803a003874a0778c16441806a0109dd6104807e0c380a3142961d01fce022ba89b218f84ce04e9de20cf8d869ed406f01d80663808e2e000800e00e875e01b942a546a47a3fd8e8a3bd9eb6063406f2a18e2e4418e02000a07a0bc9db60c08512892866619b82720a682b235ea79a01b84ea17185b200e8e2e01f8816380804699c80a2049d61e57d8dda57740a3380830e028823205c834a7c58e8d028c9b20878c5e0f099fe6e29a9e10f967d01bc2f209c806a0c99bea010822e0498d6e13f406b2c68b2aa068bcd019c03a003804601d80665b1951625b950e3808e3e01aa06279987fa273a2f252789ae30881720f790d21d2857a436406b5b195161d6875e53c83e236485ee1b185c60ec80a211f846e29c8ada9d38b8a16440670038076011803a380806613b8a8a866806a04f8766682823e36882f22a2830209082b229085c601ba81a2b682760678e467758e4d01bc5c60bc8a8a0c082420aca19a76d8a3e0a4a34601b90f2078a77108fc23e0bdc45e5708fc6556423f62d98761ad96f1078c22e08f83d63b689b611ba72a2f5840e5bc845e556413f0bc8a8a14482721d280fe9e681de04f845e32da726583413f586830e0e5406b0bc82521d6875e085851203fa5d614c9619019ce3e003c076380883e2118e3638e80021d3800e0198c16000874e01a8016002825a1d0851683a84e5044cb1a)))) (q (q (q (ReplayFast.packedGroup 6 0x736408753c8dda536404330881b2169400700e80060d080260048e02181400700980120018e020218001001c012001802602180121d281de0098e0238f836e010a3ca0c38ae6362a47a3fd900a4019eb63a08fc274c9f860da94da527a3429ab8252515977a163951292889be279950e3c8950a23f9fc9001c012009836e001808738b80470da9515001c012009a3ca3808012009875e130875a187836a53ca47a3fd8e8a3bd9eb600140430d0a37d009c03a011800e01080121d9875a03a80e62a28e020008e2e7e682f62f58e025bc992a586899a2ea80262b68aea5018ce673840275bc992a2ea899a61d8af608a822226c99362228a2699e993e606802659ea729011c042004800e1d9875a0118d3a3808e3e7e6806603f8ada2a28ffe2729daa021a4b243996ee59e8eee094808e00a84b64a6406701988664e3408702b8a8a2728ada3ff9daa26e88ca03288d6906a432900a64e09a86620bb8de636a40670db95c20078262137404701080121d68e0219d8001010c0120038e020108d3a38f804600e845e01980ea34e806a7e6809603f404700e80120108d3a38f80867e69e321d2800e38081660268d3a2a280fe2b68ffe09ea5ee2298045026c16602a8cb63719002026804730581de053804603c99f21ac409b3e38fce10d89a69a8408700e8085024d00a7f1811a9764087004804234e8e3e0038e020218092025c0961bd922a48b80f203896ce02698961b4a6ed025c11a9754087004804234e800e021809302e80fd021ce0232d8a5e2a2808603c82129759ede094900278f8f8e0dc85de81384f60db9329021ccb62a286f6975825278f80860dba05600a408757780a657d8d062998ba202540474f6836e5834043004800e380804201180e603a806645c80861d2809238b803a07799425bd992e218899a2ea864a3eea0a9024cc1600e8bd65bc992a64f8baa9134087380809238b808625ba4de00e850d024c03a99c9942279992d021c03a085992a024993d019c0ea05f404701080460199e7a094803a38b8012380808e4fa406700e8012010804638093e6046808d011c0120118e2e00ea385011c03a5cd40432a280120038dca38f832e0118042043806600e824d019c00e03a80123808d8a372803a91e80a23fd9eb67e182bd010c0123728e3e86f800e02f80ea03480e6441861e2a28e021d781120198d1e9f69e3e0ad80866fa8042196866e20684a21a9901616c83ee7baa899044cdca441a8ba00ea7de3769229019c012372875e13081e6380803a04980663fda479019c03a3a28ef67ad80067e19895011c0461d280123728e3e2a2800e380810e019a8da7899e7a4d585d61c786660828c16133803a077410f34788be78f82b617c866e18340670598c16372803a0778416019836e584850a26a8621011c0123728e3e2a2800e0119e7a0ab865a19b810e3478d421a9a39e405410f011803a0048dca38f9e7a0948e0202385c1011c0123728e3e2a2800e38080463479e3e0ad8056196866e1a9a3e6405a54e186876e2ac8afd03ec03a5854047084804637680f9011c2120db8dda011410700e93c103ec03a57740c700e92fd029c03a5834087347810d011c03a4ea402b00e93d9004ce363808002004874e1d0802a005800a38d8e3a0038e020118a5e26f801632d8dc640290027f18f8e278808627e885e54181be0c4901203b8a8226d9d8254d8ab6223896a7f2868a239408729780e603a84e6094a47e218970680198c901fe056436404f523848a5e04047069991e5ef8dbe0c4900a3a08f4a053a3423a4825a657979a55040131d38e02003802a305801600288463628012297886a12e9f7a3fd9eb64768c6a319833a693822270640131d38e02003883e38d8e3a00a874230580160029106211807e04480128fb808603b8246096804e9619461004c96e5958046004805a01484ad021c0c6096810501fc74e380800e20f8e3a00a87423058016002884603980d203a887a01f896ea378286011407f2f58d8a01e807e02187aa12f8bda7314087279990101fcbd672a9cae31e9c0d01ec97e26ca47a3fd900a3d48f4a18a867a7ad8d8a21c89e6653404743691465eb402b38d8e02000807a1d3802a38e8e36211883e0038c160598046a47814e0219a4e4b8940e163857a0b786d64cd938268a86724ef40470598c1638e8e3602e800a011814e0219a4e503858e815933603c93f5011d0da815804501ec07e1d38166305874200a8e3a38d884620f8e0236280a691e80863fd900a7ad8e8201e80fa476838a3088c32047a0ea0028ada76a853a07a411f4b583ce4af40fb04893d20c482de8d0407b029807e1d38166305874200a8e36211883e380843203e8079029cd8a01f874e1d0802a38e8e36211883e0038e0243688a604080a60478cfe2998ba2158a0460028cae29c8ada14e8ffe90c88da852411f8818121029c74e4368c161d0a36e299856201ec00a180807901fc74e1d0884620f80ba0028166) (ReplayFast.packedGroup 6 0x9c14200380ba00281e6001874e05980da6c780262379a6e436402700380ba03681e61d38166006814200180263059a8203ac36e01c404f250994d009c74e1d080067f08abe2a2818a0ab84065b1a8de013817202a805609992420718025036c1e6003874e059814202e801a00188a64368c166a0836e01c965220ea5e502ec01a03680020de80b9036c00e001874e05081e60598c166a0837a02f40d70598e0a31240c35338cc28779525013c0067f08abe594818a28b883a15381ad006c01a3878001006ce1e0798006013800e1d381660028cb6050801a43688a60f2404f38780fe00381e600087421d381660308cb6006804d030c1e600380021d3816603f8d8a32d8dba4029fc600b90da006c00605180d9003c006035800e00ea33e64f99463628d8203089e63e6992a26a9935003c0d600e800e001801a039e33e650401b38781422a284de094836e792961d003c0068cf8e12035803a03a80e62a281e6006836e08480fa160800d03ace1200040e700e8e12079874a077814e0019795036da8655c9a81035c03a16b803a0de951a384803a0de80d653c83120798006064a33e03f89be8cf951a36585ea7de876a1e98ff689a949e25085b5035c03a16b800600e81e60de951a38180d61d28001035d51a3818dfa07740d3305a6a5032c85234782b619786a68f98249030ce0a65140bf38780bb382954102ccaaa37040af382961d028cd162a1800635f409b382962d024c006788408700e8d1e0838d7501cce0a591406f4be80633878489017ce0a624405b001a33d014d61e58396124709615012c9b2730403396c953e249a0de0eb4027645990217e990d006ca8a000a672004994249898ee4998cfe0c4801a0659e3e7b4a4420949816259a1e605091ce406401b000a67200498ee0c4926649899422a298b2795901a39da8de09482660cfa4420ee40130249f79003c1b646081b9001c03a004801a34e8e3e00180260038e0200c828e1d9875a012805225b9e661fe832202b80b67cf96560e180d603694063398bd69be9c85014c05234e95c202c82560e182d5014cd3a50a9e6602d8386080404b34e8e3e012805a2728051016cd3a339828a0de8295012cd3a38f8e0250a92ce07b8d3a07e4033004801a34e8e0200c805a012874a077804203f800e380814e39f8ada29ca74e76a9e6a25f82520be404b0168032004801a34e8e3e001800e380875e018896e02b804a03f89ca29c8ada3ffa74e76a853a79a822208a866e90c8d9a0178b0e2c684fe28e96563788131012c01200c801a34e8e3e380800e009800601680620f88049018ca6e34e80aa57d80428a280fe4028f369d39daa029897e26c8ba27fa9611016c032004801a34e8e3e00180260038e0250a896e543898601694f21d287fa8bc81de305820a086a171016c98642a8d920c4a28a4048ff626f90de03f8c3629c8ada3ff8a3a527404b122870e1b5989500cc0120068d3a38f80060098e0200c874a0778c16053816665e804a01080fe014cada16880c1012c14e65e942a4b386222ba85a1010ccb60184033004801a34e8e3e001802600380aa380804200c80fe18080c284a8a6e004800e02a8e020de93c24ea86d60a88d068a2a2da4028cae012404350a92ce53ca28a268808e050900a0948f4a3979fc624b893623f8902217950e90085060ef80fe5279e96162950a9a1820500cc48a01c401b00180260048e0200680021d68e2e545961a79980b604a401b00180120038e02021806e1d281de026805238f8a86006961e01086e691e90063f08d8a2a1850a03e80ee26d9d82298825a7a4955a2ad8cae16390169288b9e584a69a320401b1d2801230581de25ba06231783c2006993a089981d006c96e004a0620f08c5e1d28e3e30581de00986da0b79b26199866e146801a00c4043577961e362a47a343814e3fd90667ad96127b58dce26c804256940530778e2e49a961a49b83221fe89ce5958ad20d78c168d9805a01484cd026c01201b874a07780860018026380809a0dea37e4f993aa0c88e2e0f98d8a91e8d0e3fd814e7ad90668599ed64f7876a8a1856d026c09a38b8b5a586409b38f82da030406f0218006004875e02680ba02880123808e3e1ab806d02ec0120038e0202e8e2e49a961a63c896e364831264d8ade8a2847a2618ff603f90de29c8ada3ff8c3628e981902ec0120038e0238fa6724418a8601b83ea25b8ada3ff977a335853a9d39daa09b8d9a140821a08a8b1a9ef8b5629388fa2cc9ebe20485428be840a5ba96e65bd81d25ae40a338b83e2586409b00480860018e020de80c64f98e2e0e885c1021c0060098012380951650a8e2e5468d8a02182da5368dbe3438ff67ad8dd24a59ed61da950e07c949d021c0260048e2e546800650a8e0253c875e0c4808625b950e045910a12c408700494f238b951a2a1800e38092ce0218d1e0b1820e35e809a515810216788e2233869e294409b0b18d1e465846252786a61e9814a)) (q (ReplayFast.packedGroup 6 0xa3187421d3816626e837a0218c1601e88de51c8dda51d40e301c805222980061d3816630590da05380e1039c1663059a29038ce0a6a040cb0c48f21021d6520628a2e20e895e02140bf8308d622db8ced021ce0a0ed407b382a6a5004da5e0b782e268a801266f4077584a852029405300e8006014807a1d6987a01d961e021992e02f836e4faa8fa7f08d8264e8ada25f8902650826287e40bf00e80760e0408700e961e03880c901dc03a61e80760629fc2a3681722b69942098808664ba23a3d98f723d48f460e6993aa3e93ea0508e91021c03a61e9fc22b69942098818a360a29226aa4ce4faa7c6109a2f605083c268b407700e80e600e8076546407b00e80520038a8600180ae65089be021961e2b980ca038992e296886204693ea01ea8fa36098ba64e897e0a9890222280be5ec955d046c03a2f740e300e836e4fa80d326d8d81032c03a0e0408700e805200380ae650927249d8a860018086360818a5b19e7a013a8ba1e6a84502bccd6048811d021c03a014951a001807701d896e8a4993a901992d01dc03a0f9805301480733828001017e33e12a402b00e802a0de9509014c03a0038006021805e0cb807601ca8fa8a4805202b803a0c14073003808601780760cb800603480ca038811a362836e00a8072279411b0298d8aa1a40e300e811a362836e0dc854601c8d0e038411b00e95de3628d0e3829066151961101dc03a0038006360965206296c679e804e8cc8082086866e19989ba8ea8d72073846a204874a1c781de30584cd017c08600e8076017942a53680af382a1a1017c00e01d805e00180ae8a4811a047ccd604b40af01d805e00e8006276a2920da80ae1424077021803a0038006017896e8a4a5ea8cf897e0478e0a01d411f00e811e64c9146649411f00e825a3628e0a02281ca3fd98aa0c69921017c08600e800604794da4b38e0a376805e53c411f0038126047812aa42812f2a180062b6a07e2d58d7104ac11e0de802a01c8f75049ccae335a90a298825a0de807227a41230018fd290c88d235c411f021803a00180ca0de811e34393a9047c03a0de854601c8d8a038d0664f740cb00e814e05081de01c874a170408b382a479021c00e2a180063478d7e35d865e19b808601e82b63cc9e7a1a9846202284560fe8b9603288e20388af22ac816d021c00e3478a860018d7632b877a2b8803a0218116047942a5448e0a362830e26f9e2a3fd900a7ad89423c89fc674c950e23f9e965279fca542411f00380863478a860018d7632b877a7a3811b0da80f9045c03a5db40d3259836e03e40870038d1e2a1800635d865e0b186a6021896e8a490922ef408700382da2a1800600e80d253c8e0a02140d30b6877a2b8837a041896601c8d8a11e40bf240888a2608f7e457407b7f08ab28a48a8677f88520ad9f7ea28404f001804d01cce2615d405f1d2816603481dd013cd82a3796c6004c66e841400f045800e005800a001a292004804e01c800202f8d8225f805e01e9e9679d900292588de1d1811901ece0a65740730138116003801600280068a480121d0874e30581a601c886201e88de05380be360897e6c7893669a8f420889e767fe82f101ec9e600240734418016002a29265792825498a8a3609d463828079013c11600380160028006004804e000805e477836a79d80724008352046c1a6370404f045800e005800a001a29200487421d3804e237977e5ef81a606a405b053a0ae8d0404f053825a0138862016a23a2a98f723d18931013c25a26f995e6408d8a0c4836a8d0962a39c896e013400f004800e50381160018e0a000874e37e9359045c01200e994600393e6001811664f8fd226d89b2046411700e8012001800e4f999460478116545411f00ea8fa8a4811b64d914664a4117004803a00393e6001836a586896e8a484c9044c9da00e825a054410f05380f326089423ce8929004ce1e00440bb0a28ce6097405b21880ed004c00200180ba004805a1d0874e8a4801600280f236084e630582520bc833a040c2226a040f301082fd03bc25a4848e7a8d0405b00480ba00e800601699428a4a05664b401302e800200180121d0874e8a480160028a5e362859a32d84ba7dea58e40290061da9fc63af884a15c85ce16f9d92053802e13684d65b484421219681004c0ba00180120018471004cd8a00e89da6b39f7a096900a7f180ee004a29217f40ef00e802e8a4950902ec002003800602e874e05980ee334935d03bc00e0018136001800202e874e0598d8a32d9f7a4029fc67a58c1692190d903acc16059a4864ae40bb00e800e00193ea04d803a362906241789be2769ace7de8cb6178825a3fd900a1da92ce7ad9fc69d691da7a580c630893da0c3852625093dd009c88a3ea401b24089824a3400f001a33e00680ba009800200380ea036ca8a001818a0aba3320c0400f006802600080ea0038026339800205080ba0019fc22af800a006965228b883a017858a694405f330805d) (ReplayFast.packedGroup 6 0x2f81de1d280ca04180624b340cb00e8006032837a1518159035c80a31381ce80340cb00e8002001837a004950e5278e1e42940bf0008006130875e0598c161fa89c6a04912e2b183a502bcd3a09680ae1119b0102ec0027e6875900bccb623790da00b9e764009ede8ee40b362ba8d262a40af0b489da02e409b026836e4ff409b0c3836e7e08d924f4408b54095325498d922609f81020c03a59a401b3309886006987d015ccc232e9539009c86200940530f49ba9013c4ce19a83f500cc00697a89b28a48a8600080a2345a7f22ae8dee2fb8d2a2ac964e3389ffe004875e0279d763168b0e2f385c60ec8645004c80a1568a1a2be400f2a180025f98a8e0e7841d000c0060038052013a5ea8cf897e0028032015800226c80126228262330807b88ea1fa79d8aa288b40132188902004a0c232ba0e27a5401310ea851000c00600380520138032015a33e00280120da800297a897e2a1836e4e892e20988cc20d9a23a92593be3d988de3bd87464f5a3e237c4013001800e01480120138032015a33e002a5ea25f95d60988cc288ea49679d959640087469f29609015c032229805200380068cf800a26fa5ea25f804e00487421d3972201589b2305886201e830e0da9cd6237a4960538cae36ca0c203c953501ed60a565963a36483120434057014874e0038032001a33e002a5ea25f804e00480560da807a4d780824b8407b001800e004804e97a897e014a33e00280321d3836e015d312565837a925a09250f4033014800e001a33e002a5ea25f804e0048a860158002022a29226c809a62099520c3826233089020da803201e83665e986521d182ce641408b01580068cf8052003800a97a897e01380122a1808a0c3836e4fd93a2151826233094020da89024b8807a0d9935e4ef87460b393d5022c97e4c4962e57581421518262330963a240892e3d38f463a1900602c833d015c05200380068cf800a26fa5ea25f804e00487421d390da015a29226c962e6419952053830e01ccd927e04057014874e436874200380068cf800a26fa5ea25f804e004814e01593124fd93d60c385463649f825004057013800e001a5ea0048a860db962e0de805650f404f013807101ec14e848a341013c04e003805200187421d380ae5c8800a26f808a01e830e97a897e436814e03589b2362836a7e098fa5478e0a2678dda62f408b001800e97a805202b800a26f804e5c8874e1d0808a00480be01ec86201e40bf57e93020c489b2588809a404408b0228142079804e01480068cf800a21880720038052001874e5c88c160599a69022c36e0138012014800e02680020de874250b95fa2678dda5784083824a49501ecc167d0404f00380522a180068a4804e01ea5ea38280021d38056049407b01380120038a860018d8a97a854625f808a3828ff6000836ea029432015e8b619b8d7235d88e276d404f00180528a48ae2003a5ea8cf854625f800a0de8d8a0228e0a3fd800211ea80a1d093c9004c00e01480068cfa8be0028abe01e8012013a29225ba2ba038952a54d868252c404f004807a014800ea2f8abe7b380068cf800aa31897e01380ca3da80e6046838e92396520629e7a0368a2e2548056020a3aa20e895a0bb8d1a34480be4fd98ca6209906050858a1799a45046d2e254a94d20508cc287740e701480060328f6a003804e004807aa2f8abe7b3a33e002a8c625f87421d397220598c160399e7a19ba0c204698c9039d2e296c814269a40cb0138052a52800d013c01201e805200380068cf800a26fa8c625f89aa01395364b88ade240814224b8f3a01695061d1874210e828a039405b36480c9013c05200196521f6800e0389e7a062a33ea3189aa0138425004c07a014800ea2f8abe7b380068cf800aa31897e0b480128a4896e8ae825a047828a0008122218a23a3dc8f7a3d18e8601688de1d1865290199127a29889048cc5e6329952609988230d9e8a6c98842641411f014800e001a33e002807a004a29225ba8be2afa2ba0969ecea31897e1d0874e194811a218a1fa0728aa603b88dd046d906609810a4364013001800e014807aa2f8abe7b3a33e002a8c625f801226e8f6a046837a4ef93f64e88cc27a2a4960df411b1d0874e0de93be4e093d6042935d004c05200380068cf800a096807a298a8be2af9ecea31897e26a80120de93be50093a22408cc27a2a2424f5814e1d1935d004c8a6001800e014a8c61d3816630590da0538011038e8c60e3821a062407b01c807a25b800e014a8be2afa2ba001a2928cf800aa31897e1d0874e5c88c16038811a7d2951e53d94a2382851d046e292a3181860e3818aa3f8491038c25a04690da382839101ec07201e80e2014800ea2f8abe7b380068cf800aa31897e1d0874e04789ba3da8086048812738280e9048e0c219b9e79047e8be2af9ece8cf800aa31897e09689ba3da8086046e23a79d900202240874d393ae4f1810a4dc407b01c80e2014800ea2f8abe7b38006))) (q (q (ReplayFast.packedGroup 6 0x25fa8fa00d8016339800a1d88c16959803a30880263309c2e73e8c76743402761f8026621403f000800e004802e005828e96b8036002964e00f874601095d257b943a7a29605010c36a53394ea54080560b3403f00b800e0048016000828a00d8006002a2925938762305a3ee95587ca0538a362128b0208a897e83580c100dc00e004802e0058ce60038016002800632d8e1e011a2b500cd6663e2402f0038012005800a001a292000964e1d0874e00b8036a3e8d82a1c897e6c796663e2803223b800a26f814e1a18d927e098d2042982d00de3ee30588ee053803603b836a12f403726f95260228862266841900ccbd623790da7649fed00bc006003801200087421d3802e305800e0018d821d380160028cb6387a05674390da19b814e04082f100bcc16005800a593802e0538016002a29259389be32d8e1e815804274384de50b94f687083328789012735891a54789b273c4013000800e5938006004a33e2a28b02a1c8032012803e1d180364c3946a4e793d20b393b900dc14259388ee25f800a26f836e0a0803687789aa58a404b00380068cf8032339800a00f804a51a804729780060118e1e371833a734404b0018142011ccb63879a8613e9d0d00fc032003800600480021d887ca212803b0008006003a556348a5661f2a8727f08abe2aea33e72d8a3e184852a1cf403300380120018a8a2c0897e000a8727f08aba8cf800a59387421d38c16059803226a81826c7803a8db8c16053816669a84be218836e021403b01f814e3879a8100cc00e1d3874200480062a28b0225fa33e00289be000964e26e88a6436803205388ee026803758d8072581403300380121d380062a28b0226e88a64368166305814e6a09a5e3518d3e69d9a7e238a60d004c0068cf8002003964e001800a004828e96b80320a28ce60a0803602b99e500dd41e50e92b20988e1e02340330a28ce6684836e0da8262330a29a4b74013003800a000964e00187421d38011007c00615140130598c1600780120de806e4c3401f0db836a03a8e1e4b7401350e92b25058e1e9a9400f000800e0a3803a001875a592801e3388012532a16e4a1876a30880327f0a8fa0348d822b6897e00d830e00f98b2605a90e64c403f0c3803a00f8cc209880b20a9807a603a0fe648403f61b864261a403703e961219080a500cd4ca1da803a8cf80320c3836a536949e0a9a0fe97a89b2543403300e942a57080fa095a29297a89b201d4013338803a0049fc2a3e80d22b680fe01a997e61d992a64d802b098a851007c006000800e1d6964a00a94ca4a1a8c21c88116007a33e532828e85b8a862fb8032a40803a0db938e4f68cc2098899a01e4033345803a3c08556176836e4ea936e02f9329007c28e85b8a862fb94ca345803a44090fa031801e26880323c0a12e0298cae114a1de03e8ada3e940335698566577955a15585da014402b003875a00e8002001801202e97368cf803a03f8e1e0194013592803a02d847200e89da04482d5003c062000800600380127f0a8fa0348d828cf8aba25f802a028a16e84b880e770866e85d402b00e993664a80fe240888a2188a5a190a1fa5578c220948baa37b8c265bc401300380620008006004808284b880e332866e4c6803a0db9fc2360905e4188aba26e978a85b40130038a8a00e800200180120288bee84b880e32b866e79e80c600789a200a8092029a1de03e402b43e91023458f022ec955a7b889921678c4230f85da07681766a340132a282d2018803a000800649a93e6586926e14b81420049ffe360818a1e6a3a2182981a17698b68cc80ce5bc400f00e800200a800e00c809205740330188031003c02a003806200e800200189da00c8a8634580a22fb8b9e0daa29200d950a26688622969cc226ca6d6543403300e804500ac00e000800600a8472024803203e402b003806200e800200189da00a8a863458bee00f803600c942a8f180a6096899a012807500fc0068a4800d00ad61a157a29225b850d003c03e00e8006017806200e800200189da003802a218805a4f992ce2a18d160288bee00d825a2e7a2460b89c6d016c02a218899a27689be00e80020018142025837a0168a863458bee00d942a0359a6a527816613a858a705400f26f806200e80020018a8281c85462c08ab225f805a4f992fe34580a22fb800e0048bc22ec809e4ea936e4ca85da02fc57e014405b00e81420de942a545950ea308ade24094f224b805a3ce409700e85ad018c00634e8472018997e018803a025a0560db93d9025ccb60258a8a297806200e8e1e0db8dc640290027f18f8e97682528639e3e4caa04e4ea40970188342387860500fc03a0da803d018cd3a001847234e803a00189da018809602f80d201a40bf00e8062025942a3878041025c00603780068a4803a8158e1e0109509018c06203180962a2803a2768d3a01a8e1e02382528639e3e13d81fd025c03a0669429018c00201896c67e6803a3878095018c03a) (ReplayFast.packedGroup 4 0x532a8be2ac8d1697a828e85b8d7e34a87de8cfa12e2038cee2cb8c5a26a9dc225789b220ea5ae79487622fb964e0a2801e16184f207da12e32b801a83592b1007c02203d83c6992401b0da9a060db92ca0b392c5005c0060048a860008bee0039e521d380a20248e422e7800a32b866a19b80167f08d8288982f22ae91ea25f816602aa16e20e87de8d28019005c0060048a860008bee00580120038a860008e4219a8cae203809200280a22e7874e7948d16001a292a2fa5ea47a96662ac8aba25f883a1f5a16e770a34a16180aa088801b13393b64364017004800e2a180023908cca32b880e1d380062fb9e52345964e0598016a4c801ea2fa5ea47a801a2ae89ba20e87de85ba34a5e2804e435401f00080122a1800e1d38e4232b9e520c3836a47a836e1da87de4b292ba19392bd006c0120008006003a8be2aea16e47a87de20e874e0598a86390866a02888a60078bb24369d761334017003801200087d647a4013004800600f8d8225f80020038032a3e803600b828e96b8016002a29259380261d1801a574962a00a9635006c01a00e826201e99020b398c500ed87e5ab98862ea9199006c01a82340270018002003801200ba29200f80322f58d82)) (q (ReplayFast.packedGroup 2 0x18bee005828e532a5ae85b883a1f7a33ea2fa5ea84b8d7e203800a2ac897e32ba7e22e78d2a33b8b2e31689b226a89567708a52006801e0bc80aa0f193b600995c656a80224c0402700982626bb40270db9391008c58a18b401f0aaa5ae0ba90e2161401b0048a8600380060008016) (ReplayFast.packedGroup 0 0xe00080127948d162a1964e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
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
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z672:=zu 13 0 [12,15,9] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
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
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1898:=zu 36 0 [37,44,52] (by decide)
  have Z1899:=zu 36 0 [37,44,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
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
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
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
  intro h14 h16 h38 h56 h62 h78 h92 h94 h102 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u62 (R u45 (R u38 (zu 45 0 [44,37,61] (by decide)) 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u62 (R u56 (R u38 (zu 53 0 [55,61,37] (by decide)) 38) 56) 62)
  have u126 := (R u62 (m.sepC 61 (by decide)) 62)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s37607 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 61 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z988,(zp true [7,38,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1616,(zp true [22,28,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z192,(zp true [14,31] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1148,(zp true [11,28,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp true [28,35,59] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨bk43.2.2.2.1.2.2,(zp false [51,54,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zp true [26,28] [16] 1 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1292,(zp true [14,28,41] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2206,(zp false [3,30,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [7,14,35] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1436,(zp true [19,35,59] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [7,21] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(zp true [11,19,21] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1660,(zp true [25,26,28] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2828,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(zp true [19,31] [32] 0 1 (by decide)),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1185,(zp true [11,59,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2017,(zp true [31,41,62] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [28,59] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1323,(zp true [14,41,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u54 54),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z724,(zp true [7,21,26] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u94 Z1546 94),(zp true [21,22,62] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2521 113),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1042,(zp true [11,21,38] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R Z1782 u102 102),(zp true [25,35,62] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 (R Z2862 u54 54) 56),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u56 (R Z2862 u54 54) 56),(R u56 (R Z2862 u54 54) 56)⟩⟩,⟨⟨Z315,(zp true [21,35] [16] 1 0 (by decide)),Z315,Z315⟩,⟨Z1209,(zp true [14,21,31] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R u38 Z2050 38),(zp false [20,51] [40] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R Z506 u78 78),(zp true [35,59] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,(zp true [19,22,35] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [5,53,63] [] 0 0 (by decide)) u54 54),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zb 13 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1578,(zp true [21,28,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [11,59] [16] 1 0 (by decide)),Z173,Z173⟩,⟨Z1095,(zp true [11,25,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1867,(zp true [26,35,41] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u62 Z2965 62),(R (zp false [33,39,53] [] 0 0 (by decide)) u54 54),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z343,(zp true [22,38] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1238,(zp true [14,25,31] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,6,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u62 (R (R (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) u46 46) u54 54) 62)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11,25] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1418,(zp true [19,26,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 21 4 (by decide))⟩,⟨⟨Z932,(zp true [7,28,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1600,(zp true [22,25,26] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2674,(zp false [18,30,63] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z992,(zp true [11,14,19] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1620,(zp true [22,31,38] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [23,30,54] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1160,(zp true [11,31,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z383,(zp true [26,35] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1304,(zp true [14,31,38] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [7,14,62] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1490 u30 30),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,33,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [7,26] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1008,(zp true [11,19,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,26,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2834 u120 120),(zp false [24,30,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z276,(zp true [19,59] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1190,(zp true [14,19,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2026,(zp true [35,38,62] [] 0 0 (by decide)),Z2026,Z2026⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z459,(zp true [31,35] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R Z1333 u30 30),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,23,57] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 3 2 (by decide))⟩,⟨⟨Z767,(zp true [7,21,38] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R u94 (R Z1566 u78 78) 94),(zp true [21,25,38] [] 0 0 (by decide)),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,22] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1063,(zp true [11,22,25] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.2,(zp true [25,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 (R Z2866 u54 54) 56),(R (R (zp false [27,53,57] [] 0 0 (by decide)) u54 54) u92 92),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨Z328,(zp true [21,59] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u56 Z1216 56),(zp true [14,21,59] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2056,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),Z2056,Z2056⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨(R Z510 u78 78),(zp true [38,59] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,(zp true [19,22,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,25,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1582,(zp true [21,31,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [14,19] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1107,(zp true [11,25,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1875,(zp true [26,38,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2987,(R (zp false [33,53,57] [] 0 0 (by decide)) u54 54),Z2987,Z2987⟩⟩,⟨⟨Z347,(zp true [22,59] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R Z1249 u120 120),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z565,(zp true [7,11,35] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1422,(zp true [19,28,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.2.1.1,(zp false [9,20,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z941,(zp true [7,28,59] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1604,(zp true [22,25,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨Z2678,(R (zp false [20,23,53] [] 0 0 (by decide)) u54 54),Z2678,Z2678⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 62 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z996,(zp true [11,14,26] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1624,(zp true [22,35,41] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2787,(zp false [23,51,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1173,(zp true [11,35,41] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨(R u38 Z1956 38),(zp true [31,35,38] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z392,(zp true [26,62] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1309,(zp true [14,35,38] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u62 (zu 63 0 [61,59,31] (by decide)) 62)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,19,26] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u94 Z1495 94),(zp true [21,22,25] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨bk113.1.1.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1025,(zp true [11,19,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u38 Z1742 38),(zp true [25,28,59] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R Z2838 u120 120),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [21,22] [16] 1 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1196,(zp true [14,19,38] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2038,(zp true [38,41,59] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u14 Z478 14),(zp true [31,41] [16] 1 0 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1343,(zp true [19,21,38] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,22,25] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(zp true [21,26,28] [] 0 0 (by decide)),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1071,(zp true [11,22,35] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1833,(zp true [26,28,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z332,(zp true [22,25] [32] 0 1 (by decide)),Z332,Z332⟩,⟨(R u56 Z1221 56),(zp true [14,22,28] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u38 Z2065 38) 56),(R (zp false [39,53] [40] 1 0 (by decide)) u54 54),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [41,62] [32] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(zp true [19,25,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,39,53] [] 0 0 (by decide)) u54 54),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,25,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1586,(zp true [21,35,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u56 Z2645 56),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [14,25] [16] 1 0 (by decide)),Z182,Z182⟩,⟨(R u94 Z1129 94),(zp true [11,26,38] [] 0 0 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1882,(zp true [26,59,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2994 u126 126),(zp false [39,51,57] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z352,(zp true [25,31] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1254,(zp true [14,26,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2176 u46 46),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [7,11,62] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1426,(zp true [19,28,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 26 0 (by decide))⟩,⟨⟨Z970,(zp true [7,31,41] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1608,(zp true [22,26,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.1.2.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1000,(zp true [11,14,38] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u16 Z1642 16),(zp true [22,38,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2796 56),(R (zp false [23,53,63] [] 0 0 (by decide)) u54 54),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [19,21] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1181,(zp true [11,38,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R (R (R u38 Z1968 38) u46 46) u54 54),(zp true [31,38,41] [] 0 0 (by decide)),(R (R (R u38 Z1968 38) u46 46) u54 54),(R (R (R u38 Z1968 38) u46 46) u54 54)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z401 u80 80),(zp true [28,35] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1316,(zp true [14,38,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,9,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(zp true [7,19,59] [] 0 0 (by decide)),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u94 Z1501 94),(zp true [21,22,35] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,54,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [7,41] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1037 u92 92),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1777,(zp true [25,31,41] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨(R u56 Z2850 56),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z300,(zp true [21,31] [16] 0 0 (by decide)),Z300,Z300⟩,⟨Z1201,(zp true [14,21,22] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2046 u111 111),(R (zp false [3,53] [40] 0 0 (by decide)) u54 54),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z499,(zp true [31,62] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1353,(zp true [19,22,25] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [5,39,53] [] 0 0 (by decide)) u54 54),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [7,22,35] [] 0 0 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1574,(zp true [21,26,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [11,35] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1090,(zp true [11,22,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1858,(zp true [26,31,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2950,(zp false [30,51,54] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z336,(zp true [22,31] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1230,(zp true [14,22,59] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u112 Z2084 112),(zp false [57,63] [40] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u62 (zu 61 0 [60,63,57] (by decide)) 62)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1414,(zp true [19,25,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z920,(zp true [7,26,38] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1590,(zp true [21,38,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨Z2662,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [14,28] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R u94 Z1138 94),(zp true [11,28,31] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1887,(zp true [28,31,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2998 u126 126),(R (zp false [39,53,63] [] 0 0 (by decide)) u54 54),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z359,(zp true [25,59] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1281,(zp true [14,26,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2202,(R (zp false [3,23,53] [] 0 0 (by decide)) u54 54),Z2202,Z2202⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [7,14,25] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1430,(zp true [19,31,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [9,24,57] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(zb 27 0 (by decide))⟩,⟨⟨Z983,(zp true [7,35,59] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1612,(zp true [22,26,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 61 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z989,(zp true [7,41,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1617,(zp true [22,28,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z193,(zp true [14,35] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1151,(zp true [11,28,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u45 (R u38 Z1898 38) 45),(zp true [28,35,62] [] 0 0 (by decide)),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [53,54,57] [] 0 0 (by decide)) u54 54),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z376,(zp true [26,28] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1293,(zp true [14,28,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u62 (zu 63 0 [62,61,59] (by decide)) 62)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [7,14,38] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1466,(zp true [19,35,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [7,22] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1005,(zp true [11,19,22] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u94 Z1666 94),(zp true [25,26,31] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2830,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u38 Z263 38),(zp true [19,38] [32] 0 1 (by decide)),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1186,(zp true [14,19,21] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2018,(zp true [31,59,62] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1327,(zp true [14,59,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [7,21,28] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1547 94),(zp true [21,25,26] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1044,(zp true [11,21,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1784,(zp true [25,38,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z318,(zp true [21,35] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R u56 Z1210 56),(zp true [14,21,35] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u38 Z2052 38) 56),(zp false [23,39] [40] 1 0 (by decide)),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [35,59] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,(zp true [19,22,38] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,57,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u16 Z794 16),(zp true [7,25,26] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1579,(zp true [21,31,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u54 54),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [11,59] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1096,(zp true [11,25,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1869,(zp true [26,35,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2975,(R (zp false [33,51,53] [] 0 0 (by decide)) u54 54),Z2975,Z2975⟩⟩,⟨⟨Z344,(zp true [22,41] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1239,(zp true [14,25,35] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R u62 (R (R (R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30) u46 46) u54 54) 62)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,11,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1419,(zp true [19,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨Z933,(zp true [7,28,35] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1601,(zp true [22,25,28] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R Z2675 u120 120),(zp false [18,51,54] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 6 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z993,(zp true [11,14,21] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1621,(zp true [22,31,41] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (zp false [23,33,53] [] 0 0 (by decide)) u54 54),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,59] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1162,(zp true [11,31,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R Z1939 u102 102),(zp true [28,41,59] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z385,(zp true [26,38] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1305,(zp true [14,31,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,53,54] [] 0 0 (by decide)) u54 54),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,19,21] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1491 u30 30),(zp true [19,41,59] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,39,53] [] 0 0 (by decide)) u54 54),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [7,28] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1009,(zp true [11,19,31] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2835 u120 120),(R (zp false [24,53,63] [] 0 0 (by decide)) u54 54),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z285,(zp true [19,59] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1192,(zp true [14,19,28] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2028,(zp true [35,41,59] [] 0 0 (by decide)),Z2028,Z2028⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u14 Z471 14),(zp true [31,35] [32] 0 1 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u94 Z1338 94),(zp true [19,21,28] [] 0 0 (by decide)),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2242,(R (zp false [5,24,53] [] 0 0 (by decide)) u54 54),Z2242,Z2242⟩,(zb 6 4 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [7,21,41] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u94 Z1567 94) u126 126),(zp true [21,25,41] [] 0 0 (by decide)),(R (R u94 Z1567 94) u126 126),(R (R u94 Z1567 94) u126 126)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,25] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1065,(zp true [11,22,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2916,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u54 54) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z329,(zp true [21,62] [16] 1 0 (by decide)),Z329,Z329⟩,⟨(R u56 Z1217 56),(zp true [14,21,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2059 56),(R (R (zp false [27,53] [40] 0 0 (by decide)) u54 54) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z511 u78 78),(zp true [38,62] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1403,(zp true [19,25,26] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [6,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,25,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1583,(zp true [21,31,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,51,53] [] 0 0 (by decide)) u54 54),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨Z179,(zp true [14,21] [16] 1 0 (by decide)),Z179,Z179⟩,⟨(R (R Z1119 u30 30) u54 54),(zp true [11,26,28] [] 0 0 (by decide)),(R (R Z1119 u30 30) u54 54),(R (R Z1119 u30 30) u54 54)⟩,⟨Z1876,(zp true [26,38,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2988,(R (zp false [33,53,63] [] 0 0 (by decide)) u54 54),Z2988,Z2988⟩⟩,⟨⟨Z349,(zp true [22,62] [16] 1 0 (by decide)),Z349,Z349⟩,⟨(R Z1251 u120 120),(zp true [14,25,62] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z573,(zp true [7,11,38] [] 0 0 (by decide)),Z573,Z573⟩,⟨Z1423,(zp true [19,28,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,23,24] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 25 2 (by decide))⟩,⟨⟨Z959,(zp true [7,28,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1605,(zp true [22,25,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R Z2679 u120 120),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z997,(zp true [11,14,28] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1625,(zp true [22,35,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u56 Z2790 56),(zp false [23,51,63] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,62] [32] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1177,(zp true [11,35,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),(zp true [31,35,41] [] 0 0 (by decide)),(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z395,(zp true [26,62] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1310,(zp true [14,35,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,19,28] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u94 Z1496 94),(zp true [21,22,26] [] 0 0 (by decide)),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,53,54] [] 0 0 (by decide)) u54 54),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1031,(zp true [11,19,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u38 Z1743 38),(zp true [25,28,62] [] 0 0 (by decide)),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u56 Z2846 56),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [21,22] [32] 0 1 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1197,(zp true [14,19,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2041,(zp true [38,41,62] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z488,(zp true [31,41] [32] 0 1 (by decide)),Z488,Z488⟩,⟨(R u94 Z1350 94),(zp true [19,21,41] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u54 54),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [7,22,26] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(zp true [21,26,31] [] 0 0 (by decide)),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,24,53] [] 0 0 (by decide)) u54 54),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,28] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1076,(zp true [11,22,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1837,(zp true [26,28,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.2.2.1.2,(zp false [30,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z333,(zp true [22,26] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1222,(zp true [14,22,31] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u56 Z2068 56),(zp false [51,54] [40] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1410 u92 92),(zp true [19,25,38] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,26,28] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1587,(zp true [21,35,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u56 Z2646 56),(zp false [18,23,51] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z184,(zp true [14,25] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R u94 Z1132 94),(zp true [11,26,41] [] 0 0 (by decide)),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1884,(zp true [28,31,35] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2995 u126 126),(zp false [39,51,63] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z353,(zp true [25,31] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1255,(zp true [14,26,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R Z2177 u46 46),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z589,(zp true [7,14,19] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1427,(zp true [19,31,35] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,23,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 26 1 (by decide))⟩,⟨⟨Z971,(zp true [7,31,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1609,(zp true [22,26,38] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.2.2.1,(R (zp false [20,53,54] [] 0 0 (by decide)) u54 54),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [7,14] [16] 1 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1001,(zp true [11,14,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R Z1647 u30 30),(zp true [22,41,59] [] 0 0 (by decide)),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2797 56),(zp false [23,54,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z244,(zp true [19,22] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1182,(zp true [11,38,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),(zp true [31,38,59] [] 0 0 (by decide)),(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z403 u80 80),(zp true [28,38] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1317,(zp true [14,38,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u54 54),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(zp true [7,19,62] [] 0 0 (by decide)),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1506,(zp true [21,22,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,59] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1039 u92 92),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1778 u102 102),(zp true [25,31,59] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2858 56),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z308,(zp true [21,31] [16] 1 0 (by decide)),Z308,Z308⟩,⟨Z1204,(zp true [14,21,25] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨(R Z2047 u111 111),(R (zp false [5,53] [40] 0 0 (by decide)) u54 54),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z500,(zp true [31,62] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R Z1357 u92 92),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u54 54),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [7,22,38] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,(zp true [21,26,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2574,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,38] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1091,(zp true [11,25,26] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1859,(zp true [26,31,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u62 Z2958 62),(zp false [30,51,63] [] 0 0 (by decide)),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z340,(zp true [22,35] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1232,(zp true [14,22,62] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u112 Z2093 112),(zp false [3,5,6] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u62 (R (R (zl 61 0 [60,63,57,53,45] (by decide)) u46 46) u54 54) 62)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,19] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1415,(zp true [19,26,28] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨Z923,(zp true [7,26,41] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1591,(zp true [21,41,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2663,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2663,Z2663⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨Z189,(zp true [14,31] [16] 0 0 (by decide)),Z189,Z189⟩,⟨(R u94 Z1139 94),(zp true [11,28,35] [] 0 0 (by decide)),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1888,(zp true [28,31,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2999,(R (zp false [51,53,54] [] 0 0 (by decide)) u54 54),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z361 16),(zp true [25,59] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1283,(zp true [14,28,31] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2203,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z613 u80 80),(zp true [7,14,26] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1431,(zp true [19,31,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [9,24,63] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(zb 28 0 (by decide))⟩,⟨⟨Z984,(zp true [7,35,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1613,(zp true [22,28,31] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,24,53] [] 0 0 (by decide)) u54 54),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 61 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(zp true [7,41,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1618,(zp true [22,28,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1152,(zp true [11,31,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u45 (R u38 Z1899 38) 45),(zp true [28,38,41] [] 0 0 (by decide)),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨bk43.2.2.2.1.1,(R (zp false [53,54,63] [] 0 0 (by decide)) u54 54),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z380,(zp true [26,31] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1301,(zp true [14,28,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,39,53] [] 0 0 (by decide)) u54 54),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62)⟩,⟨⟨Z618,(zp true [7,14,41] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1477,(zp true [19,38,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,25] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1006,(zp true [11,19,25] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [25,26,35] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2831,(R (zp false [24,30,53] [] 0 0 (by decide)) u54 54),Z2831,Z2831⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(zp true [19,41] [16] 1 0 (by decide)),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1187,(zp true [14,19,22] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2020,(zp true [35,38,41] [] 0 0 (by decide)),Z2020,Z2020⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1329 u30 30),(zp true [19,21,22] [] 0 0 (by decide)),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z750,(zp true [7,21,31] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u94 Z1550 94),(zp true [21,25,28] [] 0 0 (by decide)),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,20,53] [] 0 0 (by decide)) u54 54),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1056,(zp true [11,21,59] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨bk43.1.1.2.1.2.2,(zp true [25,38,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 (R Z2864 u54 54) 56),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z320,(zp true [21,38] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u56 Z1211 56),(zp true [14,21,38] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u38 Z2053 38),(R (zp false [23,53] [40] 0 0 (by decide)) u54 54),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R Z508 u78 78),(zp true [35,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1383,(zp true [19,22,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [6,18,54] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,25,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1580,(zp true [21,31,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.2.1.2.1.1,(zp false [17,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,62] [16] 1 0 (by decide)),Z176,Z176⟩,⟨Z1098,(zp true [11,25,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1870,(zp true [26,35,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2976,(zp false [33,51,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z345,(zp true [22,41] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1241,(zp true [14,25,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,9,53] [] 0 0 (by decide)) u54 54),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,28] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1420,(zp true [19,26,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,20,53] [] 0 0 (by decide)) u54 54),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z934,(zp true [7,28,38] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1602,(zp true [22,25,38] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R Z2676 u120 120),(zp false [18,51,63] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 62 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z994,(zp true [11,14,22] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1622,(zp true [22,31,59] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [23,39,53] [] 0 0 (by decide)) u54 54),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1163,(zp true [11,31,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R u38 Z1944 38),(zp true [28,41,62] [] 0 0 (by decide)),(R u38 Z1944 38),(R u38 Z1944 38)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z386,(zp true [26,41] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1306,(zp true [14,31,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u54 54),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,22] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 Z1493 94),(zp true [19,41,62] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1019,(zp true [11,19,35] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2836 u120 120),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [19,62] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1193,(zp true [14,19,31] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2029,(zp true [35,41,62] [] 0 0 (by decide)),Z2029,Z2029⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u14 Z472 14),(zp true [31,38] [16] 1 0 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u94 Z1339 94),(zp true [19,21,31] [] 0 0 (by decide)),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [7,21,59] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(zp true [21,25,59] [] 0 0 (by decide)),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1068,(zp true [11,22,28] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z330,(zp true [21,62] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u56 Z1219 56),(zp true [14,22,25] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (R (zp false [27,53] [40] 1 0 (by decide)) u54 54) u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z512,(zp true [41,59] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1407 u92 92),(zp true [19,25,28] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,25,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1584,(zp true [21,35,38] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,53,57] [] 0 0 (by decide)) u54 54),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 44 3 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [14,21] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R (R Z1121 u30 30) u54 54),(zp true [11,26,31] [] 0 0 (by decide)),(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z1879,(zp true [26,41,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2992,(R (zp false [39,51,53] [] 0 0 (by decide)) u54 54),Z2992,Z2992⟩⟩,⟨⟨Z350,(zp true [22,62] [32] 0 1 (by decide)),Z350,Z350⟩,⟨(R Z1252 u120 120),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2155,(zp false [3,17,51] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [7,11,41] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1424,(zp true [19,28,41] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 25 4 (by decide))⟩,⟨⟨Z967,(zp true [7,31,35] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1606,(zp true [22,26,28] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R Z2680 u120 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 62 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z998,(zp true [11,14,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u16 Z1631 16),(zp true [22,38,41] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2793 56),(R (zp false [23,53,54] [] 0 0 (by decide)) u54 54),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1178,(zp true [11,35,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R (R u38 Z1965 38) u46 46),(zp true [31,35,59] [] 0 0 (by decide)),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z398,(zp true [28,31] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1311,(zp true [14,35,59] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u54 54),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,19,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u94 Z1497 94),(zp true [21,22,28] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,53,57] [] 0 0 (by decide)) u54 54),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,38] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1034,(zp true [11,21,22] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1755,(zp true [25,31,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u56 Z2847 56),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [21,26] [16] 1 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1198,(zp true [14,19,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R Z2043 u111 111),(zp true [38,59,62] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z489,(zp true [31,59] [16] 1 0 (by decide)),Z489,Z489⟩,⟨(R u94 Z1351 94),(zp true [19,21,59] [] 0 0 (by decide)),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u54 54),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [7,22,28] [] 0 0 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1572,(zp true [21,26,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.2.1.1.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,31] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1083,(zp true [11,22,41] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1847,(zp true [26,31,35] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2942,(R (zp false [30,39,53] [] 0 0 (by decide)) u54 54),Z2942,Z2942⟩⟩,⟨⟨Z334,(zp true [22,28] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1228,(zp true [14,22,35] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u112 Z2080 112),(zp false [51,63] [40] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [59,62] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1411 u92 92),(zp true [19,25,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,53,54] [] 0 0 (by decide)) u54 54),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z883,(zp true [7,26,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1588,(zp true [21,38,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u56 Z2647 56),(R (zp false [18,23,53] [] 0 0 (by decide)) u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z185,(zp true [14,26] [16] 1 0 (by decide)),Z185,Z185⟩,⟨(R u94 Z1135 94),(zp true [11,26,59] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1885,(zp true [28,31,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2996,(R (zp false [39,53,54] [] 0 0 (by decide)) u54 54),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z355 16),(zp true [25,38] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1258,(zp true [14,26,41] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R Z2178 u46 46),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z593,(zp true [7,14,21] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1428,(zp true [19,31,38] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨(R u112 Z2475 112),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(zb 26 2 (by decide))⟩,⟨⟨Z979,(zp true [7,31,62] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1610,(zp true [22,26,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,53,57] [] 0 0 (by decide)) u54 54),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1002,(zp true [11,14,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u94 Z1653 94),(zp true [22,41,62] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2807,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z247,(zp true [19,25] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1183,(zp true [11,41,59] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1996,(zp true [31,38,62] [] 0 0 (by decide)),Z1996,Z1996⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z404 u80 80),(zp true [28,41] [16] 1 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,(zp true [14,38,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,18,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u112 (zu 63 1 [59,47,31] (by decide)) 112)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [7,21,22] [] 0 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1507,(zp true [21,22,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,59] [32] 0 1 (by decide)),Z87,Z87⟩,⟨(R Z1040 u92 92),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1779 u102 102),(zp true [25,31,62] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2859 56),(R (R (zp false [27,39,53] [] 0 0 (by decide)) u54 54) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z309,(zp true [21,31] [32] 0 0 (by decide)),Z309,Z309⟩,⟨(R u56 Z1205 56),(zp true [14,21,26] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2048 u111 111),(R (zp false [5,53] [40] 1 0 (by decide)) u54 54),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z501,(zp true [35,38] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1360,(zp true [19,22,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u54 54),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [7,22,41] [] 0 0 (by decide)),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1576,(zp true [21,28,35] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,41] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1093,(zp true [11,25,28] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1862,(zp true [26,31,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u62 Z2959 62),(R (zp false [30,53,54] [] 0 0 (by decide)) u54 54),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z341,(zp true [22,35] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1233,(zp true [14,25,26] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [3,5,23] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(R u62 (R (R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30) u46 46) 62)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,11,21] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1416,(zp true [19,26,31] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 21 0 (by decide))⟩,⟨⟨Z930,(zp true [7,26,59] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1592,(zp true [21,41,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2669,(R (zp false [18,30,53] [] 0 0 (by decide)) u54 54),Z2669,Z2669⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨Z190,(zp true [14,31] [16] 1 0 (by decide)),Z190,Z190⟩,⟨(R u94 Z1141 94),(zp true [11,28,38] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1889,(zp true [28,35,38] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [51,53,57] [] 0 0 (by decide)) u54 54),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zp true [25,62] [16] 1 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,(zp true [14,28,35] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2204,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2204,Z2204⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [7,14,28] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1432,(zp true [19,35,38] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 28 1 (by decide))⟩,⟨⟨Z985,(zp true [7,38,41] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1614,(zp true [22,28,35] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 61 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z991,(zp true [7,59,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1619,(zp true [22,31,35] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (zp false [23,30,53] [] 0 0 (by decide)) u54 54),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [14,41] [16] 1 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1155,(zp true [11,31,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,38,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [53,57,63] [] 0 0 (by decide)) u54 54),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z382,(zp true [26,31] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1302,(zp true [14,31,35] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,51,53] [] 0 0 (by decide)) u54 54),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [7,14,59] [] 0 0 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1489 u30 30),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,26] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1007,(zp true [11,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,26,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2833,(zp false [24,30,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(zp true [19,41] [32] 0 1 (by decide)),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1188,(zp true [14,19,25] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2021,(zp true [35,38,59] [] 0 0 (by decide)),Z2021,Z2021⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z455,(zp true [28,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R Z1330 u30 30),(zp true [19,21,25] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u54 54),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 10 (by decide))⟩,⟨⟨Z764,(zp true [7,21,35] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u94 Z1556 94),(zp true [21,25,31] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,22] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1057,(zp true [11,21,62] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨bk107.1.1.2.1.2.2,(zp true [25,41,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2865 56),(R (R (zp false [27,53,54] [] 0 0 (by decide)) u54 54) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z323,(zp true [21,59] [16] 1 0 (by decide)),Z323,Z323⟩,⟨(R u56 Z1214 56),(zp true [14,21,41] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2055 56),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u62 bk45.2.2.2.1.2.1 62)⟩,⟨⟨Z509,(zp true [38,41] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1384,(zp true [19,22,59] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,23,53] [] 0 0 (by decide)) u54 54),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,25,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1581,(zp true [21,31,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.2.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [11,62] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1101,(zp true [11,25,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1873,(zp true [26,38,41] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2986,(R (zp false [33,53,54] [] 0 0 (by decide)) u54 54),Z2986,Z2986⟩⟩,⟨⟨Z346,(zp true [22,59] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1244,(zp true [14,25,41] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,9,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z559,(zp true [7,11,31] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1421,(zp true [19,28,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.1.1.2,(zp false [9,20,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 23 5 (by decide))⟩,⟨⟨Z936,(zp true [7,28,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1603,(zp true [22,25,41] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R Z2677 u120 120),(R (zp false [18,53,54] [] 0 0 (by decide)) u54 54),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 62 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z995,(zp true [11,14,25] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1623,(zp true [22,31,62] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [23,51,53] [] 0 0 (by decide)) u54 54),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,62] [16] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1164,(zp true [11,35,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u38 Z1950 38),(zp true [28,59,62] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z389,(zp true [26,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1307,(zp true [14,31,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk43.1.2.2.1.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,19,25] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u94 Z1494 94),(zp true [19,59,62] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,51,53] [] 0 0 (by decide)) u54 54),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1022,(zp true [11,19,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1731,(zp true [25,28,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2837 u120 120),(R (R (zp false [27,30,53] [] 0 0 (by decide)) u54 54) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [19,62] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1195,(zp true [14,19,35] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2032,(zp true [35,59,62] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨Z475,(zp true [31,38] [32] 0 1 (by decide)),Z475,Z475⟩,⟨(R u94 Z1340 94),(zp true [19,21,35] [] 0 0 (by decide)),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u54 54) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 7 4 (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [7,21,62] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),(zp true [21,25,62] [] 0 0 (by decide)),(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u54 54),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1070,(zp true [11,22,31] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z331,(zp true [22,25] [16] 1 0 (by decide)),Z331,Z331⟩,⟨(R u56 Z1220 56),(zp true [14,22,26] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z2062 38),(zp false [30,51] [40] 0 0 (by decide)),(R u38 Z2062 38),(R u38 Z2062 38)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,62] [16] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1408 u92 92),(zp true [19,25,31] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,25,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1585,(zp true [21,35,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2628,(R (zp false [17,53,63] [] 0 0 (by decide)) u54 54),Z2628,Z2628⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [14,22] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R u94 Z1123 94),(zp true [11,26,35] [] 0 0 (by decide)),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1880,(zp true [26,41,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2993 u126 126),(zp false [39,51,54] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z351,(zp true [25,28] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1253 u120 120),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,(zp false [3,18,23] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z577 16),(zp true [7,11,59] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1425,(zp true [19,28,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,23,53] [] 0 0 (by decide)) u54 54),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 25 5 (by decide))⟩,⟨⟨Z968,(zp true [7,31,38] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1607,(zp true [22,26,31] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,30,53] [] 0 0 (by decide)) u54 54),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [7,11] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z999,(zp true [11,14,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u16 Z1633 16),(zp true [22,38,59] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2795 56),(R (zp false [23,53,57] [] 0 0 (by decide)) u54 54),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,21] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1180,(zp true [11,38,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),(zp true [31,35,62] [] 0 0 (by decide)),(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z400 u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1315,(zp true [14,35,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(zp false [5,9,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u112 (zu 63 1 [62,59,47] (by decide)) 112)⟩,⟨⟨(R Z665 u78 78),(zp true [7,19,41] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1500 94),(zp true [21,22,31] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u54 54),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,41] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1036 u92 92),(zp true [11,21,25] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1772,(zp true [25,31,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u56 Z2849 56),(R (R (zp false [27,33,53] [] 0 0 (by decide)) u54 54) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [21,26] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1199,(zp true [14,19,62] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R Z2044 u111 111),(zp true [41,59,62] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z495,(zp true [31,59] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R u94 Z1352 94),(zp true [19,21,62] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk43.2.2.1.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1573,(zp true [21,26,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,31] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1089,(zp true [11,22,59] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1853,(zp true [26,31,38] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2946,(R (zp false [30,51,53] [] 0 0 (by decide)) u54 54),Z2946,Z2946⟩⟩,⟨⟨Z335,(zp true [22,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1229,(zp true [14,22,41] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2082,(R (zp false [53,63] [40] 0 0 (by decide)) u54 54),Z2082,Z2082⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1412,(zp true [19,25,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u46 46),(R (zp false [6,53,57] [] 0 0 (by decide)) u54 54),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z906,(zp true [7,26,35] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1589,(zp true [21,38,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2648,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z186,(zp true [14,26] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R u94 Z1136 94),(zp true [11,26,62] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1886,(zp true [28,31,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2997 u126 126),(R (zp false [39,53,57] [] 0 0 (by decide)) u54 54),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [25,41] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1278,(zp true [14,26,59] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R Z2180 u46 46),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2180 u46 46),(R Z2180 u46 46)⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨Z606,(zp true [7,14,22] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1429,(zp true [19,31,41] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u112 Z2478 112),(R (zp false [9,24,53] [] 0 0 (by decide)) u54 54),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 26 5 (by decide))⟩,⟨⟨Z980,(zp true [7,35,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1611,(zp true [22,26,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u54 54),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [7,21] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1003,(zp true [11,14,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u94 Z1655 94),(zp true [22,59,62] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨Z2827,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u54 54) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z261 14),(zp true [19,28] [16] 1 0 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1184,(zp true [11,41,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2006,(zp true [31,41,59] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R Z405 u80 80),(zp true [28,41] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,(zp true [14,41,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u126 126)⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),(zp true [7,21,25] [] 0 0 (by decide)),(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨Z1518,(zp true [21,22,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,62] [16] 1 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1041 u92 92),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1780 u102 102),(zp true [25,35,59] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 (R Z2861 u54 54) 56),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u54 54) u92 92),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z310,(zp true [21,31] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R u56 Z1208 56),(zp true [14,21,28] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2049,(zp false [5,54] [40] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z505,(zp true [35,41] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1361,(zp true [19,22,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u54 54),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(zp true [7,22,59] [] 0 0 (by decide)),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1577,(zp true [21,28,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,41] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1094,(zp true [11,25,31] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1863,(zp true [26,35,38] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2962,(zp false [30,57,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z342,(zp true [22,38] [16] 1 0 (by decide)),Z342,Z342⟩,⟨Z1235,(zp true [14,25,28] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,5,53] [] 0 0 (by decide)) u54 54),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u62 (R (R (R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30) u46 46) u54 54) 62)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1417,(zp true [19,26,38] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,17,53] [] 0 0 (by decide)) u54 54),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 21 3 (by decide))⟩,⟨⟨Z931,(zp true [7,26,62] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1599,(zp true [21,59,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2670,(zp false [18,30,54] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨Z191,(zp true [14,31] [32] 0 0 (by decide)),Z191,Z191⟩,⟨Z1144,(zp true [11,28,41] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1890,(zp true [28,35,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [51,53,63] [] 0 0 (by decide)) u54 54),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z367 16),(zp true [25,62] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1286,(zp true [14,28,38] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2205,(zp false [3,30,54] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z615 u92 92),(zp true [7,14,31] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1433,(zp true [19,35,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R (zp false [9,27,53] [] 0 0 (by decide)) u54 54) u92 92),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zb 28 5 (by decide))⟩,⟨⟨Z986,(zp true [7,38,59] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1615,(zp true [22,28,38] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 7 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
