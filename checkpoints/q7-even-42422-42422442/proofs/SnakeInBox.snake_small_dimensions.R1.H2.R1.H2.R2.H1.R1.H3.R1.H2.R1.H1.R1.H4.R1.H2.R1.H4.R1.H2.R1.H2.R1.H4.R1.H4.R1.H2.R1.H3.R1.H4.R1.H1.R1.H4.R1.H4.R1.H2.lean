import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s25099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158389325848) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 1144037459110920232) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965261) (lf 8707800026287440527368) (lf 7583965261) (lf 7583965261)) (lf 70926084202545)) (node (node (lf 109960357789828) (lf 927848738104918074) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 1080987063388209204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272265) (lf 7674647256766074994708) (lf 15101272265) (lf 15101272265)) (lf 2105591)) (node (node (lf 3691192343) (lf 954858784151683096) (lf 3691192343) (lf 3691192343)) (node (lf 1548461) (lf 1004393987374891044) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 6494019617145101828134) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 95668720124038) (lf 9371729702649489375262) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147973) (lf 1153044112770859068) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 9002857881465015205936) (lf 15906726059) (lf 15906726059)) (lf 3318163))) (node (node (node (lf 1335431) (lf 95668450738216) (lf 1335431) (lf 1335431)) (node (lf 61027123585039) (lf 94566321913900) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080987069898670284) (lf 8707628892800135020558) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419363565)) (node (node (lf 1679493) (lf 1080987068958376032) (lf 1679493) (lf 1679493)) (node (lf 64325524299797) (lf 8265096210403906191418) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056403) (lf 6494001601647080685604) (lf 2056403) (lf 2056403)) (lf 17114816755)) (node (node (lf 1269909) (lf 123151745204248) (lf 1269909) (lf 1269909)) (node (lf 12819226783) (lf 1153037514090479652) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 7674692302657953431590) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 1400875) (lf 8265069173412979130398) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9002677715489687502856) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873101) (lf 7010609522600271380530) (lf 132507057873101) (lf 132507057873101)) (lf 3178861))) (node (node (node (lf 11074084997) (lf 837764099630121004) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904783) (lf 9371954890327439704108) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117540287063797563540) (lf 8560226076996030562318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107209818288)) (node (node (lf 783713206178758790) (lf 1008893184392282136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638576115755) (lf 8265096220299510841420) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 6567833613938326896676) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186634747998)) (node (node (lf 6509813785) (lf 112158508154904) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1004417077522071594) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8707655929791062081578) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 1417261) (lf 1080959575597105192) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 8560036922513145774088) (lf 14027432133) (lf 14027432133)) (node (lf 69826438291503) (lf 8560145037491505184828) (lf 69826438291503) (lf 69826438291503)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 109962102112308) (lf 11208302727) (lf 11208302727)) (node (lf 3288719401) (lf 1008901982364893230) (lf 3288719401) (lf 3288719401)) (node (lf 1728663) (lf 6936723450620822208532) (lf 1728663) (lf 1728663)) (lf 13724936101522781798452)) (node (node (lf 1225023082331226120) (lf 94561490010136) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9224227824150620029098) (lf 950362884595482632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942032) (lf 7674692301558441803812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889525345)) (node (node (lf 88255274414894044227608610) (lf 1144001175226744862) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1099000916437008432) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 9002947950159027896362) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3227973)) (node (node (lf 12684992683) (lf 1144016568389681192) (lf 12684992683) (lf 12684992683)) (node (lf 131405532717199) (lf 6936777487219280986120) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 8781713131959281877052) (lf 140203773255855) (lf 140203773255855)) (lf 3539327)))) (node (node (node (node (lf 90119) (lf 139651063988248) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 783720896652492844) (lf 34637904994319) (lf 34637904994319)) (node (lf 7584096337) (lf 8781695088973470040072) (lf 7584096337) (lf 7584096337)) (lf 62129722695729)) (node (node (lf 2885804043) (lf 102265521143866) (lf 2885804043) (lf 2885804043)) (node (lf 133053390676130) (lf 1144046255204073524) (lf 133053390676130) (lf 133053390676130)) (node (lf 614427) (lf 7010609506107596963860) (lf 614427) (lf 614427)) (lf 2007273)) (node (node (lf 86871553228934) (lf 1144009971319816216) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 1004399484933111844) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990819) (lf 9445498668943998795814) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 1035923583015338118) (lf 86869740519454) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 1153051261139943532) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 9445588746434104508464) (lf 16846250155) (lf 16846250155)) (lf 3473761))) (node (node (node (lf 1597579) (lf 109962102112296) (lf 1597579) (lf 1597579)) (node (lf 105015240155307) (lf 1008900880973873196) (lf 105015240155307) (lf 105015240155307)) (node (lf 942163) (lf 9002803819577788989454) (lf 942163) (lf 942163)) (lf 132507192074417)) (node (node (lf 5301723143) (lf 123158389555296) (lf 5301723143) (lf 5301723143)) (node (lf 34638307680295) (lf 9371954898024021098554) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056347) (lf 8707610890496253411364) (lf 2056347) (lf 2056347)) (lf 16846250171)) (node (node (lf 1810621) (lf 918836583665713176) (lf 1810621) (lf 1810621)) (node (lf 140200551866543) (lf 950362886608748582) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241445) (lf 9002857875967457067046) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 90068884478223274941366282) (lf 9371954882630858309662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 6493992579054663139336) (lf 15772278987) (lf 15772278987)) (node (lf 132507057627309) (lf 9445579740334361378866) (lf 132507057627309) (lf 132507057627309)) (lf 3342701))) (node (node (node (lf 1613957) (lf 1080971124496269356) (lf 1613957) (lf 1613957)) (node (lf 131404458746023) (lf 1008901980485500974) (lf 131404458746023) (lf 131404458746023)) (node (lf 974937) (lf 9445795893325266255886) (lf 974937) (lf 974937)) (lf 7852679219)) (node (node (lf 927837191354310790) (lf 94560953106456) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105016045559987) (lf 8855446074954330406990) (lf 105016045559987) (lf 105016045559987)) (node (lf 778319) (lf 8560081973902582349860) (lf 778319) (lf 778319)) (lf 115457101795695841518534718)) (node (node (lf 319523) (lf 116556554731544) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1071972721200316458) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 7010564482205951082538) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 33538124898341) (lf 102258474123304) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738501) (lf 6936741458422261956616) (lf 14832738501) (lf 14832738501)) (node (lf 110620845065368920025317422) (lf 7674728343549600366652) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 123158389325876) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672361) (lf 1144009971320455214) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630359) (lf 6936741465019331723284) (lf 1630359) (lf 1630359)) (lf 134706416615636)) (node (node (lf 12013707411) (lf 918828887084204056) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1044957718224109576) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 9002857874867945439268) (lf 876647) (lf 876647)) (lf 2105599)) (node (node (lf 94569074278532) (lf 6862963501421172195358) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512007) (lf 950363987596787772) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 9445831937515448074282) (lf 132506789388489) (lf 132506789388489)) (lf 3424585)) (node (node (lf 130304007577765) (lf 1080973869248479272) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 7010609499510527197192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 9445831947411052724284) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 13086556184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841536971112478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 7822203208151649861676) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 6493992582353198022670) (lf 132505178595529) (lf 132505178595529)) (lf 70926084153425)) (node (node (lf 1663115) (lf 112163273277516) (lf 1663115) (lf 1663115)) (node (lf 33538661834789) (lf 1008918473160097846) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810643) (lf 9002857866071852417044) (lf 1810643) (lf 1810643)) (lf 2105561)) (node (node (lf 1302683) (lf 116553870114840) (lf 1302683) (lf 1302683)) (node (lf 34638307647519) (lf 1004406082002976804) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 8560081975002093977638) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 26940786663433) (lf 1144001175226859550) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 6493893499862860808200) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 9002947953457562779696) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 1089541) (lf 10939760680) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 8855274919476792344620) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 7674692289463813898254) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 43433863667727) (lf 86864103194648) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437260579116744491030) (lf 8265060189303468556360) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 6567806592340562624548) (lf 6510321741) (lf 6510321741)) (lf 70926889558077)) (node (node (lf 86441664369572064459407374) (lf 102262903357464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819341489) (lf 1004399485335765034) (lf 12819341489) (lf 12819341489)) (node (lf 16443547845) (lf 9002866883166711824422) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 102815948431499) (lf 1008900880973791272) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388921925) (lf 8560027915313891016712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218401956012) (lf 9445588747533616136242) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 95668450803758) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 9371783754641110941742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038938879508502) (lf 6936714443421567451156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880243)) (node (node (lf 5435940873) (lf 102258474024984) (lf 5435940873) (lf 5435940873)) (node (lf 103916399583387) (lf 1080980467123880020) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 6936777502612443775012) (lf 1827023) (lf 1827023)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 131949717749784) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1153037514493132842) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 7674692304856976687146) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 59926672416805) (lf 139646432870440) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 6936768480020026228744) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 9445615774628938547260) (lf 140203907735783) (lf 140203907735783)) (lf 3441021))) (node (node (node (lf 1677795335) (lf 139648916504628) (lf 1677795335) (lf 1677795335)) (node (lf 11879702701) (lf 102262903357492) (lf 11879702701) (lf 11879702701)) (node (lf 6510288981) (lf 6567833605142233874452) (lf 6510288981) (lf 6510288981)) (lf 2089207)) (node (node (lf 1220629) (lf 1080958476085461016) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 950362884998135822) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 8707800041680603316260) (lf 1925349) (lf 1925349)) (lf 2105569)) (node (node (lf 1368103) (lf 7822194193255813709854) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1044951124644003900) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 9002812845468741419056) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 12684992677) (lf 1008918473160097832) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 8707709954294892953608) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 8781695128555888640080) (lf 62129856946281) (lf 62129856946281)) (lf 10939170840)))) (node (node (node (node (lf 1335429) (lf 1080971123556745246) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 94561624293420) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353741) (lf 6936723447322287325198) (lf 132506252353741) (lf 132506252353741)) (lf 111225898279995991998988336)) (node (node (lf 13624500363) (lf 113262784905294) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 123153624596534) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827019) (lf 9003074038853966594068) (lf 1827019) (lf 1827019)) (lf 8389615731)) (node (node (lf 10671579283) (lf 139646432870424) (lf 10671579283) (lf 10671579283)) (node (lf 11732412989545260630046) (lf 1062965521542905892) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7315693637) (lf 6936777503711955402790) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 57727649128485) (lf 9371783745845017919518) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 8781289765007005958152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630988) (lf 9003074054247129382960) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 94568939159596) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 8855392013067104190508) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632852) (lf 9445579720543152078862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057660081)) (node (node (lf 96217938911367) (lf 86865042718744) (lf 96217938911367) (lf 96217938911367)) (node (lf 1531963) (lf 8855365006862502707272) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 8560054952304818077732) (lf 8389369933) (lf 8389369933)) (lf 114852675792889672658288700)) (node (node (lf 999903581552459918) (lf 109959484866584) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548465) (lf 950363986388828202) (lf 1548465) (lf 1548465)) (node (lf 7449944167) (lf 6936768498711723900970) (lf 7449944167) (lf 7449944167)) (lf 3326257)) (node (node (lf 8633913991695816810658) (lf 900815587817930792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027432139) (lf 9445471630853560107016) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 9445795913116475555890) (lf 69826572574799) (lf 69826572574799)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1008913530592428078) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 918829989817319470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2023641) (lf 9002749779680795328532) (lf 2023641) (lf 2023641)) (lf 68727329415253)) (node (node (lf 401417) (lf 131948911853592) (lf 401417) (lf 401417)) (node (lf 138001528610987) (lf 950349690455752712) (lf 138001528610987) (lf 138001528610987)) (node (lf 8657838161) (lf 9002812838871671652388) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 29140078370853) (lf 86864908582942) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 1004406082808283184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 9445579735936314867754) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935)) (node (node (lf 11879686315) (lf 8321941544) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 9445669817824467091516) (lf 140203907735727) (lf 140203907735727)) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 123158389325878) (lf 40134926082057) (lf 40134926082057)) (node (lf 131953275027628) (lf 1008919572671742004) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510288921) (lf 9002803822876323872788) (lf 6510288921) (lf 6510288921)) (lf 17249001717)) (node (node (lf 14295408787) (lf 95661135872024) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656064065580) (lf 950349691261059092) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1925351) (lf 8781695104366632828964) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 783713200205316126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1071979319478042684) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 7674692308155511570480) (lf 7181262891) (lf 7181262891)) (lf 3539285)) (node (node (lf 1433647) (lf 1008919572671741992) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 7674701293364533772296) (lf 6510223439) (lf 6510223439)) (lf 70926084202601) (lf 109964249595928))))) (node (node (node (node (node (lf 90117) (lf 131954482479128) (lf 90117) (lf 90117)) (node (lf 34637904994343) (lf 131949717749800) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 8781587002582412951560) (lf 62128917192777) (lf 62128917192777)) (lf 62129856716849)) (node (node (lf 109960357789828) (lf 1008908582051905594) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 123153624596532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843417) (lf 8707664924895688933396) (lf 1843417) (lf 1843417)) (lf 2023657)) (node (node (lf 3691241495) (lf 1008901980485435416) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 950352990869733412) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 6567806593440074252326) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 126455515504802) (lf 918821190502875166) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595147913) (lf 1071979319612260414) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 9445579739234849751088) (lf 16846282987) (lf 16846282987)) (lf 3375457))) (node (node (node (lf 1597575) (lf 10939170856) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 837764092583657516) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898670280) (lf 6936768483318561112078) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107217)) (node (node (lf 1679533) (lf 123153624596515) (lf 1679533) (lf 1679533)) (node (lf 64324987297813) (lf 8855392020763685584954) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 6936723459416915230756) (lf 1728667) (lf 1728667)) (lf 17114816747)) (node (node (lf 1548443) (lf 131948911968280) (lf 1548443) (lf 1548443)) (node (lf 17114325167) (lf 1153044111160246308) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 8560136018197622521894) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 32438747504683) (lf 8265096195010743402526) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 9445399573259522048008) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873069) (lf 8560136024794692288562) (lf 132507057873069) (lf 132507057873069)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746027) (lf 1008901980485484590) (lf 131404458746027) (lf 131404458746027)) (node (lf 9003002018649834406036) (lf 8707800029585975410702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464106941382832)) (node (node (lf 927828394254614662) (lf 1080950779503951896) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94902964506261946789871642) (lf 8855446073854818779212) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810645) (lf 6936768495413189017636) (lf 1810645) (lf 1810645)) (lf 115457138711704186634616894)) (node (node (lf 794655) (lf 1008919572671741976) (lf 794655) (lf 794655)) (node (lf 1614019) (lf 1044951123436044330) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 9002803834970951778346) (lf 16040927463) (lf 16040927463)) (lf 3391797)) (node (node (lf 26941055131685) (lf 95665833492520) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771277) (lf 8781397851398063046664) (lf 14832771277) (lf 14832771277)) (node (lf 69826438094895) (lf 8707718990081450033212) (lf 69826438094895) (lf 69826438094895)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 113260637044788) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688745) (lf 9371954891426951331886) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827015) (lf 9002758786880050085908) (lf 1827015) (lf 1827015)) (lf 112434676543674628493180980)) (node (node (lf 1204243) (lf 94561624227864) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1004406080123928584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909264) (lf 8560136017098110894116) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 1729453183732678752)) (node (node (lf 88255274378863047984037892) (lf 6420241643651337650206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1153037514895786032) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 9445669807928862441514) (lf 16175145191) (lf 16175145191)) (lf 3293509)) (node (node (lf 130304812884139) (lf 918844280247222312) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 7674647250169005228040) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 9003074060844199149628) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244417)))) (node (node (node (node (lf 155655) (lf 878297595452440606) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 783720896786710572) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858317001) (lf 9445831918823750402056) (lf 114912858317001) (lf 114912858317001)) (lf 70926084186193)) (node (node (lf 1171595) (lf 107214866972730) (lf 1171595) (lf 1171595)) (node (lf 133052920774802) (lf 139646433460276) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007643) (lf 7231970434992514236436) (lf 1007643) (lf 1007643)) (lf 2007257)) (node (node (lf 1677893641) (lf 3624304664) (lf 1677893641) (lf 1677893641)) (node (lf 34638576082975) (lf 950357388916310052) (lf 34638576082975) (lf 34638576082975)) (node (lf 1597603) (lf 6567833615037838524454) (lf 1597603) (lf 1597603)) (lf 3522841)) (node (node (lf 26940786663461) (lf 837756396002263070) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 1153051261945249900) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8560226095687728234544) (lf 15772246187) (lf 15772246187)) (lf 3490145))) (node (node (node (lf 1335443) (lf 113262784528424) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 94566321930284) (lf 97318524510351) (lf 97318524510351)) (node (lf 1745107) (lf 9445525677347623534606) (lf 1745107) (lf 1745107)) (lf 141303419363537)) (node (node (lf 3154370575) (lf 1144037461594194016) (lf 3154370575) (lf 3154370575)) (node (lf 30239992635415) (lf 1080966173472718906) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956932425629850) (lf 8781397866791225835556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1144052310303654074)) (node (node (lf 120958896783508) (lf 927843783054671896) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200551866527) (lf 1004406082137194534) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443613413) (lf 9445579733737291612198) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 90068884532266470469812234) (lf 1080950780309930014) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 6567779555349635563528) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152652) (lf 8560145031993947045938) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162479))) (node (node (node (lf 11074183301) (lf 94568939749420) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 1144009971319881774) (lf 131403384938639) (lf 131403384938639)) (node (lf 729111) (lf 6272631656766815633428) (lf 729111) (lf 729111)) (lf 111830139851395719213236274)) (node (node (lf 7600842271574514024582) (lf 95660598951960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105016045559979) (lf 8855446078252865290324) (lf 105016045559979) (lf 105016045559979)) (node (lf 1040479) (lf 8707655926492527198244) (lf 1040479) (lf 1040479)) (lf 141304358887615)) (node (node (lf 352291) (lf 1080987063388209176) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1071979318270083114) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 8707664936990316838954) (lf 16040911047) (lf 16040911047)) (lf 3473719)) (node (node (lf 59926403964965) (lf 116553870114856) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480325) (lf 7674611221371986198536) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735787) (lf 8560172059089269456956) (lf 140203907735787) (lf 140203907735787)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 131952334995508) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 102258474139700) (lf 7583703085) (lf 7583703085)) (node (lf 2023575) (lf 8707628896098669903892) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 12013723795) (lf 927836086473162776) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 950349690858405902) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 9445579732637779984420) (lf 942187) (lf 942187)) (lf 17249067249)) (node (node (lf 125355869642914) (lf 7379472335485979164702) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 950367286131720252) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 6936777509209513541680) (lf 15638241481) (lf 15638241481)) (lf 3391821)) (node (node (lf 12685025453) (lf 109959484866600) (lf 12685025453) (lf 12685025453)) (node (lf 8781650092566125265038) (lf 7231970428395444469768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 9445669818923978719294) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 94568939094040)))) (node (node (node (node (lf 1106053) (lf 927848736225869854) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 8264925065921484406828) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353743) (lf 6936714440123032567822) (lf 132506252353743) (lf 132506252353743)) (lf 70926084153393)) (node (node (lf 11476787339) (lf 954876383787122766) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 112158508154934) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810635) (lf 9445579723841686962196) (lf 1810635) (lf 1810635)) (lf 1908953)) (node (node (lf 1269907) (lf 123151745187864) (lf 1269907) (lf 1269907)) (node (lf 69823216672815) (lf 950373881590972452) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 8707655927592038826022) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 57727649128487) (lf 8264979101420431556638) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 6936615357632695353352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 8707908134668730171440) (lf 68727060930605) (lf 68727060930605)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 139648916504616) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 837764097012875308) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8560136005003482988558) (lf 1744981) (lf 1744981)) (lf 132507057856689)) (node (node (lf 96217938911371) (lf 774706000279355416) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437512784544503578662) (lf 8855355999663247949896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389402717) (lf 6936741473815424745508) (lf 8389402717) (lf 8389402717)) (lf 70926889492541)) (node (node (lf 105014031999119) (lf 1144016568389681176) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 950357389318963242) (lf 1564849) (lf 1564849)) (node (lf 16443547813) (lf 9445588740936546369574) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 129205167038635) (lf 95661001654312) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 8707601867903835865096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 9002947954557074407474) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342703))) (node (node (node (lf 1543577607) (lf 837765199141748782) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 7600977388355065577518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777875) (lf 7010501419716539875348) (lf 1777875) (lf 1777875)) (lf 16846315699)) (node (node (lf 401423) (lf 112155286634520) (lf 401423) (lf 401423)) (node (lf 138001394393259) (lf 1080987064193646688) (lf 138001394393259) (lf 138001394393259)) (node (lf 2089183) (lf 7010564478907416199204) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 1144046255204073496) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 846773492539424816) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 8560136020396645777450) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955)) (node (node (lf 59927477755949) (lf 102258474139688) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028331806735) (lf 7010555456314998652936) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 8560226102284798001212) (lf 132507192058063) (lf 132507192058063)) (lf 3506557))) (node (node (node (lf 2751668233) (lf 102265520603190) (lf 2751668233) (lf 2751668233)) (node (lf 132503030849709) (lf 1008916274136809524) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385289) (lf 6936768486617095995412) (lf 5973385289) (lf 5973385289)) (lf 2023655)) (node (node (lf 46732801122323) (lf 94566321848344) (lf 46732801122323) (lf 46732801122323)) (node (lf 1423171021246464044) (lf 1004406080526581774) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990885) (lf 9002947946860493013028) (lf 1990885) (lf 1990885)) (lf 17248952545)) (node (node (lf 30239724216359) (lf 8264916051025648255006) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 1044957721713770556) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 9445534703238575964208) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 15906218149) (lf 1080976068271767592) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412361) (lf 8781496930589865377800) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202605) (lf 8781713142954398154832) (lf 70926084202605) (lf 70926084202605)) (lf 13086654488)))) (node (node (node (node (lf 1597573) (lf 89620801880094) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 918828887084269612) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353737) (lf 8781397854696597929998) (lf 132506252353737) (lf 132506252353737)) (lf 111225898279995991730552880)) (node (node (lf 1417355) (lf 1144027568137027662) (lf 1417355) (lf 1417355)) (node (lf 64324987412501) (lf 1144037459110920246) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056415) (lf 9445795896623801139220) (lf 2056415) (lf 2056415)) (lf 8389615675)) (node (node (lf 10671579275) (lf 102258474139672) (lf 10671579275) (lf 10671579275)) (node (lf 12819325103) (lf 1062972118612672548) (lf 12819325103) (lf 12819325103)) (node (lf 7315693605) (lf 7010564480006927826982) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 57727112224777) (lf 8265060166213724373022) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 6051198663690790535176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824881924623630630956) (lf 9445795912016963928112) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 107213926858796) (lf 4630814725) (lf 4630814725)) (node (lf 105015105904807) (lf 954857687324721196) (lf 105015105904807) (lf 105015105904807)) (node (lf 134704738771141) (lf 7674701296663068655630) (lf 134704738771141) (lf 134704738771141)) (lf 132506789224625)) (node (node (lf 113810124955783) (lf 837756396002066456) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638710399027) (lf 8855446071655795523656) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305045) (lf 8707628904894762926116) (lf 15101305045) (lf 15101305045)) (lf 114852675792889672121417788)) (node (node (lf 999903581552427150) (lf 954875276826345496) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2105533) (lf 1004407181917274154) (lf 2105533) (lf 2105533)) (node (lf 7047274535) (lf 7010555475006696325162) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 8633859947400709554314) (lf 918829986595848232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 6494001586253917896712) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 9445831941913494585394) (lf 69826572574767) (lf 69826572574767)) (lf 3391859))) (node (node (node (lf 4765048839) (lf 1144021519413788718) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 8265069182209072152622) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 9445471637450629873684) (lf 1777815) (lf 1777815)) (lf 68727329415221)) (node (node (lf 663561) (lf 8321826840) (lf 663561) (lf 663561)) (node (lf 102816351084699) (lf 1004392885984198664) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 9445534696641506197540) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70927023841393)) (node (node (lf 24741763391493) (lf 86865042800670) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412634141899923931268) (lf 1044957720908464176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 8707718980185845383210) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567)) (node (node (lf 130304007577771) (lf 139646432886824) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967755) (lf 8707655911099364409352) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507191861423) (lf 8707908141265799938108) (lf 132507191861423) (lf 132507191861423)) (lf 3441023))) (node (node (node (lf 79791760605869319544422404) (lf 10939760694) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 1080977167783411764) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272277) (lf 9445525680646158417940) (lf 15101272277) (lf 15101272277)) (lf 16577896681)) (node (node (lf 14295408773) (lf 837765192095219736) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 1004392886789505044) (lf 12685107373) (lf 12685107373)) (node (lf 1990887) (lf 9003074047650059616292) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 6862972508620426952734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1153024867290472508) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 8560136023695180660784) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 26941189349415) (lf 1080977167783411752) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965263) (lf 9445588724443871952904) (lf 7583965263) (lf 7583965263)) (lf 62129856913489) (lf 112163272884248))))) (node (node (node (node (node (lf 155653) (lf 10939760664) (lf 155653) (lf 155653)) (node (lf 26941189316623) (lf 1144046255204073512) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223433) (lf 9002947931467330224136) (lf 6510223433) (lf 6510223433)) (lf 70926084186217)) (node (node (lf 13422895238) (lf 1008913531397734458) (lf 13422895238) (lf 13422895238)) (node (lf 133603213598867) (lf 1144037459110920244) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777865) (lf 9002812830075578630164) (lf 1777865) (lf 1777865)) (lf 17248985305)) (node (node (lf 10671546515) (lf 1080959575597105176) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 1004396186398179364) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 6936741474914936373286) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 1035923583015338118) (lf 1008893184392462366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 1153037515835310142) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 8707718983484380266544) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 1204363) (lf 10939187240) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 927836086473244716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898653896) (lf 7010555459613533536270) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192107185)) (node (node (lf 112161729888388) (lf 123156242071648) (lf 112161729888388) (lf 112161729888388)) (node (lf 11363464594523139899412) (lf 8855446063959214129210) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056395) (lf 7010510435711887654948) (lf 2056395) (lf 2056395)) (lf 17114816699)) (node (node (lf 1548437) (lf 8321941528) (lf 1548437) (lf 1548437)) (node (lf 17114325151) (lf 950352991003951142) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 8707709970787567370278) (lf 16443580645) (lf 16443580645)) (lf 3457321)) (node (node (lf 90067113590792198824411146) (lf 8855446048566051340318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 6125057697579801018376) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 8707709977384637136946) (lf 132507057823949) (lf 132507057823949)) (lf 3244397))) (node (node (node (lf 1220741) (lf 1008900885470511148) (lf 1220741) (lf 1220741)) (node (lf 131403384971407) (lf 1144009971319865390) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 8781587005880947834894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818463007429755056)) (node (node (lf 927837190347636870) (lf 86869740339224) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665770) (lf 1008918475039309900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810637) (lf 7010555471708161441828) (lf 1810637) (lf 1810637)) (lf 115457138711704186097745982)) (node (node (lf 794649) (lf 113258019799064) (lf 794649) (lf 794649)) (node (lf 1630403) (lf 1062965521945559082) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9445525692740786323498) (lf 16577798375) (lf 16577798375)) (lf 3506485)) (node (node (lf 33538393350187) (lf 1144009971319816232) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906513101) (lf 9445480638052814864392) (lf 15906513101) (lf 15906513101)) (node (lf 110621361578709332567834702) (lf 8781505966376422457404) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 113262784528436) (lf 10134610055) (lf 10134610055)) (node (lf 7583703087) (lf 1080959576402952238) (lf 7583703087) (lf 7583703087)) (node (lf 2023647) (lf 6494019607249497178132) (lf 2023647) (lf 2023647)) (lf 16443662549)) (node (node (lf 3422724115) (lf 837764092583575576) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 950373879711924232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 8707709969688055742500) (lf 843877) (lf 843877)) (lf 17249067249)) (node (node (lf 88255274414891845003001860) (lf 774706000816341022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 1153044111965552688) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 9003074050948594499626) (lf 15638257865) (lf 15638257865)) (lf 3342661)) (node (node (lf 15906218155) (lf 927851479636181032) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297862) (lf 9002812823478508863496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017710) (lf 9445795918614033694780) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107212987154456)))) (node (node (node (node (lf 155659) (lf 89620801290270) (lf 155659) (lf 155659)) (node (lf 61026184060943) (lf 6862972516317008347180) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178595533) (lf 6936642382528994508814) (lf 132505178595533) (lf 132505178595533)) (lf 70926084186161)) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1269899) (lf 1269899)) (node (lf 1089973376418857106) (lf 1008908577555300406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608356753915930) (lf 8560136008302017871892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248887001)) (node (node (lf 10330573011789929414664) (lf 102258474123288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705583) (lf 1004400584444756004) (lf 69823216705583) (lf 69823216705583)) (node (lf 8929278100447367282850) (lf 6936768496512700645414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 22542605918217) (lf 1008893184392478750) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 6124958618387998687240) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 8707800048277673082928) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 1597587) (lf 123156241842216) (lf 1597587) (lf 1597587)) (node (lf 131403519221931) (lf 7600896322462261133356) (lf 131403519221931) (lf 131403519221931)) (node (lf 1728707) (lf 7010609502809062080526) (lf 1728707) (lf 1728707)) (lf 132507191877809)) (node (node (lf 5301854223) (lf 1144037463741677664) (lf 5301854223) (lf 5301854223)) (node (lf 34638307581975) (lf 9372026955618059157562) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 9445480653445977653284) (lf 1810525) (lf 1810525)) (lf 70926889607277)) (node (node (lf 1302559) (lf 1008908577555300376) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 1044957720237375526) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906676933) (lf 8560145025396877279270) (lf 15906676933) (lf 15906676933)) (lf 3260715)) (node (node (lf 90068884532267569981440010) (lf 9372026940224896368670) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 6936714436824497684488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152620) (lf 8707718984583891894322) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211631))) (node (node (node (lf 13221666949) (lf 107213927448620) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 8264979110216524578862) (lf 131404458745999) (lf 131404458745999)) (node (lf 974919) (lf 6493992585651732906004) (lf 974919) (lf 974919)) (lf 16846332147)) (node (node (lf 122889) (lf 3489988632) (lf 122889) (lf 122889)) (node (lf 103916399648939) (lf 1008922873085821012) (lf 103916399648939) (lf 103916399648939)) (node (lf 778271) (lf 9002803831672416895012) (lf 778271) (lf 778271)) (lf 140204578824383)) (node (node (lf 417827) (lf 123153624596504) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1098994318964588586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7010609518202224869418) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 59927477723179) (lf 123151745187880) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906611405) (lf 9002776794681489833992) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090831) (lf 8707746011679214305340) (lf 132507192090831) (lf 132507192090831)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 131954482479156) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 123151745204276) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002143725928598) (lf 9002776801278559600660) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631)) (node (node (lf 12013756563) (lf 954857684640038936) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 950352989393338382) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 8707718976887310499876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248952545)) (node (node (lf 125355399856260) (lf 7527046288075924013086) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165191) (lf 1004410481660166204) (lf 13893165191) (lf 13893165191)) (node (lf 16175145161) (lf 7010564485504485965872) (lf 16175145161) (lf 16175145161)) (lf 3490125)) (node (node (lf 130304812916909) (lf 1144024264971190312) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092016033906830) (lf 7674692286165279014920) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372022478413690945710) (lf 9445804926912800079934) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 107213926793240)))) (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 34637770743823) (lf 8855220876281263800364) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 8707601871202370748430) (lf 123709085556937) (lf 123709085556937)) (lf 62129454063665)) (node (node (lf 13624270987) (lf 1008919579315667022) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 1008922871206674486) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056413) (lf 9002866873271107174420) (lf 2056413) (lf 2056413)) (lf 1153056760913527000)) (node (node (lf 1269899) (lf 131948911951896) (lf 1269899) (lf 1269899)) (node (lf 69823216672799) (lf 1004417077119418404) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 9002803832771928522790) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 57727112241161) (lf 8855274911780210950174) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 7010402333927667777544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 8781695110963702595632) (lf 62129722466349) (lf 62129722466349)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155279) (lf 8265060173910305767468) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327135043605) (lf 8707709957593427836942) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347153)) (node (node (lf 113810124955787) (lf 783713199668314136) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512784544503578646) (lf 918844283468480584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 7010528450110397169700) (lf 6241820749) (lf 6241820749)) (lf 68727329366077)) (node (node (lf 999886538786652302) (lf 954873077803057176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2105535) (lf 950362886877184042) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 8781695105466144456742) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 102816082649227) (lf 95661135872040) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285802504266) (lf 8781388844198808289288) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994217999302828) (lf 9445669812326908952626) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 927848737299611694) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 8265060175009817395246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827033) (lf 7674584206371291693076) (lf 1827033) (lf 1827033)) (lf 9224480056519836713138)) (node (node (lf 663567) (lf 116553870016536) (lf 663567) (lf 663567)) (node (lf 105015911276715) (lf 9372026976508780085344) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 7674647265562168016932) (lf 1826975) (lf 1826975)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 139646433460248) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 950362887279837232) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8707709972986590625834) (lf 1908841) (lf 1908841)) (lf 3244349)) (node (node (lf 59927477723173) (lf 112155286749224) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 7231916385199915925512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 8707800054874742849596) (lf 132507192058031) (lf 132507192058031)) (lf 3359103))) (node (node (node (lf 4899151881) (lf 113262784528438) (lf 4899151881) (lf 4899151881)) (node (lf 16174686383) (lf 1008918473160097844) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 7674638249566820237332) (lf 5973385241) (lf 5973385241)) (lf 17114783987)) (node (node (lf 46732801155093) (lf 1144008871808172056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900734477227950124) (lf 1004407180038225934) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876163) (lf 9445669804630327558180) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 774706005648179230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1062965523153518652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 7010609521500759752752) (lf 7315742763) (lf 7315742763)) (lf 3424597)) (node (node (lf 15906349229) (lf 112158508154920) (lf 15906349229) (lf 15906349229)) (node (lf 5436465225) (lf 9002857859474782650376) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 9445795929609149972560) (lf 62129856946257) (lf 62129856946257)) (lf 102265520603160)))) (node (node (node (node (lf 1138823) (lf 107212987924510) (lf 1138823) (lf 1138823)) (node (lf 61027123585063) (lf 1008900880973856812) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229322191048) (lf 6494019603950962294798) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 111225898279994892218925104)) (node (node (lf 1679499) (lf 1008922877850550356) (lf 1679499) (lf 1679499)) (node (lf 33538661720085) (lf 8265060181606887161914) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826971) (lf 9445831925420820168724) (lf 1826971) (lf 1826971)) (lf 8523833459)) (node (node (lf 12550660251) (lf 112155286749208) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 1098994318561935396) (lf 12819325087) (lf 12819325087)) (node (lf 7852564549) (lf 7010609516003201613862) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 57727649128457) (lf 8855355976573503766558) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 6936642379230459625480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 9445804919216218685488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309929))) (node (node (node (lf 1122437) (lf 94568939175980) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 8855446056262632734764) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 7674728318260832927758) (lf 134704470204565) (lf 134704470204565)) (lf 9445818464107210014928)) (node (node (lf 113811198697607) (lf 918821190502694936) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638710399019) (lf 8265069198701746569292) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305037) (lf 9002776810074652622884) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 1008918473160097816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2105521) (lf 950367284923760682) (lf 2105521) (lf 2105521)) (node (lf 7449927719) (lf 7674638261661448142890) (lf 7449927719) (lf 7449927719)) (lf 3195187)) (node (node (lf 8633913990596238000266) (lf 927837185984806952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980293) (lf 6936723444023752441864) (lf 13758980293) (lf 13758980293)) (node (lf 62129856700463) (lf 7231979464182001549372) (lf 62129856700463) (lf 62129856700463)) (lf 3228021))) (node (node (node (lf 9597689991) (lf 10939187252) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 8265096203806836424750) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728711) (lf 6494001592850987663380) (lf 1728711) (lf 1728711)) (lf 64329148440629)) (node (node (lf 5436219401) (lf 139646432772120) (lf 5436219401) (lf 5436219401)) (node (lf 138001260109995) (lf 950352988990685192) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714764496) (lf 7010609514903689986084) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 70927023841377)) (node (node (lf 55528894308389) (lf 1008893184392364062) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1062965522348212272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 9445588743135569625130) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 11611234469) (lf 1008908577555300392) (lf 11611234469) (lf 11611234469)) (node (lf 114912858267791) (lf 9002803816279254106120) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 8781695117560772362300) (lf 140203773485231) (lf 140203773485231)) (lf 3473791))) (node (node (node (lf 9195012228) (lf 139648916504630) (lf 9195012228) (lf 9195012228)) (node (lf 92484965266054652776169490) (lf 1008922871206674484) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564368585) (lf 6936777493816350752788) (lf 14564368585) (lf 14564368585)) (lf 2023669)) (node (node (lf 116558232961156) (lf 900815587817930776) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548475) (lf 950352989795991572) (lf 1548475) (lf 1548475)) (node (lf 1892547) (lf 9445795905419894161444) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 8264925058224903012382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877768) (lf 1153037515701092412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 8707709976285125509168) (lf 16846266603) (lf 16846266603)) (lf 3408215)) (node (node (lf 34637904994347) (lf 1080987063388209192) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436448841) (lf 7674728314962298044424) (lf 5436448841) (lf 5436448841)) (lf 62129856913457) (lf 113262784528408))))) (node (node (node (node (node (lf 548869) (lf 13087244312) (lf 548869) (lf 548869)) (node (lf 61026184060967) (lf 139646433460264) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 9445669789237164769288) (lf 7583965257) (lf 7583965257)) (lf 62129722695761)) (node (node (lf 13422895236) (lf 1080971125435793466) (lf 13422895236) (lf 13422895236)) (node (lf 102266595197074) (lf 131949717749812) (lf 102266595197074) (lf 102266595197074)) (node (lf 1007691) (lf 9445534687845413175316) (lf 1007691) (lf 1007691)) (lf 2105589)) (node (node (lf 10671546503) (lf 95665833492504) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 950356289404665892) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 7010528451209908797478) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 126455045701766) (lf 1080950779504132126) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 1153044112905076798) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 8781505959779352690736) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 1335435) (lf 102265520603176) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 954857684640120876) (lf 97318524510375) (lf 97318524510375)) (node (lf 696403) (lf 7674638246268285353998) (lf 696403) (lf 696403)) (lf 132507192074449)) (node (node (lf 1171471) (lf 123153624596547) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785684) (lf 1008908579434659898) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1663131) (lf 8560036937906308562980) (lf 1663131) (lf 1663131)) (lf 16846315707)) (node (node (lf 1810581) (lf 900822184887795736) (lf 1810581) (lf 1810581)) (node (lf 105015911243935) (lf 1004399485067329574) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241477) (lf 8781496947082539794470) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 90068884532267570048622626) (lf 1008893186271871006) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13758980235) (lf 6272631650169745866760) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 9002857882564526833714) (lf 132507057823917) (lf 132507057823917)) (lf 3309933))) (node (node (node (lf 1351813) (lf 1008913530458210348) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 837765192095285294) (lf 105015105872015) (lf 105015105872015)) (node (lf 729159) (lf 8781695092272004923406) (lf 729159) (lf 729159)) (lf 1990771)) (node (node (lf 927837191354310794) (lf 1144001175226662936) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 94905178124558541550665754) (lf 9371954907919625748556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 7674638258362913259556) (lf 794719) (lf 794719)) (lf 115457138711701987074490430)) (node (node (lf 303139) (lf 1008922871206674456) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1062972119015325738) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 6936777505910978658346) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 59926672416811) (lf 3624304680) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629957) (lf 6494019600652427411464) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 9445588753031174275132) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 123156241842228) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 9372026949020989390894) (lf 3288703017) (lf 3288703017)) (node (lf 2023623) (lf 6567806583544469602324) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 10134659219) (lf 900814488306286616) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1004417075240370184) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876645) (lf 8781496945983028166692) (lf 876645) (lf 876645)) (lf 17249067233)) (node (node (lf 88255274414894044026257412) (lf 774706000950558750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1153044112099770418) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 9445795908718429044778) (lf 16175145189) (lf 16175145189)) (lf 3375433)) (node (node (lf 11879686309) (lf 1008916274136809512) (lf 11879686309) (lf 11879686309)) (node (lf 8191291231262545068174) (lf 9445534681248343408648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 9445804925813288452156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10939072536)))) (node (node (node (node (lf 548883) (lf 878304192522305566) (lf 548883) (lf 548883)) (node (lf 34637770743847) (lf 7379481350381815316524) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573321) (lf 6125057700878335901710) (lf 123709085573321) (lf 123709085573321)) (lf 62129722499121)) (node (node (lf 1400971) (lf 1080976073842098252) (lf 1400971) (lf 1400971)) (node (lf 1089973376418857106) (lf 1144016568389681206) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827037) (lf 8707709960891962720276) (lf 1827037) (lf 1827037)) (lf 2105577)) (node (node (lf 3959676955) (lf 112155286732824) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 950362886474530852) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 7010555472807673069606) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 57727112241189) (lf 1080950779504148510) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 6272532570977943535624) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 8781587024572645507120) (lf 68726792478765) (lf 68726792478765)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 123158389325864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 8264979109117012951084) (lf 105015240155303) (lf 105015240155303)) (node (lf 1990867) (lf 7231970431693979353102) (lf 1990867) (lf 1990867)) (lf 141303419347177)) (node (node (lf 5301985295) (lf 131954482577520) (lf 5301985295) (lf 5301985295)) (node (lf 65425170161703) (lf 7600977402648716738632) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 6494019616045590200356) (lf 6510321749) (lf 6510321749)) (lf 70926889558125)) (node (node (lf 4228112399) (lf 1080966172666970136) (lf 4228112399) (lf 4228112399)) (node (lf 1564861) (lf 950356289807319082) (lf 1564861) (lf 1564861)) (node (lf 15906676901) (lf 8781505954281794551846) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 102816082665643) (lf 1144001175227432990) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 7674584199774221926408) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 9002866889763781591090) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 95668450787374) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 8855274920576303972398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 974871) (lf 6567779561946705330196) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 3288457225) (lf 3624206360) (lf 3288457225) (lf 3288457225)) (node (lf 138001394393267) (lf 9371954912317672259668) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 9445525689442251440164) (lf 1843423) (lf 1843423)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 1144037459110920216) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1099000916034355242) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 7231970447087142141994) (lf 16577781927) (lf 16577781927)) (lf 3522871)) (node (node (lf 33538393350181) (lf 8321925160) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 6567833598545164107784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 8781532987974186729532) (lf 132507192090799) (lf 132507192090799)) (lf 3416479))) (node (node (node (lf 1122313) (lf 10939760692) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126824) (lf 1008908577555300404) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777753) (lf 9445498659048394145812) (lf 1777753) (lf 1777753)) (lf 2023667)) (node (node (lf 7748434236364146507923) (lf 1008900880973791256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 1004396184921784334) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 9002866882067200196644) (lf 1892581) (lf 1892581)) (lf 2105585)) (node (node (lf 1026915284114751620) (lf 7600833264370896437278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 1004417078730031164) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 8707664940288851722288) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055)) (node (node (lf 15906250925) (lf 927853678659469352) (lf 15906250925) (lf 15906250925)) (node (lf 1712209) (lf 8560136001704948105224) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8707908152260916215888) (lf 1974385) (lf 1974385)) (lf 107214061027352)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 61027123585067) (lf 783720901484331052) (lf 61027123585067) (lf 61027123585067)) (node (lf 132505178579145) (lf 6272640660667535507470) (lf 132505178579145) (lf 132505178579145)) (lf 70926083956785)) (node (node (lf 11476885643) (lf 1080977173353726030) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 1080987063388209206) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810587) (lf 9002947938064399990804) (lf 1810587) (lf 1810587)) (lf 8523849851)) (node (node (lf 1532059) (lf 8321925144) (lf 1532059) (lf 1532059)) (node (lf 69823216607263) (lf 1044957720103157796) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 9445525690541763067942) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 26940786647049) (lf 837756400431480862) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 7674485120582419595272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 8781713125362212110384) (lf 68726792233005) (lf 68726792233005)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 878297596391964716) (lf 2483200005) (lf 2483200005)) (node (lf 131404458762415) (lf 8265096202707324796972) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400632900) (lf 8781496933888400261134) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419347121)) (node (node (lf 113811198697611) (lf 86864908501016) (lf 113811198697611) (lf 113811198697611)) (node (lf 11437512784544503480342) (lf 9371864833728054919240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369941) (lf 7674611236765148987428) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658419804)) (node (node (lf 999903581552459926) (lf 1008916274136809496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248542897) (lf 1004406082405629994) (lf 17248542897) (lf 17248542897)) (node (lf 1892455) (lf 6567833617236861780010) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 6862972516324592599178) (lf 837765192095219752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153092) (lf 9002749773083725561864) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 9003074055346641010738) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 1008901984982138926) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 8855355985369596788782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777863) (lf 8707601874500905631764) (lf 1777863) (lf 1777863)) (lf 2007157)) (node (node (lf 5436219407) (lf 123151745089560) (lf 5436219407) (lf 5436219407)) (node (lf 105015911211163) (lf 1144037459111149664) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 8707664933691781955620) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 783713199668396062) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 846773493344731184) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 8781496949281563050026) (lf 62129453998121) (lf 62129453998121)) (lf 3244351)) (node (node (lf 97318390292645) (lf 123151745204264) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 7674638242969750470664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 8781587031169715273788) (lf 140203907735759) (lf 140203907735759)) (lf 3383707))) (node (node (node (lf 4899282953) (lf 123156241842230) (lf 4899282953) (lf 4899282953)) (node (lf 16174686381) (lf 112158508154932) (lf 16174686381) (lf 16174686381)) (node (lf 6510288969) (lf 8707655917696434176020) (lf 6510288969) (lf 6510288969)) (lf 17114783975)) (node (node (lf 10182981059645083369476) (lf 95661001654296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11658900734477227950124) (lf 1071979316391034894) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876131) (lf 8707908128071660404772) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 88859811120685952419553314) (lf 783713200071098398) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1062972120223285308) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 7231970450385677025328) (lf 7449960491) (lf 7449960491)) (lf 3490133)) (node (node (lf 8707709976289488486564) (lf 1144026463994478632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 9445579717244617195528) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 8781713156148537688168) (lf 62129856946225) (lf 62129856946225)) (lf 107214866432024)))) (node (node (node (node (lf 1204359) (lf 1144021518340046878) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 1080958476085526572) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080978823360118984) (lf 6936741461720796839950) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107241)) (node (node (lf 1417349) (lf 1080987066810892384) (lf 1417349) (lf 1417349)) (node (lf 64325524299813) (lf 8265069188806141919290) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728715) (lf 6272640672762163413028) (lf 1728715) (lf 1728715)) (lf 8523833403)) (node (node (lf 12550627475) (lf 116553870131224) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 1099000915631702052) (lf 17114325179) (lf 17114325179)) (node (lf 7852564517) (lf 7231970444888118886438) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 10920688686960707141640) (lf 918821193724297246) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5302231115) (lf 7674512142180183867400) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 9445831940813982957616) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 107213926875180) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1008900882853265452) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 8781532962685419290638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445818464107210014896)) (node (node (lf 113811198828687) (lf 954849988058529816) (lf 113811198828687) (lf 113811198828687)) (node (lf 33539064487979) (lf 8855365009061525962828) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 9445498667844487168036) (lf 1843421) (lf 1843421)) (lf 70927023726655)) (node (node (lf 253977) (lf 1080976068271767576) (lf 253977) (lf 253977)) (node (lf 140750240579760) (lf 950373881993625642) (lf 140750240579760) (lf 140750240579760)) (node (lf 7986798631) (lf 8560081977201117233194) (lf 7986798631) (lf 7986798631)) (lf 3227955)) (node (node (lf 8633913991695749628042) (lf 1008901980485435432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480331) (lf 7674593206973476683784) (lf 15906480331) (lf 15906480331)) (node (lf 69826438324271) (lf 7674701321951836094524) (lf 69826438324271) (lf 69826438324271)) (lf 3277173))) (node (node (node (lf 10134560903) (lf 102265520603188) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 8855446057362144362542) (lf 3288719405) (lf 3288719405)) (node (lf 2023635) (lf 6567788569145960087572) (lf 2023635) (lf 2023635)) (lf 68727329169461)) (node (node (lf 663601) (lf 783720896249823256) (lf 663601) (lf 663601)) (node (lf 7010609527555859234970) (lf 1004399483054063624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942040) (lf 7231970443788607258660) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 70927023743073)) (node (node (lf 88253503491431971867082756) (lf 1080950779504033822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1062972119417978928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960348811304) (lf 8707800044979138199594) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3195205)) (node (node (lf 130303739125925) (lf 102262903357480) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 9445525674049088651272) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 9445777904215524180028) (lf 140203773452463) (lf 140203773452463)) (lf 3506559))) (node (node (node (lf 109960357789828) (lf 918841538850160698) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031319406406334308386) (lf 116556554731572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777877) (lf 7010564470111323176980) (lf 1777877) (lf 1777877)) (lf 17249001705)) (node (node (lf 1237015) (lf 918829986595848216) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1153044110086504468) (lf 12685107373) (lf 12685107373)) (node (lf 1892515) (lf 9445831934216913190948) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 127005338427527) (lf 8855220868584682405918) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527527676485861384) (lf 1153024867290570812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 8781496952580097933360) (lf 15906726091) (lf 15906726091)) (lf 3359067)) (node (node (lf 26941189349391) (lf 123153624596520) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223437) (lf 8560226073697495678984) (lf 6510223437) (lf 6510223437)) (lf 70926084202577) (lf 116561319460888))))))
set_option maxRecDepth 524288 in
private def p25099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c38787c117da1c1c75e8e1d9c3a058a75ec6ff175e147c75e8c048e0f055437f8baf0382070c0e88bcb1802023c3834ebd8dfe2ebc747c5171ce139f637f8baf1c3b00dc73247c182aa1bfc5d7814705d2073c4d98c050c9e3874600851b0f82058270ec1550c9e1bfc5d78147087a057c3e0cdfb1c4d10f629586ff175e00c401d803717fa2e7c1a1843d0f8126ce0a3851f053e05820f1cbbf17ae055437f8baf03c60a1c14584f30a02193c6028ec10dfe2ebc28f82b90e4e051c70e8bcb059a2fb414f81610e221c4c3e487c30e6a1d5413789b30bde30040f285ac9c3b1c9c38d81a7034a13a4004817893670ae437f8baf028e398c3dfcbcb059a3a3c5f641e38e4e2efc5eb81550dfe2ebc0a38025002e00b407180ed01d603a45cf803713663af414484f30a02191c32986510c9e301428f82a302ca1c4c38a87c30f621e9438287bf1d863b140de8e7d17da078c60080f70dfe2ebc28f8ae515ce10cc21a8bfd06ba0d7c70e83af17fe18242ce4e7d8dfe2ebc151851f1d8e300435a8e7d0b3d3b1e37f8baf054600dc5728ae701ee10cc21a8bfd07760d7a762c6ff175e00dc0a382a30a3e059438a87b10e0a1c9c38d8bd717963a8c0d381a90a7614f4004808917fe300c0ba8b971d8a3b1c0fb8e6f01ed3b1e37f8baf006e051c151851f02ca1c443e4873503ea3004137860d0d1e301a762cae7141209345fc8307026e2592761c6ff175e07040e181bd17953af637f8baf1d7a3b060e781c31c613af615c86ff175e2e7c01b8147034e2f2c1668bed1c4e0bcc0af49b38dfe2ebc0748b9f006e1c9c38d8bbf17ae051c27384e902ee05e40048059172e26cc15c89c917960b345f68e27039e0594179c7130f861d5417949c9828e070c0d249b38ae21bfc5d780e9173e03ac076802502aa2b9c144864f180a0a8c75e8c011366272475f8bcb0aee300c1268bf9060e04dc4ac4ebd8ae215d475e81bf17953afe0f281bc9d7b15d42b98bcb048a300a75dc01f050d3ae623e846c9d6f194475ac69308d93ace30f856e9d631a246024eaf80da061a756c1510c9e19f4145801f01d6061c755c55108d93aa60268e169d4f054437f8baf17da389c148829f17c630143278dfa9d4b022c060479b8f861e6a751c14b0e361c9c0bc800903513a8639586f901913a7e2bb8c029d3b14042f24e57847a019c72b4e9b841609ba74cc5810b593a5e3278c049d2b14bc2d64e938b0e053c049824503ba06ea748ce8f180904ce09980c09d1f1ad417b4e8d829207e40bb8179055201645fc8241172d3a2e29c85fd0ab53a262c484aa9d0f1f0c3d24e858382392a741c0d3172d39be219843517fa37fe1a187c187960d7a385c3410a3a10d41a843c7829e37fa1ddc3c7077612aa37fc0471cdd1bee37f870a8cc7198c07b86fb0f8139f633183af1cf93a062b985391d0105b60a7816c9d03166c27687a10f8e1e420b6c52902d939be72a814f02da14a42978bff1cde1bbc3224e6f9cd230140b48bed18021ad472a8bd70c1239bc5434e7f8a5e1a360a7816c8cff15240c3806b00da1a3433f846c9cfb10cc21a835f17f907c61a1835e82d3053c02381f102d139ee03381849cf31f2439a4e778302060c00e84f9037d399e0a78e669ceb1a1c60345b5829e16d2146c0e905191bf637e87a89ce71f1c38d4e53829e07047294e718d122ffa737c14f1cce39a46028e3f029e13cc0f88bed052a0a845f18e6d9bf62e7a735c14f009e14d40b64e69829e14cc733c04702d91bd637a871a9ccb04945cf46f98df21c7a718ce311795398e2ba81a69cc316ac72fc57d0afe12aa72ec71b0f8e1cca72dc6f90f36156a383c2cd0e0d1bd637a87970ab5396600980151caf061427c81ba9cab079c71f4e53808e05a2728c6370b59393e08b82e29c9b14cc725416f829e05ba725c14f008e05ba383c58103791bee37d870682d7053c294816a9c931f1c3934e478e3a1f2439e4e45824a2fb2721c4c3088539063e18760851b193c1464e3f808e38ea71ec229036d38ee0a781689c2b053c0278e149c731e9471bc7c30e2538d628d803702cd38ce2c58099037938c61668bec9c5f1be43ca84ec9c5b161c0dd4e2b8e4e1f1c3d045b5850e0a2400b84f302dd16c62d884f10b6903260a58059042205e2063c0c7003a0322713cbaf17da0a745cf4aaf9c4e2abc55983f115712abe20083fb155d38a60aa8113022e0a32713c40707fa0fd455f4e2580aa14ec0bc4e23812616040df4e2191be282407a8a1097632efc5eb81fb17952e860c9818b17612e6e5cd8ba1052e2eda5cdc29b05322e6a70fc11102690fae26883ea9c3b0e241c0846c9c37161c2f34e198b1206ea1cec6a90d4e143208dc11b005d05ee29d817a872f0e7422b83969c2f0d0c21e853106bd385629a816e8ee716142c184aa822b044c08a802e8ac31f3c3b9455f8ac213942af4e138f9e1e121d5c3ab07d9384626883650746102c1f343eb86ca0faa707c6a50da538361d183ce8bd7161c0df45e98bd613e42f442e1836e06ec08b85890b1612aa168c2d1012e06f216fc2e109520b7a705c5390aee1722704c24b0311381e08e81369c0b09ec15a4e03820203d40864e01822204da048cc03180217dc5eb408d811a02442554dff809605ba6fec14b042e0af40d34dfb81d20a2a6fcc14702c5) (q (ReplayFast.packedGroup 6 0x2efa167c2cb0dfe2ebc0a382cf0f861cac4d98bd703162efc12482470f790b3e165800317c61bfc5d787130f2a3af4167822f046e2efc601818f0aee14f45ff8eb1028e0a643248e6d02cd0b3e75e873f0e260b2c37f8baf17ae06645ff800317c61bfc5d781470d12301414c864902ce001401b8283173e0afc72242cb80062f8c37f8baf028e0b2c5df822f047609241238bd71796300c5cb81c30aee1d8c395872f0f861d6438987a902be0a646028e8f0063000c5f186ff175e057c14c8c05052e2e7c0a38163006200ec21e8bfd1802024470b83af0b390b2e1658e6517d90b2e1658bcb00062f8c37f8baf052207241674e6580062f8c37f8baf1cde0b3c330c2971cc90b3e1658bcb0dfe2ebc0af86610e1e2e5c3e3824d059e300a737c2cb17961bfc5d781c306622f5a736c00709d90b2e0018be30dfe2ebc0a9822904862f5c601853d1d1a1c6c3e3870f1cda073c0e88bed18020b2c71e4e6d80062f8c37f8baf02be0a441978bec9c7b16040478ebe9c6b39e43884e3183ea389e29585b2812f025c2554dfd811e38f24d9c2371d3e26ca383c1550e0d26ce37f8baf028e07e411a81a901122e5a0f5c1f9044e07ac5e543bb890a11b20afc6ff175e051c1dd815f1cfa2fb24bbc5010b591efe71a8e64851b055414642cf8aee0b3a3decc03172e1d8e2bb8219011206a23aac2310cc7152473d43bb8dfe2ebc0a383ba8cc3016410881470cc205e427284e902c21d8c17b4661828e1c6c38e87c70f921c3c394816109ce0bda1ddc1611366057c28d8c05087a300218cc0e9050f055414342f98a86179217bc089042206a2167c2130a7a3a8a164c093077507ae37f8baf0392051c6fe81a51806022411c8b96835713a40be413d811e0292076c12f0631000e17c86ff175e0b24600800303aa072c71840038592300437f8baf01da1f04602851f05f20ae409e81470cc607ac5f682f70d6a0b3c1648c01027a198c0ec8bcb0aea03b43e08c0503d62fb435a82f70dfe2ebc28f82f9057205540a38003006e06ac5cf872b1bf61f0c32387bd0cc1198e1648c0101da1f0460286ff175e198c01b8b9f024a2fb417b86b51441198e07687c1180a1bfc5d7866305ee3b1a331c2c918021bfc5d780ed0f82301428f82f90572051c0b387130f861d543df870f0f8e1c9c1648c010dfe2ebc17c82b9027a05540a38e630cc60ccc5fc47639c921c3a164c2f90ec6045c16447c182aa193c1454663842a083c3318b9700ce2efa3b1c0ed0e2b0554329828a85932b94573828505911c163c08762877708ac0dd42c9827a07bc16442f782aa1bfc5d7829f1d2e0a2a17ac5230b550bce739870e859f059c38987c30eaa0bda164c0ed02aa0a2c07bc4f30a0216ca076c2f90dfe2ebc5728ae7004a005c07680f703820bcc5f682cd059e2f2c0e582c918010bce0e082f90dfe2ebc5728ae7039207545e58c0105ba0b260528285877e0f3425540f78dfe03a45cf82f9050a038c15c82c917da389c17a8c0105e6301429586ff175e00dc0a380f685e71bfc5d78037028e147c179816685eb03a437f82c91c4e2fb45cf82f905722ebc0a38e350e261f0c3aa8e9101d21bfc1648e27175e051c5cf8e350e261f0c3aa8bed05f20ae43438c070d660bd2164c6ff175e03a45cf803705f20a14076801f057204f40aa814715ca2b9c75e82cd05920b3c5e58bf90cc61c141518c0507763004731872b0f861c4c0b186890d162ffc756818f177d0eee0f6852b0cd21a2c261844109560eec2bf85b28e0b1bfc5d7814702ce1c3c3e387271cc6069c0d28c010aee02240f68c03172e08e4504466383f2083c0c08bbe85f31f0409e8339067a301c5f681550dfe2ebc14482870c8e193c07180ed01d230145cf8e270a3e1ac401b82f90cc50ef61de84aa81ef19a421980f70e0a1ec438a8ebd02cd1f0609e81550dfe2ebc33f8bcb03921f0233fc67f0f830ce45f6467f8dfe2ebc0ea8c01011e160433f435f80b205f217cc02d002e00945728ae7086610d45fe835f05f22f2a1afc1d90cfe38cc278858906be0f2425542f9886a2ff437f8baf028e147c01b81670e261f0c3aa87a50f8214b460086b505f11f0621a8bfd086600b400b86ff175e147c1af8e6f075e300435a859f8aea167a33fc1d9037908262f88e8083c70d0421a834e827b2f5c37f8baf027a062c5df815503322ffc2a4818700d601b400f8ae515ce3adc145413d97ae05540f18ebb057204f45e5867f030e1bfc5d784fb0a9a15246018bff0a2e082233fc2b900ce06245cb864f0f82301209ecbd703c63aec09e81f902aa1bfc5d78ae515ce08fc1668c0317da073c76085fd0c022ffc33f8c06827b055409e8189030108260aa86ff175e051c0e182010aee069c39587c30e26058c01b8e6c8313055400f828a827b0ae40aa8ae709f6193c0c48c0500d6019c5cb87c117960b3416a82db1d4e2fe409e8209025e25da3e0c6ff175e147c0a381ff038602240d2872b0f861c4c3e081611d8f2fb41518e649d8b055427c85010312007c1474ebb82aa3b1c75d8ec49d8f055427d82889d8b078c0aa81869bfb15dc6fe4ec383c206f2760c7c117631c4473c826e8e0f0074012818909f60a3a0f1cbd702aa2efc0f181f9040a2ec41038203172e300c5fc80930b0e0b540df41e397ae1bfc5d7814703c6) (ReplayFast.packedGroup 6 0x134c1928e008f171a8c350850c8eeb10bc35086548eaf08646bf46d789a61a9419586d6888710ac221443f86a610fa3a7c5230b591d06215843e8e7f1e343c540918af6187c048432d89a60cb42ec86d4810f041c1b4846c810b0214009808684ff159c13f473d8a86148c759473b8bba177c28645258a4a19a2396c5cb0ba21432394c5bb0d891c9e16889b1028a2322390c75b0e9d0b46267848305a11c7e2c081ba8e371f5c3ea47138ada1912386c11d09aa381c171810505151c26343833e8cff132c33683150d850b3e267847f09760b3a330c3051b61154625f84de8a270d941cd44eb8f9e1f32273c7750d721f143e8443d84f60a9a168c4bf059f1bc426f42cb8f9a1f3c3ec42838d4a19c426986e9063e1b42140ce130f9909fe33884d30ac6143435185cb0d9d09f621586670ee614320f6c78d0e1907ae34b86b882c700ec0b141ab89820d4c22041a7811e08fc716417b8b0e17920afc5130ab503963e0864f005a1432018c1510aa23aba006c6731d55002e28284f900c20612002c00317c61bfc5d7814715ca2b9c0028bd70062002c0e081c303a2073c5e58c0117da054c2c08e3d05a20b4c1428125173e00dc14b80e5001a057c0b2870f0f8e1cec14186491c4e30120afcae715ca00145eb86ff175e002c0e88c0103862f2c0e78bed0382054c2c082d11c7a0b4c142850f0b6500360028bd70dfe2ebc00581d1180206645ff81c115ce2b940e18bcb039e2fb40a9858105a238f416982850a4616ca005c031000a2f5c0fc800317c61bfc5d7814702f6002c5df81ab17fe06640af870f0f8e1c9c39d81a7050600344e481ea834f05ec0028bd70dfe2ebc0d58bff0332057c38887c90e6a1c3c3e3872700162efc01881f9028e13ac0d38bcb047e300c2fe826e83d72f2c11e8e82835b1e3438441ab82f6002c5df8549000a2f5c0a8818700ce3a0a0bdc00317c61bfc5d782910cc22fb2005c00517ae1bfc5d7818b00062f8c1658bf9055200c40fc814702be1c3c3e3871b0e7605d4005827c81db139427385c68123148c2d7403185962fe40018be305822f2c018823f02a60aec5f682b9000a2f5c0fc86ff175e38f4600809103a203b438887c90e6a09bc5eb86ff175e054c71e8c0103a202440f0817b143e0cec32040ed800a2f5c37f8baf05962fe40018be305822f2c0a982b91c7a30040e882bb17da051c07687bf02f72f5c37f8baf03322ffc0018be305323ac2076c00517ae1bfc5d782cb17f2000c5f182c11796054c15c8e3d1802074428d82bb17da051c70e403185962fe40018be305822f2c0a982bb17da0ae40028bd703f21bfc5d78147177e0aa40c580ed172e0914601853d02ee1c6c3e387a10e1e38f40078c010ae2146c0e8803081db00140018be305962fe415d8bed05822f2c15c80a704ae01b62c3800f82a6023c761400585962fe40fc800317c61bfc5d7814701da301414c851f0c92003c15c82c11796054c1158227045a2e5c5df8c0300b20aa429e817d0e361c743e387c90e1e1cf414080050cfe059a007c00317c603b460286490dfe2ebc28f829903f2051c5728ae703d62f2c0d58bbf02a208cc118817b18062e5c04481ad0e561f0c39f87950506003c27685370a72061c5ff806d00d61a0c75a41ab83d62f2c0018be301da301432486ff175e0a641658bf903f2051c154827f0e821ec4390872d03562e5c11c8c030aee14f416741ab811201640d581ac83d7000c5f180ed180a192437f8baf05320b2c5fc81f9028e08ac113822d172e2efc60182a900b214f413f8e4702f906960ed8e9881db1bfc5d781a51d1e03b20d2c2cb17f207e40018be30dfe2ebc0a3857109d205ec5df82a903da300c116823903d62f2c5cb8c0105820164044852b0c4a05f438e87c90e5206941afc1c10b5907b62b885770ae62f2c60081db0a5609d42d6417b844e08cc74f8bca81db03b40bd8c0304662efc29d8e7082f714e473840ed81da30040f5817b180507ae1658bf903f2000c5f186ff175e051c116823304722f2c5df8b9703da0aa402c872b0df205f20bdc0ed18020b2c5fc81f900062f8c37f8baf028e07ac3e4872903da2f2c1158227172e2efc02c82a902fa1c7c3e187af02f507b60a382c10396398a0f5c0ed18020b2c5fc81f90f5a05ee3438c070d7e17cc2e340ed85962fe40fc800317c61bfc5d78147087a14ac0768bff03d62fb40f6817b17960b041af8bbf046608c46018b97011206b439487c90f5a39d431bc6bf0bf2171a1afc2cb17f2000c5f180ed17fe10f40f58bed03f21bfc5d781470552063c0bb871b0f8e1c3c330816482f70b2c5fc81f900062f8c37f8baf028e08ac113822d0b022e5c5df8c030b5a0164154818f0bde18dc0bd8c0706631c7c35f87c30f5e171a0f5c2cb17f2000c5f186ff175e051c14881eb03922f2c1158227172e2efc02c82a9031e05ec179816481db10f41658bf903f2000c5f186ff175e051c1988bed057607ac0e48bcb0456089c5cb8bbf00b20aa40be871f0f861d5c07641eb80062f8c37f8baf05220b2c5fc82bb03f2051c0b3870f0f8e1c6c39381a703d62f2c5df822b05520d7c5cb433183da18cc29585ad0afa16c45728ae702460a12167c17d001206b2165c6ff175e0b2c5e582cf03862f5c0e4833117d90b2e16586ff175e08a411d8bd70316))) (q (ReplayFast.packedGroup 6 0xbf40954745860a068c6ae42a7884e1d141534efb8b2e1aea21ec74508793be622d8bc2932f265c4988141154d3bde0e181d1039e355277ac1c9039635f2731c0131cc53bce025898b8a6605ba4bccef312f20c5c186898a92f325e41878a469de72664184831512f53bc62dd8dec93330c44182831313313bbe4a7813f1351013602681f08a8f104432145458a8e15142364983895e109a487c983027e243a776c94b027e2692775c953028226b2774c14b0386058a769c1c9039e35123dfced31dd21efc6d44ee9852a0a646754ed399fe3b4c6f44ee7828a24623eac7d5098d3b96490813f13193b8e4c9813f12591c8639087789dc3261476fc13f12253b7648b813f13113b6e39f84c69db3194436a4ed78c9e1b5276ac2e31bf60b7a270c41309c11c7e0f2871e9da70a446dd4ed1835e0b923f0c04501f91d6e39087e08e8b1d6c3a244198832138221ec2ed08793b3e07a8c849d9b1c6c70e4ecb8dfa1672764c5d909011f563ea87829d8f005403f4ec384ca16ec30d4ec1812600ba3c9c0930f253afe1f38e1a9d2b160474a4ebd811e06ea75dc0611c853ade1458025002e029275ac34709553ace2eb83e49d63197c35c4eaf864617842404ead8a861e2a362c30d0d893aae3c586ce9d4f14ac751c57b0a191ae634d86b89d3f08cc2f34e99898a12aa74bce9711da11e451b4e9788ea11c447747658eca1c62748c52d06b53a3e25f8bc2891b1a6c246435986ca0f9205cc04906b102ce05980b9005d10e603384389c1b10347064e8d8ce21b3a743c66d09953a0e3b887889d030d942104e7d8e361dbc34b85b90d8211341ec4e7b8202043273cc04906b538b632986d48d6f38b435b4e778116029273ac46b026d39c625b80f50cbe109a72cc04300fd395e02e807e9c4b0cac70bc6a50da11b162dd86c49c131a5c3604487890e1b022e6c08d01490ea61d485cd07c9380e35482c887c31dcc1f083ac9bfb14ac2d64ba1820a00ba265c69709951f5e2c886188f9f1dfc2ad47c9820a03ba3e3c52706b51f0e1cf83d48d8f16ec18986c68e531a5c39447bb86ca0e4a3dcc06308d90d5e1ab87408f6714ac296869508ce0e4a13ec66504f90b860a982e08f5719b470b427f8dca09fa072c15501c918de29c86368f4711d470141638a42058a043c4d5010d1e7e0a98e768f27054c72b479183b237f217bc14905ed1b260c88ba08d87065471244db82a639620bac14902e910e60a88e0882f305240bc417d829205f20bbc14902ed06a60a581a8869b0d041a6434f86820d3a1a8c34106a105860a3816082cf051c0b34427884e10e221bc427086d131e26384da8997132c3614131899a04c2362c4cb0d891b0626586c08993132c36443d989920f621eac4c907a90f5e26483d682cb051c0b240118f86004237bc7c90ded1d7e3e4875e8e231f2438847818f921e8a392c7b90e49192e3e7864a8ed71f3c3b547438f9e1d0a246c7d709191d663ac87b28eff1d643cf47658eb21d92380c7810e0113b63e384ec8efb1f1c3d5464b8f76192a276c79109d91bde3c984ec891b1dfc24644518efa1142008c6f7002126ce26389b29cdf0b540dc8501036e00941474e238c9e03ac145443f88fa130421f46c789961b1a385c0390e15198e0a886628ec7052c3b142c982a60b2270fc1511cf5069e0a981a69c33135470f4e0f82a6388a6fdc1531c312f8e2698e0e875713441d545eb82a617aa1aec34306b91956217865481df10c4077418782a2061a0dbc153036d138626784e0830b05440c2418382a2060a0c0c151030111162158444888310ac22043ad868e0eb21acc34306b10d6e1a1835a87cf13441f344e3899e138a0dfc153037d06e60a981b8837b054c0de41bb82a606ea1f4c4d107d10f9626883e487db13441f646cf89a61b3a369c4d30da5000e0018be2851f0554147428b82aa0a2a144c15505111b560aa8dfa8277135409d413589aa04d209bc4d5026d1b4626986d08903134c36a4415890210523bac6750ee938f60a98e3c8eab05443aa4e3382a638ca26fc4bf099e120426f4e6d8db21542732c4cf0906137a700c4d51c01398e00f80fc9c8f15b434a4e45823a0c9c09cc4d50271390e01e807c8f1b13441b2846c8ddb0e0c2364415899e105220dc4cf090a1bb420d47619d0e1d823b6c7d30f1a1db2716c75b0fa51f16294856e89bb05cc695441b8836138a20ac4bd082a13723b4c7c50ed11f563eb84cb0faa1b0a713c27b1ad5387634f84cb061219b43614bc3899e137a3bbc36306f91d6e3c687768e071d6c3814bb598122ed40c78bc28edf1f5c3b7471f82a61c7a70bc31317fd384e38d87b49c0f1a543ba827e856f112c22482b6887f10ac21f41ab885606aa3dbc7b90f6d301e33985630d29301668d8d3105323292601c4d51c0d2ffe0b982b68e631ee439846b985da1ae25fec495092e0b8a5fcc3df018d2f5e16387470ea31f3c3a84bcb884e0d2c21b467f8d2e19fa5dfc03d01492ebe2ee8ae6973f022c017477b8fae1dec2284ae78cea19dc2864ae58856390a3b8c7b90ee1272626a832b1c0d1ca626583170e5126ce23b840309b526c621784aa919315242b747d1816600ba2a8c4cf090615423e6c4d5063a381a3dfc29f19b51ef615a87498f8a1d223d8c6730cde14323d4c4d3064a1b4425481368f2b) (q (ReplayFast.packedGroup 6 0x1aac2554bd99bde362c2fb8df0978317941f6485b828604fc40045bd8b7a16e442d4ba5981234d40c68cf88d932e945ec86c9194e065c5e042d785ae12aa7d9c71f067d3eb67ac81f69a230d1c1a28eb297b32e945ec8cc9031a3442767cfad1d9d3ec640e8141100d110623f84409f5f10b40168345004604242364fad8dc214347d1c145100d3b3e2868ecf10d13d862d682ef0b263552767cfad0a1a3e8c19c802d051e2214199801b0d1a1b641a18023030e20bc43c827b1ec222b433888a91d9e1b44176847f092a34646688741031e1a246d14fa385063e8a7d6c50d003600b4011828b10d21a34417818710f23eb442c817304c6342c650827b02b20a44442884705f634327d6c8690db20d0c45486db115a19c41418323110a1b4419f827b092a3b3c7d5c47f024a1102767c8a9100221a400d802d113a19a407e865f1d9d3e9618d833e98bf31c4627818b18bd3e8e4568f618db622a26ffc13f102d2cde3728e8c8faf3d7c2d5857d0d9d1eee23884c68d6f12dc35b8426891710043eb432988221eea162c3291c2d0b0e162848b05852cc613585930c312c2604985871ec12c165848b31166e073c5824b31838a3e92584cb5916120724598471f811e1c7c18d8e3c96cb25d44798141147d2d7e009801d01492c6e7d18b1b039e07545af4b1b9612074c58d4a8f809214b46ff499196462e040e78b648bab17542e7850c93030514463484189a2133c420497989a613544bc8981132226641858a8e94b702b452d4b8384322e0a5a5c6bf1695264626984d5130226644bc899097172e2c5c081d516452d1e047871e8cab195428646c38d862cdc0e58b768d8707240ea8b46829305243614adf95c62c440c68b2a95b72b6c56f4fa989f206ea7d3c153037a140c0174fa583862c427d1cb7716b207445884fa1811e06da7cfc54903053e762948b17808205ba574c77d0f2d2b6e56d8ae9032e2c5a56dc19915b53e6e2a681869f330e3c0404f979e8a3b925adc4fd02fe00ba56fcb0915be066c5ad4f958a92061a7c9c06100ba094a7c8c54900c2061a7c7c57503512b6e0ce8ada9c5738ac3b14f8d8a9a060a7c5c06703013e2653386dd0db6297a7bbc5730b39260626984d512f226047bb8a4a9f0f0f4c7054b4b825e2602596cb1116b2062c5954b2780c20612580c06103012bde2a4818492c3258457b8b0103322cb257bc19303162c5a4b0cb0916b6063c593495b92b6258418889da92b70c5c189895a95df2bdc577822116952bde10b821515ed3e161798f789f0701547b94f818a9a06127bfc57703513df62fe8f7b8a7215727bcc059043e3dca7bbc30714a1114632584509eeb150c26884d30af6187c2f14f738a7a05e24bcc4d309aa25e27b8c08b01853dbe04985ea9edb05e42ae8f6b8efe1c8a458c05d0185113e159895d028a22c2159c143027e235a158c2b3089e0ac27b4c48501053d9e049823d03753d960198df89ec738e42ce4f61848a06ea272c4e509d216727afc57b0b550dae2e9836b07c93d761c5852700860d72741c5230a561a5223bc4770966131a104c51104111b1634f86c48ee30fdc2dc84470d82112422684c71d060f52223c7dd0fbe1dc439f83d5088e131a7adc47708061f527acc08f037d3d1e021852707160d6a775ceeb15a93d160a188b89a9308b40dd4d3f905e05143f44d378f6e1e22681c15302a205547a28d491a06080c69b4ba59a7e06640c9819d174934fe69f819b031e2eea69fcf47175132e665c8d5319c6070c6bd4cb99a7e07140e78cb89a7f33240e48d3e9eaf161c75e4f558bae10743224f5386e20d32696c30502e634b27a8c18f0326330a7a7c1730e4d3c4646c814112bd21061e28420907b20f44208ced03a63372420c1cf03a2370a41eccc51b0a07546ba4839907220f413d88409dc73b8c0a28f10997b32f467d81c71999327614c8c9c9e9b290c0d18a6e9e97161c0dc4f49838e327a7a3c195194136e66b98cdb03a236e2658ccb11e8e35bc0e18cd69e8f071c0e58cc09963352c69b81d119613d167a281fd041e342a7a2cd6d03f6346a7a1c52f1c9510e62a68438897712ec23d8bc29e830ffc204893e9c07047417182df1c0604e279fc0bb016a00ba79ec41d1e7719141ef863e9e73012c027844094ef130c3a04a1b94ee164c2c88a1a94ef29dc2ca8a209e6f05540a982df10bd2e7e08c8e01022203ec0838b9f02713cd609d84a708d20fb2328c2890ca6194436847d182323c947008111027203ec08387d09e67125424b82e4835711f40d54f318dd63cbe192833e9e5b011402484409e570bbc5414f29978e042c6324e2d85ca38b416f411b823204ec09c810702353c9e57384809e4b130c70081190222116c08381390882022c024802e9cff011c73f4f2381160312790c78b175f1b445d786d29e3f0bf419f4f1d8efe1c6278dc111098a04aa78cc69f0fa93c5e18e811d05c53c5608e81389e27116c2348398996b074465a4f11828622ea08cc119020a04da787c09f005d3c363b2834c8f9304643e44f0b820a1f32633c1c318cd3c26492827b12613c1e1ef84209e0b0a2c171411f823e0a2a5d0c10717413c0e22c845b0f5139d624b8495064a39d425ec3250da1106625e84189e031a6c2c886ba9dff02fc09c4efd84f60c1c1768da08227044c0954d5d822e) (ReplayFast.packedGroup 6 0x1b2c12685e8990b08f4331435d8a4e0d7263ec3b306ee0d32627c45b00d700c40c3806b08d90a867c28164853b0a8414e8c7d053e0a4464242a1989e0a84674829b19a10a8614982a119b1313e6278c51052a316263ec29d18fa0a64648429d85460a7414b8da6a0db007400a807ca0d717dc7bb50698bea3dda645d069006e00ec645506998a200e466f50678a3e0a8c01b8164a0cb1c8c397800982f200240d444e18de6138277fc3211dfd418e38d86c4a0c30174791459f8396167a82fc18d032e345a6b1d0531ac6109282ed05d20be316c1498cdaa0bf0a741488c86a0bb33ac64982971b51416e5fb83791ba141661b38398a0af00a400d80a4a0ab009c00c80a48a6314c473c5053890a120c212505180761c443af81630b2a0d32827c01f004a0312826cde30306152456d504b9cd61a342948398a093024c0df504784c6343a822c1731a651f4e3e9873f0f21410e020816ca08305cc4e641b7812606da81fc64f051140f60878103060e04c21aac4c506a940ee288853b06f6181c2ae50398a2a052481bc34d206b1d7c38e50258a421c443af902502c940ce2c481bc95730fe455c50318286206275ac4d502223ad2817c2eb04f6056466843d78ede1c6c1eb502d822239dc09a422582e60892271c48309c50db61f283e906da0302815c4410cd140a602c820502f13f6e0888138837316240dc4d2f8c9a3f6c3344b9f885610bc33443d982220c7478582fd1aba2e7c3f043d787b20f5c22684869a2b0c4c0b98d2e8d9f1a943674c5d853a0a7c1488c5d1a2a3b5c6855027802e004c14584fb030d409607a834e8bd70de41a642d585aa17aa811c4830dce2f0a810c58b03753c0624186e71d1d02f605e8f008acb15ac2b2878a9ff3008401380c09faf12cc3708ff886af199c23f8356812b129c04a47b3890a1eca4c1c47113053b162c58fd68e0f08ec16a87071d8a06fa7adc6df1eb51c36801870c957310242028ab8964719c43748b22a03f02140025015a02a255280ec5a50c890fce2ab83f2a03714ac33446bb8d2e1aea80cc431085e0a2a544c68308d92a1e5438a8b0dc22a22543c6df0dba2a1a80bd01512a61b844aa50158dbe404e36e8950a023384411c83a89e030e8c780500f804600a41a280c107cd3ad62168eb483d712cc0f5500d87460fa2140c2810d753fe634d85931ff112361d1848ca0170f141df83e4a0131d7c3cc49b180ea00121d4c3a308160d621b5c4d106d626c21aac40d07460dac2688365075226c42d283551c1926c6286839d13613ace1d1840d1d650f861f086d0a00f00cc28d81649a6f1d64391404b809638ea30dcd370c3540160c88f82a00705540a982dea003012c7db4fff892a1b425ffc10306222ffa7fec52d0a561d027fdc4f90b593fe617786ba884f12dc2134ff780ba00ba7fac3c101713fce03380c09fe31d6438c4fef83ba04f27f6c58b07593fae29685230725109e07a84269fd3070c6754e7d897239f27f3c36f0aa5003600681869813141c281834718112f0627e83450a060d1c5e0404d89de01327f2c01301493f8e0ed85b09fc3079c33b4b6780ba0302591c3231d912bfe5918aff052e2d9a7efc04b0d193f761328a629fb713c427986aa9bff37fc4004de38302060c035800c9b33378c6cc81cf19f53f6609084aa9faf02640df4fd5839e33f27e9c58103790c5e18b831514913f4618085b09f9f3f3c187830715353f3e554831515191f1e09f894c870b0e143e34fcd8daa0b9a7e5c05d00f93f267998d5c9f8f076409e4fc584ca240a7e1c1ef0b613f0622a84aa9f7f134c719808f09561a8c0de4fbd8a5614b422244cd92260bb449643ab899a0eaa7ddc58103713ee6297816e9f6f14cc3464fb59f6a0c3c18b8a4c9f6b2aa41858a629eab35646a281cf197d3c061b683ec9df7130c2554ef98cee33aa77ac1af04a13b6e18f8be29da3124c253812a9cfb1a6c73e45a38b46143275ccf550c7d3a060a288be9cfb0bbc77d4e7191c605044b34df184ea0cfa6f7c31f1c2d36d62cb83b4891b10442464d65828a2542073c1111c0204e404580e69ac70e6474083969a971a5c3ea4d4980c202026a1c3e907da0d9421249e980ea27a269ac2ef1b8503ee0098015018103e607c80fb005d1f863f0812a9843332c3948d4085ff045c17f8ed0982b30d460a81c918410aee15d8d5b1b5a0afc6e142bb9a6a355415d8d4a9a6b0b0415e8da499f30d14216846c997b32f4655ccab03a2070c6b24cab9b32072c6a147bb8f76061a653c39b072a149c0f84bb580ba2d6e01e80808ea3358c6da82bf1bb10b1e3ec8751058d12362ed83588757043c24640b7816e0eaa40dc81b103a00ba30cce130c310c9e1938c02915f04e409d84971df1039e08380e7005d1dc636f8770912312e4780488f8db639f204ac49301291ece29187b28f7705445ad46c78cda1b1a394c1c31de9192e36d8728885310a43254791895e1eea369c5871a9119de0208e3a8ceb11d47384163828e058a30ec1530f210fce4d984030f121edc30e43e18cee19d43c5872d0da50f562158eb886c70fcc1b183d4812b02541f0484d88f211d444e4843908621344488595115d109e32f842689cf3b6c3e9442789ce109a424c47f14ed210e42185910b2e2122421c88f0b26210a5d2cba5176a06540cd8caa9813)))) (q (q (ReplayFast.packedGroup 6 0x11fc78189650cbe1214237814101fe01e44b5410d88fe12142378d1b0e4e1b645098a1711be283c50880791412197c07f40e581ca346c33887270db220e40868837142620d450b8a1514160a0c46f8a0d1412121c13e84bd0282258a13ec5d11412237c41a88370ce2134c24a84a90d4209fc34a865704fa2844710843c890f0bb413d82831d1a11147c284870d420cbc1998e4d051216d47a88da29073134c7c68de30f531284746410d9a3619c436c8def021a346c393832f064a1ea45148a3f145e28740b985b48f5339c439381730f5223940a089688f5325d42da86cd8f5223822dac27b05da346414483190b6a193c6308ca3054634a2086c0e51a361c9c36c84451c2e3d2c70b8651021a28745148983145d043670b810d057f0514472410d9c2e19440868839057e1b3450c82ed1a3236841078d46857f0afc41dc14511c50afe0b983051a0e0afc68e48399c2e194433886d10d42111419c884b107220fc0b9827b060a20ec50f8d0f04fe1cb47038d2d0a660664652483f9c2e194433886d10d4212a424a844509a620fa425ce170ca219c436886a10952125422284d31a061b3441fc92311c6286441f85d104fe1cb4703847904fa14cc32b8a270d9201bc07f46cd82e64272086ca2b13062882072cd1b09a61c9c1418d0b04c642ac07284a10d4206e414486cd0d16378c42588f3067204343708a2b1466260e0b9909e91e7342c68d80e50d4217bc14181b909a61284366868b1bc609e4856484b865e0ccc85646cd9a360a0c07286a1051206e425090ab1a16134c36c86cd088a0cbc19990ad1bc6060423f80131cc638ec14e46cd8eea346c14180e50d420a2435184952156342c33887270db23e34366884b0d2a150c76785290a4e1d0447986e1145628cc0b98305180923ce5148a37147e28bc0b9865f060a34c2425cd1b05060a24855872704c61b64781884b1452043451f8a2f12e60ce477e484b8dc225d23bac8450dc2212a072cd0b0bde346c14186710e4e1b6474686d11f1a3d2c1978333215a13cc27d842f0a02392c2f3877501ca0a1c00f801701d623cc7b486930d9123ce34a878d0add1dd685684f31c9642ac39382631a360a0c3ba86570d1219943648e9700de23cc5148983145d23ce68d86d90dc223cc07f8a3aa15b42ac39382631a360a0c144810d0dc228ac519898382e6260a855ca1d0dc22882685ca130dc2285a4c1cd011a1a0afc6854971886210ac25187e092cb05044b847a982822592086c283051228bc514827b02e6342a07fc0f50ce205044c187790df61e8c08680ff0f52259a853c03f01f9346e36c85511a3623d436e90a5828a23ca47ac14511e9346e36c8a291482346c18183130612284c5178a3f0db628f413a8f1e9a3728fc52090a512e61b6436d8a3d1a36429c854c2fd2135429e51488ef020228743938a130f561d1c2b08675146e211c42284c307b1346e26a8a2911de0404520866d143a211c4228727145e09ec17682b50e8e158433a8a37085611fc3e88a131bc605cc1308d1b065e0ccc6864d1b82320a1c68d47d186421f42852c13f11dd428e0878bd797ae0ac22a7c1831f1a153c240413b827604e423584a9097942860c18f8b030213f4009811aa13f09ec84ec3051a35426e13a8fa4a05b04448169099808a04aa84bc4190b6525d64ba814111e5425607a843d887a19d2849c5230c3e16b2848c57b0c4a37f21c2c3c10709423e2938e78a11b08cc7c043bd80920ef42e6508b8efa1722844c03d1f95078e1d480a4807300e40f14f6d80be01f279cc18f0a7601647b64e9187160212380c38700fd01ee3cc879d204a1c0403d498b8a761bd2021c0431d21157e34a866f051510ee804855e878f0f1c4c58669205610ec79c508784623fca842c521069e1d963b28162a107100453a5081974211b26dac39f1b693a8675087909c0f19c470344cb8dba21c2243c6710dca3e1434a419f82e6067a15bc4cb07fe1f6c3ea8749056d0d8e24383629c2f19c470b4e259e3a157a2c2c6711c490eb62c283ac952f039c792492392460b440a28a96a04734e419b8d58873712141cd4fff87be17a2623c6711ffe408a620c9bf028a232a61fcc3f061a0c4c4e94c3f938a27844edc30513b530f636f86db13fd17ae10e86bf1389151628a85ea89d30474352832b05c9002629e857704260022231ce731c92032427482f68707118c22b846908ba15141c1856e8deb1bd40bc4b9987ea2e643168c3d18812e666238c3f06f22e6261ecb9706f230f21a9c4c106a60f3a83fcde71ab2084c6955019a0321b5432984aa844b0984112507d80ce08f40c040979c66160404b81bc9ff7008401380c4931f261c4ca827b131d291e2778ffa8ee70b0410782a9148d0f6e3b983db0759284e1688a12a0f71bc47324729a0f63bdc3948d38a0f7330c67281c7196541e66f18d2aa0ef1b6c5305075863a0a22839c03f1f9541c6166828ea0df081c2e447c38b720fec34b848b0f6a11363b7871b0f8611343604a398b2e164451c40e7808a039a6f8c3211be1106637984189f7b413c3f042c784f60b1c70e4b85970a378c6994d89865e0cec19c8d889f0b09fc3508b369d430f5c3c14da79bca33ac0e58d5899b316942864c9183760c6c0de447d9d420bda222c6710901110e7de844508860f2c23e8e788d97) (q (ReplayFast.packedGroup 6 0x47409c80c50506140c27e85e304720e7a1ebc31d023a04e40538283115a111c42383d70893228417e884c87af140c283850b09fa13d41fd8ecf07ae1ed459888a8888f13f40118271030e3bd21cfc6ef1e3d09563fe82a7025a00a401187fb018616f412a87ff050616dc09683f90286204440e881f0dba1a5c1cf42559f6209540a1880f103e09ce33886e50d9d09560a186970dba0fe4408880f073e170c405905704e609521cfc4b1073e111c22686c10f0611242634255835e0c6c12a45bd89ae10840118029018604b41fc82a70a0613f440182830bc616f405688111032207c3b8881c8b7b13d428185ab07f2310c6228843206216f42fb8271184d200e27a85030b5621fc445880f110e02b42c88c428ff71ff47d1881310ca04b40a288030ff61dc4141880890d312141cc4865902600a4011831d05fa3c5442680c490ab13f401181868ee312c41cf86970ee11ff6409812d0052008c1fc8143028a1f943fe80a3063a0bf440388090fda3c5436e80a7018a213440185b9111e1ed4598484d8dde37c21b1c66d06c520ae2dc866d0d81204e15381450fed1ffe0a1880e86c716e41b147778aae1dda162c67105891ff635284d3068e10b408b8e988ff3068c0b9825d1a0112b60a2881687eb354469e81cf196d0ae66ac8d83038e3792153c12d07ea0fe415382d105720d0c00d8503005213f401184ad00fe1ff43fc87e900ee00140df80c5030a1fbc0578261172e2e3c5c68b910846084c31d8b988ffb05141fa44ad854e04b41fa83f90ce2134c168834300360d14011848519f212b403e8399072a1084344843f028a140c283850b09fa13d440388030fe61ffc76786f287eb0a9c33882d10572006c2818507005a142c1a284fd09ea008c40086e91bfe0c9425e828f07ea121448084ad11423b3c03e887909fa008c417818700e62f145fd82a917cd12b6242834300360d142b68f6d07310fd616882a7025a37fc19288791002006c014802300fe22341fa8075000a031442c80af060a2e52002cb230009092e12580c4854f04b416887fd0572140c28388130d5620ac43482a7095a3ad46ff42a785a220046ff82ed1d6a130c43c889d109a09ec32f80f5054d20ae1fc86dd10b605143f987e50de63ad426187fe90270b447d188a88ffb20240a288ac8ef30fe437946fb8dd21112196c07317ed00162118004859f19c4372832c825b21d4432812d1126006c283802d09fa13d401187fd01fa03d423a88990cd2197c33a87790df620ac0c3868d1cf6318c0c68c58825b00b4283828b059e22541a1812d110224243fe88490282204c18e82df0e120764701412d859e22544328899025a226c36e88750612260c3fe412d805a141c15c828f10ca22641768909059e225423f85030a1613f427a84d30dd219c467c887504f636a40968ecf1026225c19289071b420c1442a412d805a008c096810892130d0c2618faa920f1b74591889a9203128424d846c91ff15cc28d859b1c723d9247ec5811ecd23e617e82de8b47169c2d147d58462387a3e9c7590e5d1ae60eb8b16854b0c8447e82a509c3051447b42a589c223f4152831d06420c9418186b91246293c53386dd1306241235cc8fd06421ae447c46f389661f4c75846b986060c94190831d09c223f447f86e10966242447d869f1d0e19b417684090fb23d6c3ea84eb08e21ae444889010cae1bca47fc14511fb138416882a5063a0c841928303149229345318a5f0db6290c4c189028de723fc21f88fc89c30b44190890714c10a9615286f3097e1382379c111054a1bcc50b813508b63a3a513c16d14433edc34a4a1f97a228660698b92942f0c8482782a50de60cbc25d84bf0fc11d0e0458fe51e450a9615287430642241e0a289068e870c741908743142e1b74377832f063a0c8418188f91d0e05143ec84eb143207ac32b88f704f6197c6d489010632259250cc2ed11ed23e60a288f8942f0c84192814512111d0e0a288fa854b0c84481831d064229345248a4304f60c94531866d06660c0c26a896b0e8e1d340888743035a0cbc4df80730f462974215847f098629846f1812b05da03c418c82a51ad6062c68c4a159b06064c6954a11975a06446514a0f9daa06ec280828a87ef0fdc2dc8ea0941b0c244c1c66d13063872504c4ab077217324c1c75b12d525d685282d1147d25ae0808e0492cb11fc5724963817e3912479c2f31ec9212e11581b6907f0e3c21248378ce619bc3228ea70c8520d608087aa8eeb0c4c1848a0c8d9b050c2dac145116515a671c81628a8b00d42a244878ad2407221ec65f212909f609f8972821b19c42228ead0da101e67368079214a28fa03ccd1b0db219c403c83230da21a8425484a1088a17742ef82c50ca22c8c0868e6d04fa1dd48558ecf0dc213d44778a2904f610f44b98efd060e0ce46b6860d0c2636b48498daa887b1c9c136872700e6177c19184d30fa21e5408c8139146e313c11c80b301ea2f3c01f804118bd09f651e814511e104367368d1b0ce21b6403c82c5145e28cc3708b23146103fe6868c23042234e203ccd1b1e0201e2072c4a9026d01e668d87270db203940868f0301fe01e45b240ff8d9a287203ccf03050601e447288e311661a6c182827b05da05cc8514079850611fc03c8a29145e28dc0b9830504f619d439082b080f3) (ReplayFast.packedGroup 6 0x1cec7934add9f1630e2545c30512f929fe29d847c94cf371c5338da894e305440a982508e5b1a84351872d1e4d28fe13d8a3e94cf0b046ac4a3f860a05cc5eb4a2ba00228aa49ac935177928ce1a280ad112a175c1f642818502131a330c27b0cc1156e28885730ab62ba42e346f580b214ec10286f4926b24d46914a31887234aa515ce6b0a6640aa50bc2110432349a4c1cbd1032a35ea49ac19b1945202e11e81b68fab271418a89568d972c3c0cc8b708a6f064c519451f87be18ac3654247848e3e2a272c54d0492061222ec2011efd10c638287a70f3a13942ae42938a3e2c0c0b4829285cf40242ae429389461284217843105260a2c1734293885e10c41478b3308ba2cbc5188b350a3e2c0c73f8293168a2cd428f8b030856202c29b8e6b169a2bf459e86b514fd117628f8b0303ce1172149c51f16060a4c14a8afd20022d3222ec51f160639345a6845d0a3e012c581445d8a3e2c0c22e816b1685117657e851f1606385459e843508ba114c3ea855507322b7459e83790856042c49a47d58a3e2c0c33b851f03ce2c0a29bc041085610c407e451f885610c429b851f214e2bf228fca2b15da147c0698b2e8a3f14dc4c1851f164a09c4580451f94562bb401b87d51686063c29d80590a3e1c3c7398a1702f128ce29d9028945728ac7e58536945700f429b4a1784360ccc59c49cb8a2e063c29d855c8fab14dc4c181c108563d7459e803b0a42272c57e8689169a0a8c0b387170e0a1f5401c49cb939614da3eac371010914de5158b2f0a6e2a2c56e80330946128422f87d50eaa0ccc5928b39031a147c3878e7314e20cf419c86d105ca30fc62047d595da033456e453795ba2d0c50b8b4315ba00cc0cd851f0e321dfc28b8a2b165e260c29b8b3f14662d2429c855d0be228fa29bcadd0066066c28f87190efe145c5158b2f1306034457681ef168a181c81d855d164a14dc3ea4a3395ba28cc5158b2f0c5a2d0c56e819b15162d947834a2b95ba28ac56e8a67019e2bb2533cadd14ce285c5a18b170c4e0dc454583df08452c5e56e8a67142e2d0c1b88033032e147c3878e7316922acc59280cf0a922bb458b8b310bee2d12533cadd032e033c5768a8b16a22d0c5b28a671662189c7834b3196862b745988b4894cf17bc7838b490c02299a5b2c98303822d925a8c1970066147c0678aed0e321dfc3878e730a2e3df45a4824b164a14ec0a482650ab92a2e5458b5115b92d961d783c10f6a2cf25a8c0d9165d2cc601981970a3e1c4439a870f1ce6260c0e08ab31d362c9459c82471f3d2c5e29186310add2ace103900495171244229833d1785147e4c181c11bf2147c28b8b4d0d122d0a538c1f9047208c45a48f83164910b62a1842c947f07bc5a24a17885628fa4e5c42b0862429a43ac37910e9260e4c189cb0946128424f845f09220ccc19e833916721b44172844d16a22cd4358829f13122a2c1878a7093072d3444e8a1713062cd419c89ca942f285c5a649cb965e272c5a6889d168a074450bc0790d0e2d424e5cb2f162e07445a289cb0332062c0cb8b43164a3e4456e49cb9566285c2158a8f167a10ac4e58125086a2bf250bc2a3142d29fe21a8a7e962f2cbc03c8b510d1e2d0c0cc872695672acc5a18199166a073c3934ab3966a073c03c8a678d1e2d42216c42f085a148c7514a5d807a01847cc4a4f871e2d6a51fc37106f20dec59e8ff5167d28ee272855a946703345764a3181b22b72515c0dd167d285e0928afc939300f4216843101163fda4c1c1d503922d12484c4531f81241e0c688a18a7a3de469b85c88d6f11d435b489d8a562e7a44dc4ef09e2179244cc40508122aca44bc42b1df5225601180290181224e2398bca911f10042048ab0911b058c3608dcc85af0b6416b488b86ea1ed242cc8591b2a18146cb48598be617e46c947ef85a221640a287ee910f2a040ac89fc910318cc7e1424b81160f7c033824a90ff18b478347c38db61f0a235c46b189d21d601a903890cb14848284855806e40923dac03b0f69095625c825490870c7478f413b864a04ea40fc03b2109207628c8c7c8b3f146c2cf43518a420d422dec1c70b79077e0ef8e94902709247c646e78af6424a28ec6e7188d00e628e803885ab090c16a47ff868e1ffa408cbc10159025624f8094901701047db480983ce05aa04cc0991fd9200e04c902086af13041ab48019a2202b23ddc7bb03011ffe80780ac83d71b740f5435180760d423fec14512291fee20b87138dde1c4a0f8c4c5098607c23dac5211e1a058a36bc06121191b0628d8df88b7b07fc0448f8e8a170a5c14d8cfe89fb27f461e8a00889b13542558461026d112628084f10cd1111e7a0894b080224f21ebc153002a00a4049811a873f0ffc1fe8936854f146c7b2425587e236d2096c2451edd032e2168c0881631b5c23589c8815b0b4412a82a7110a02b414188ac815b0f5c12a82a7110a1af41cf8817025a140c01484fd004602b418d8859019617b443c81850162306c0b9882e815b09541cf8817025a00a401180c3015a006c0118879100201f4417831500e62e521ebc255054e22141cf812d0052008c2db85b90b86228442c831b10aa09d40618256873f0b4412a82a7110a0a0c456831d023a04b40148023027203141cf83d70b7211221cfc02900460a9c12a8885063a))) (q (q (ReplayFast.packedGroup 6 0xcb61d588c1164625746f5832c9bdb0c8c19f4deb92ba26344be8b0109b936d60978dc701a635ce1998d82989f283454042c792420b1c48942659586099452a4a3d934a09944be499b941a26122fbc1fb03fe08046b943ab8bee0eac16889a7147a37944cd89a508021f5c6ec43ab8bee0b441d543b18b6228d46f243ab9dc63bb462787c716f612e42c888911bca1f2c1d883aa989f04fc49e47d78ce2414c62743b18ce21f5c741852d20a637441d88dd89923108455e83fb1bb117de2a885f71dde3b8c7768fc31b063b9470e87d90fbe13ac0f68c9101a640f2648c9a71122266a2fbcde50bee28d2635c1f71f5a3b1474445f79dda17dc6c18271171e2e361998dc68bef037c06985f71bb230e47838de6947b26942c8899a946b28d45698c6b158928d66da8a3d0b2228d24bbc4f312ed2cfe2c486aa93c32e344f081c3167d0b8e1d28e3319220b8a6dac5930b2e2b0a656c191195925461898e86927f36d44a88597127d36d62c98595128136b619e8d7c9b57099413089fc96d327fc54c8a61062605cc5b48dc71a3a1a446f14a7b8fb61d243d5430d861a0c4c54645c38b76170c53d4da386423bfc05f8f349b43410c5fb4d739bce28c65188c389ae32f446bc83771aed35b66b98297199d34de2bb80550a7a084c0bc8d370b8d356e0d18a8d02e627726a1c7310e9510d621a8d769a7f14bc7af4d3d988a0f3a68cc53d20dd0b1e34f82c687b7127c1ed4b358a222cd24b8c5fb1a3111ae248897088c311842354c63832a40ea598c6e918c520760198b30806b00d440e438580920e1204ac499012934c611c8bf8970f026c2d84b85970e2e121b1c6df06c501ee01b807a9a5b1b9470342c786120b1a1edc49307b50f1e29983c69a5305448504d1b8a2e3ce268cc2191f0d109e23a84269a230f4c10f88a0975f0d141a38c3e8e771cec5d74c6587be37aa4d8c4051361047e16f811f05c928e66328a3912e9342e11f85ec993f170c64f4d078c5a3762549c42b1ffa398252cca59152605cc4fa4d019eb22ba267fc92314be05cc4fe4cf994aa2a440b989f087cf0f9c0564ced9552298c0d18a4099b3397c2d645a38ce619bc2d14cb5953628040b98a62994b374c670818f1a410ca62b684850651149e293856e86ff155c1bf40e588b2116c072475798461d5c69c4c9f815e089264dc3b9078612aa519c3471465039607286d098fb41045364c77890a1a521b3c3670bd931ae2ca897498cb28e42ca8ad098c719c47574c5f8ce2313e74187d68e5b350c21042e3894a129c17143e18e5a0f820dcc1b91d190a06259869b05da0a02623c6df0d8d31162d08cd89887072c6cd4c3f87da02b2243c417090d2b063d8846c917f050c45f430f861e043c34f8c3e927724ec1688145158130fe17682c687b30f6417e831d20051d963b283509837054c0aa831b05bd20a6414840510593026145829c963b011c0b64b0d97ee33ac0cd8dde87eb0fd458681c918112c3660d8ce096170a8c6b84af995f22c2c14d8b1c95f72c3457d829b163d2f1e5e881c9178d309e63981c318d130866ab820d183d306e1fa81c5198d30266a881c31af130167aa8c051fd2360a602ced3038a333a5fdc345068e0f9405647298e522fec60281c503a632ea602cccb039a32ba5fdc7291dee07546104be79f9e26344c9830913512f5e04781bc9127023c64844b5896a224a5e5c6410a8619125e1cc9f194207146514bc1978234140e18d0c9783073c0e48d008bab176c05685d4971f2e3c7da897d061a26a25c6cb8d18992e7e1028d0492b323344e6814112b12e6665782c119812e5e6a281d11acd2e5665f81c7199d2e460208fb8971f3ed44c94b4d8166046a5a2cb451699071e0e181c719f90be62bd861f05f129ae186831314d52d365a68cc4971b27840e38c5696cb074464d4b51a06612aa5a6cd85039634ea5a2cb4519da070c6ad4b45838e32d25a1c289050e140401281bc967f072c63b49e198d631940e88c4a93b704dc39349d38dc240524abc957028626fa4dbc6e10de526d625d80fc91a32774457c14511a11f5627d8e9c8e2b27fc0a288da8a3b27f40a288d889fb0b7c38a82e489cf27dc5028591140d122e20483ff13e5120e20484e6881f19c4368413784e209dc19c833d066613f4245851d20f61f544da8497026e041c4578119092a120c2718f3317fa1c3459987c10abe13cc27d840f0add26d64e989b5136e0c244e249d393a60c344ed49d393a60c4c4f0448b89fa0ccc19e833904e23104227848b168630fa245c33304ee09c419e84fd167e310412d8283168a028c24549e993d2236227ec2d112b60ccc19e827104ee096c0518fdb169a310459f848b11ae237422385bb0dbe37ac7838dec891705144eb8a0113e227fc27e85bb0d8e384c2454b4d92b60ccc19c833d1687044473a812b1a7e039c5a187e696931b84503495b85a2113a3eac95b0faa26d25a2c8cb119e0c4c46e4b43828a20b259fc8d9027e05144af89fd1d1e116c70044c1898211fc3a0497b828625ea59ec4850ce21b947234b39848a01741ef8b32966b17c47bb4b3381260312598c517033637e2597c4d309a217a2592cb9f0d2919560a982d50ca92c5e23f846c826701940994b038af60bd257ec48507292bb605685e71e42178a574c1f70e5201e239dc6a10d46) (ReplayFast.packedGroup 6 0x3fbc6ac81351bbe064c159cd2b00c200367b68081071a003209ac575071e293c212841d176a01842f7862707a230e46958de70b7a1f4c68c40b589ae02d46ec803d1fde356409a8645091504d66ec8d831bca3d1c6e8848b076619042d783f91376176c4f740b59b0600f47f782b9016a0dc41c78389026902d601e8fef1ab2360c6f28425083a0f442a08c39016a16f46ef863f0e56174c2ed86f9164e0aca05ac5ef1f3a293c31381dd00c2379c83f80b488c3360c01a8ceb08c206640c58ddf0bef3e4469544619bca360c6758035012a11842fb869c8f77035c61c469d9b0619ae06f8dd88cc70ecc3da45f786e207441c3838f1ba2377c0b186091c4911866f28d8319d607442308dd90b1619142e2c3ff1131162e7a38dd1076610143da446189ae109420e8de5007a360c67583d108c20e043318c3888c317bc0e88f470c4e37446f381630ae61c3c3be8d1900af35246954035806a395402b44139c2a37421a7ca7f1a55015e01a804717ee02546c18057033a05b46ef4057808e015c0e0813d0571015e6c18bf709ae2c740288d8317ee0d3c1b88057071337946ef85111b061824023808b014a07746ac8575071234ac1258de70c7e3df429c820108421e5c1e8908a871307ec29d855d0efe41921a7cd83069e2fda1c0cf3d084900d65fb8095006a1eea1a7c425083a3cec02bc0cf1871014606e8dd8806b33ac5fb8de5006a072c6ac8051161a063469580538a92089c0c140519bca33ac01a81cb1ab2023c0e086d31bce146c5fb84d700a60dc402b8dd91f8e01140248c931ba20d3c6ef8f1307aa1e6403d871100a201548038c391a564174843822b1cde38021a7cfc7009237441b8808f0da6379c31d842107a209e42b981f90456089c61c8d2b120e3de4432871c80af072c6ac81c107de015c0688c3880af023c36982c90456162c1ac874280a7379404786d31bce15cc28d8033028e135c5bd8b7f071237647e38425083a011402485ef0c760f446498dd11bbe0d041c083790a721e5c3cc807b09da1df4388875f00a6015c2e2900720ce0d3c335869d052e11c42284389871237440248fc68713104c6f283b313c500d626b80351bb20e246758bf716fa2e04586818d0c7634ac21084250a921a4c230836515110e261c4809f0e4d0f562f88f7a87132fdc0668c39011604dc05243818bde18ec3168ddf1bce0de47bd403599d62fdc5c083ef006a374402485f7161a06348478389070234ac653854908c21a0c1ea45f78092146c5fb82a70e321bf426ec3ff08123f1c26e859c806b33ac28d8bf706ee0ecc01a87b50e0a2c340c687a71a5641a46f382331f3d16be0ff81fb146116163118f0688c721fc36b8c391a56063c231870f02c5157e1ba834c8a83010472b45378a861f1226ec5751ab111ee0e085b0883714b473c441386f60ddc6ef908f1ba10ec62d78581180904be5fb8ceb161a063429188c91a5502ee341806a816b34ac2b988a0812b154405d8095016a0c744218c03023209dc2fb845b1c06388c2b6855e817702d404a83b1022e2e0418e884302323c542c282711f1634ac67f8cf9196a2da427e85910175025605a812f0129016e2a0805b02f10ace29b8d2a825f426c0978d8316fa2e042fb844f090a285483c412f84ea04bc1598db5187204fc26e43178cee2fda159c95d131a37ac0b98bf71a56033456e412f92fa04fc48140bb83b6379204ac0b501763e9404a40bb876209c404ac0bb07623bb404a8d83147a04fc7e24095970217dc1b283331b8e04bc61c80fb1f9602547778ee5062e0c4c4be4095822e37bc76d86a508b234c404a8897194d04be097897d042a07646ac413581a630e205ac0b50566044409a8e8f09c612fc20d845b08f6104c0958e011c32011472b8bf71f7a08d43ddc0d91b0504d609a82b31be202d2331c0d31b0518760e080a48bef1eec0428bf709cb01cc41c4135856602d449b81351b060cfc15285f71ab21394707812d0c7e379c331861c89cb30e42728e18826b09dc09a81b71f1635646958ced1336356c7a78a28933729341998a490612371a09acb7d170230e470c8fdb08b60a946f18d2b042204d249bc2b3075602d2272c107041a08146f384e51a5513764908f8b09ba235a3ddc08511ae24dc5fb461d840e34aa1d5c111027639d4192812b067e01140458277014902d62a880b4865b162482440b5816a0aca132c0d5187104d630e8d58816b02d405dc4211bb202ec56183f1159102ee2108dd90802324205ac1111dfe02ec09a8dd9088e0cb41d58401153a09945488a55016a1b12196c1351bb2111c05d81111dfe248c5528ad514be387406f80b581aa036c3ed8d8318722fdc3a480b5007a029441a8136826b02ec09a8923154a0c3656a8c4f129504d605d81111dfe0eac09a8dc7061a0cb209ac2a50b76379c1ef8c39026a041c2728d2b040a35ca1d5cfdd058e2e346c1432d949a0c2452442c795522a6c1828a628177044473a813b064a0ec404d812b01760cfc08c8137008a079c83987bb19d62fdc0c68d2a85670acc19682d11dc63bbc087813f058d0cb61688993135226344cd88c085670b441d582b3065928560c9818b0322377c6d08cea907301d44f342b396463b8c1598ee5060e371c6ff856d090a0ccc6ef8839142937fe159808517ee04fc49bc077126d)) (q (ReplayFast.packedGroup 6 0x33ac28d83af034e35640f88c390ec61cbc37e906902f237620f8c51b00ba2ed45278371071637646e8906900761d841a641a799d6146c2b983af16fa2e040ec808f098a0b840fc822b044e30e4695853d02f237642fa906907a6422c3d04179871e02120a4cceb0a36379c0288035029235640d38d2b20fe01540c6853d11e605e20d3c0330a360ebc3aa8c390ec61cac3978e371c821bf40b390690b3e37641e08dd106a2197c3448de8829301440ec80531a560634393405380a601460288e7f0291014613281f11bb205246c1803519d601446ef86150556070460281a716120f2c5a38d2b187237440fc83751a350aae6758d8300a2377c0cc81f11bb2052401a83af05550146675814904ca014409ac1c10dcd014601a8051029209946c181351a56062c1d783cb1ba21ed41b8873c826b187c2a185230af6054439e8b270872384409a426583e237640a48051006a09940e08b911bce360c1d78b7d170233ac60283cb1ba200ec29082b91bbe06641ba834d20123df215cc3cd077e38f416b8b47007a3e447e5825684cb052473f81f11bb205246c18035075e33ac1328ddf03320aae1e5888b1ba109966758d831bce05240288035075e0994695818b07960aac6e88d590f6a0dc41a742ab83ca1c9a132cf9100a107c605a8148835339ac6e8414983e2052402880351bca377c2888d830c120ebc13281a903820ae40d38b091a5630e40c986f4835314446c18609075e0aac69581930a7606a46ac81dd0e4d0aae0308f9a84cb37946ef8d830082379c1558d2b04ca064c29c85110c1205d459a42ab8082018403e4265838238ea0f8c14920860142021c38f008506a62ba81fb1d9641920a4cd83029219aa0bace5b0f4905ae0c581d10a3641a410387a10f4a39cc71b8f7300021b020a4cde51b0633ac0e8851b00a200d41d783c11ba200ec0a48ddf0c12066436087190dfa1dfc51d414999d600ec6f28d8303a2146c2aa8a5d1a56062c36087b50eca1c3c38c84731ce61bf48358de7029207dc393414987de01bc5bd8b7f011e2ce461c820500b240a402d81750a7e0df43b3877b055a0aac6e382d51b51025621d854480a3014473f8094826b092457640b5878a00d2028cde5012a2fdc6c1805103820ae409a8dd9016a3d5c0d381f91a5605ac6ef81491ed6318a05acde71c2a02d209acbf7006a0ebc1e08dd1016a379c7ab81a703f234ac43a816b1bbd02d66e8851917ee00d41d7816b1bbe067402bd05b0a8a40241ea405197ee360c0288de5012a2fdc6c18035075e0f046e8851900ae05ac6ef8609033a416c2188544812b2fdc01a80951b060f1402840959bca015c6758d8303a22fdc0cb872680af028c01a40438c4e14da01ac095006a010c0f780b5007a0294045805704ca376202bc043016a00f409a40439cfe02d40d48dd91b0600f402180a501161eea021c0b5035237646758d83007a07040f2809b1ab2015c6ef86150332010c1b883891ba20d0c547852d03e2117420d8d2a88bb06640fd83b088370544030811501f204aa1d8c5170a76272c3cb87991ce61c440bc83a1800237e2021c1990c2a010c6e883751c4a3ba202bc1e51ab207047a38dd100ae379c30f83a10b8a0dc47a383891ba1015e02b837107120e860c585f687130ffc3da4057807a0d3c0c58056869f3ba43878e490ec62ed461c41a999d6360c01e84d7035204f46ac83891bce188c2d841a989ae0d3c6ef819907de16340e081e51ab20e246f386231e0e109461c8371070e07fc0448dd11dd2207c3da870f095e1e44724878503521dac2bc83b487130d3c6ef851703320e241b883871efa37443cc87111dd10e26100834f1bbe17f40cc841d00860f446e88e0b1fe23ba21a7c631107d02d673f80b485670f4c450413583de18e45c380a4816b33ac1598ddf0a2e2c3409a8dd917ee02d40f78b7d17020d3c1cb80490a5a07c42e6857d0b650d3e1bd84d70b8a106c44786251ba2379c29c855d0f321d7c1ff85448567220405a4135816a18e47e140b59cfe2fdc6c1805117ee360c67581970066135c05a8ddf0a2e04d41b882b3103a05940e08c05027a005c0228c9320ba419c3e08de88567145c0cb87190efe033c7be8c390b0a379a09acceb0a2e2fdc6c18197084a188c6f3841b1ba2416c7be87970f3239cc3888163019e07046028c3911fa2acc69540b599d6360c2918631016a07041d840b5870a374429084d70c6210941b883ef032e16347b2881f0f6a1c3c25787911ce639243c280cf0ed630e41da85850742379c22e8ab31ab234ac11e8b46806b025401a80b51fc23794675834f026a377c0c78ebb1a5504d626b8ceb026a376401e8fc71ab2072c28d8f471ba200ec1d982b306e20d3438287a709b90ace7a38dd1076600f47e38d590aea17145da85ef0c5230e42ce8e2b1bcd04d601e8b7d170204d46ef818f05650d3e6f2803d1f8e35640e5851b09ae0e246ec858b1bbe181c1a78371091618f436b8d2b13961e643c084dc869f377c6ec8de5007a3f1c6ac85750b8a18f45da86d7069e30e21c4c03d1f8e35640e5851b0aea04d46ef838906e20e1c6e8846302c6379c1c6c7190efe0f521c4c1351bbe00f47e38d59084a18b46f38539176a020461c806108fa34aa09ac63b107d02d601a8de5012a135c6c18461016a19ac01e8b7d1702) (ReplayFast.packedGroup 6 0x1e431f8ae900f6330c6bf8d7d0a3635ec09e8045009231cc6bb837907aa1e6442a893e80f701e457482ab00f600446728ce30a2204f40248cdf06f23df43cb8e73156603ea03dc07915d207446ed81f10a2e074409e80450092323c6e683791efa01ec02a80fb8f2604ba044c23d1fe500d60058033038203646618d7d1afe35ec42c851b11fe0a9c35787191b021dfc1ea837106f214c46bb403380162ba404780330c8200d40448079163603ec6bc8d7d16aa35fc2fa85731a22308c11682e1097e0ace26c8a3481f7002c0198035011203ec132c0dd1ba903ee005807903a203ce06e8ce0811307040448d79198635f46bf85f501e502260448ab30e3a1c4406e8ce1054e375201ac00b00662ba401a80fb1a19075e1d98d7681f735e464280cf81a2308a01ac033006a026606e80cf1861022606e8dd6806b002c0198ae9190a0374690403380162ba4047803501b2330c5ac8d7d16aa35fc019851b0ae617cc29e81d701f6308c7bc821f0542241c39183d10eb202642e386bf1aea0994151808881f701e46be8d7f0be615cc574822d027a3e8442180fa855737840e88ce684cb31cc090812705ae2d42116c53d03f209047c18331107907c60678c3483af0e140e080d9198635f46bf8033111a146c2f987190dfa1a2402841a99ce61ccc137412f825e328a01ac00b006a03640bec0cd184505d630686011bc1059e61181d1186904be68681d11a4903ce47f86af01131a246c0405782c638d474d40519afa35fc6c085730d5e166a01acae9190a03646864011819e304a005c0111cfe002c02880110c4a00d45be8b8119d6015c0448bf70dae34ac0c78ddf0a460e0c39e83910d0611b405ac03d1ed90226675857b0c4a01bc0c68b0d025e34ac2a187551c223a7a02bc0110016014401a805717ee02246ac86d71a5633ac0f780b518721b9c6ef853b01e640d406440b583de189411c827880af015c06d8dd8811300440058051045a2d1a02bc0b50023002c02880351bca00446ef805719d6079c18b805719d6079c1d780891a5605d40b38dd882eb05246ac83af0782374443a821102b630e20b3cc630f321d7c2a2841282b708e431683df1a623ffc79181070f290226119843918720344683827880af05246ac8575075e072c02b8bf70dae34ac0c786d71a5614ec0a48d59039615d4288847d187208e402e8f2307be376430381750b39015e28883af103a1c5c38c87050dfa15142ce8dd10c0e0f046ec40118016014401a80571a56150c3148de5075e202467581491ab215d40e58167031a2fdc8448c3900b2022417b872b02b600ec0084167901233ac0a48d590396276a0adcdd10716149a0a4c22d0b0e069a02bc00b00a218a401a8233014609e2029c2e70a89002e0058e7f0016379c01a8ceb00a6377c02b8d2b078a0f2c0798dd91ba21c142fd83750f3a272a079c517075e0f141e58dd91ba200ec2af40579bce014c6ef853919d6145c0058051006a0ebc02b8d59078a0f2c6ec8dd10bf600ec1ba834d0eba1c143be879d12e2157461c81f11619015e079800a80a733ac029800b1bce014401a83af0c660524695805720fe0f141e58dd91ba2056c0718bf682b7148401d818d00aa0ddc81b8f7282931d5461c83c51bb203447c88bf681e701441138b4681c709e4844833304b1015e028800b0c66014c2c0874e8023390471b8147068214841a8801102ce10cc07180f3214e324a029c00b03de0142005cde700a200d46f2800b0382014c02b8d5903963be202bc1c10cee07046f28b7d170233ac28d808f098a0b840fc822b044e30e4695805900ae377c2f8818f1315015e67584c50382023c5be8b8105c2089c695853d045630e402c82291b8e07e428d8573075e2dec5bf805702b605e46ec85f507a617243d787ad0df239043c0817d0b320ab415782a902923a446e84149828e0d041a8834d0dee11cc32c83730d32114202bc0590a3615cc1d78f730e3a05246e88057078217d46ec41498ebe14f40a3834100760d4437b81d70541014e00581c11c7e014a02bcb7d17020522029cbf7001607046f38de50ae6014401a83af16fa2e04675851b039635640298d2b031a06a46ef85f100ae05261e081491bb2344461c41a99bce14f40c68de50016072c6ac80330a3607042b98035035230e410f82a11ef21c741328dd1078237642fa82b284cb1d7c6f2851b028e15cc1d7834106a21bdc0ebc4330cba191c2928de88353054c028803516fa2e0411582c9100613e42808503029209e431d84c51a790526115808f0291014e6f2800b19d6072c6ac808f0a3607046f38051006a0ebc5be8b81044e014c6ef8b0d0292015e5fb80571ba1014e0058de50396014c6ac414987920b82005cde71bca014401a83af0292377c59a87a10f4a3924720800b03522fdc02082650d72075c29985351bd23744385804b192509966ac87631f9630e20d4c00b1bce00d41d78b350f4a39042a281a88017379c01a83af166a1e9471b87a11c9239cc0288ceb103a2fdc0058d590ec630e40f88d2b031e00220f8c23100ba3c8c1d48bb4801700d41d78b350f4a38dc675881d17ee1e6c3d08e730be2002c695818f13963de40b183711872374402e8e58801733ac40e8bf700a2089c00581a783b23af20a4c149101201420a4cde51bce014401a814917ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c443c086c100a200dc7548c72806b002c019800117a200f46be8d7f0be615cc6618057006a308c044863f1af601fc0308d0d043e22841d883d106e2107a03fc51b0e0201fc6bb8371071a058a044c38514ba35dc1798d0c80af146c1d783c10b3a15a46bb4035806600045e8805d007a35f46bf8cc30a361c046bb81630e321dfc72b8371071e0f546bd40018066002c574817501da2fec320800100ae02241558035161e3384062804c806b0224155800b15d200cc07686410002015c5fd817503a22dd401a80c59636070401e80c3811e054c02e84c505aa0454120883d0d7e28145f18fbe8113002c07d800080af03cc07d4001801600cc5748001038208b2000c0ed0002001a026c0d71825001e06f8ce08003002c0768007000201346eb80d7186d013600580ed000e00040ba8ebb006a037c28d820d1a4230c402c8bb102c637247a38056806b375406b8c34800300f4320817515d2023c02e80011bc2375c01a8d27009a373c7a38ddd176a0dc41d881f916ce03141ac88431d8901360618662806b375c11e84e302cd000601e8ae917f619040ba8035009a3d1c04480011bb634941d880c386e2395a044c20701be3482000c51b0ae63d1c17b805d011e054c5d886c1000200dc02b8089048205ac06183d10b921ebc3be86f90e663dcc74d8d1c82d702fc0738aaf18c232341b883b08113022452b40579ba6262c690404d809a037c6ea404d85ce013468f8dc9040e015c120808989c605aa026c16307660cc469040358c822fec0ba8ae9190a138c0f8820b009a06a42908163006a1c646ea8ddb0efe0dd47be404d95d2023c04484e3047a00f40a9805d005e01340b38dbe83e308f44e041a9847a059c6e440358a36058c38c86fd0efe00d41d98e8b1ba5001e076803317da001c06b8b92800f00cc005817501da2fb45f88bf3000e2ef403c8bfb15d232145f7816117d6023c044806702a6027c0178119009b08f403381530e0e1f240c280f9009905ae1ff8a5e82cf122c6d589c082c30dd433140078a3615cc0a3853d040e05ac5d883b30d8205845f58001000e00dc7b98b9d0e3a3aa43c086f717ea196c2cd40ed801603b4164800b01da05d4019831702ce2eb40f881a8854320f429c86bf0ab507c6574808f1636070458782d503f233941e183b9048201ec41e8ca30d7e07c429e855b19c508ee356845082cf2c6c0e083c307720f040ba8ae9011e054c0e88b7517e2373401e803b0a420b541b982a7025e2974030823b0c7e045441e8a090d7e40cc3528a04825f059c58d81c1011e04bc12b82a105ae40cc0de8a0909e214040908e2920560a721b9cae9011e2c6c0e081d116ea0f046e683c307720ebc03d812f03e2376c1a7837117690d3e290803b069a40244e54317801603ec07642e7806a1e843d28e731c6e058c3608d1f0002081c7b940ed81da0b9c0698c3685cf002c01980ed17e62ba401e82ab19ce05d483e8d271cae0dc41c783871bba373c1b989ca81db002c0198ae901da08b603c813d007a03ce5d681d117e103b607680f30353034c60940f381da33942b98033175a0704005817515d241f4651853d040e0b9c1208cdd0d7e3a6c2e387590e7103b60e0800b02ea00cc57480ed01e618fc0d4820d176208b2106c207041a3062116c163143208b41c380b90976109217bc5390a7a348a0d4cae9038203cc0d4826581a630d20d4c09f0382023c0a981a903f22ec40b1822d1432018438041a98a3607040d481630d8200dc4e0820d172630bc6068061070e0d0c07c80b883531c643bf89c1041a3a2c61940f3870a03cc13281a885e73de4179816284cb081c1c28bb102c608b60698c2e8353347c60c8163041a2ec2079c38514ba2fac0b187110e6a3a6c5f4823b1f3d03b60e0800b02ea00cc5748153045a03cc5f881a904ca349410382e70482370c35f8e9b0e6e1ccc71b86f90efa3dcc07683a085cf017404f808f02a62d9c3f7802f054a0462132cb7703822ba4047823d011229746ed851705ce12fc0938425191e0dc41c380371efa3c7444641a980662fc402e8a4f0c7d03ce0058ae90066027c0e0817501e641f413281f90482015c1a482f717621b0400081a91ee50996574817520fa146c04f81c104ca12fc093842506e20d3c18b8d2305ee3df41b9cf1d02c50d3e1c2838f19162ef44468331840e2ec2132cae902ea41f404f826505ee0c5e10389c085ef347c5de83871cad09965748153045a070404781630e221cd41328b2b177a2d9c173c111108631aa116c9c915c103ce005817500662ba431f80f30459015e02b8bb102c61b046de80011d3639747b940579a3e015c68e422d870a027c1168beb071e395a116c1c102c61c4439a822d04cb081c137422d977a07c61c78bb481e7321431f4033801600cc0f880f3075e330c6be8d7f1af217d42b9826503822d545ac8ae9011e033c11682d5898a0b82116cd7d0ae62ba411e822d1a19033e0678d7885930aac07dc0a300f103ce0f880f303e2002c01980a301f601e20f8c00b00660ee41e180d9075e330c6be8d7f0ae617cc13281f102f90ae611d82d71f410a9e1a28c3e83e307046be85f30ae62d545ac8ae9011e01ec0f88d0c84cb146c7b182a683e308b4170407b90163d9c044811d1d1100d628d906a8067002c019803500f503ee0e8826480f7) (q (ReplayFast.packedGroup 6 0x11c0b381651d71075e6118d0d01fe07ea0a6c0050002002c58e809995d202640a6417b9ea2262a0a6c14d0506075c5748d7d02f6150c2a68d7b1a1a18147a8805683af2ba47ab80a3013e05346be884303ae35ec7c68d0d1ea2113a0ebc2830c4e15b40eb8d791f1a343452c8cf90dba101455b41d78ace189c2b68d7906b6075a121c18d17a108ee0ca8bd083f701644c541f1979207ec5de4199829e054c574414d95d2161c68040d381a6062c0c98ce281a7328c0cc8d22800b0004005814d000a131473280a30142027403c81f101a609ac11d40d3858a17740de80d28477028c03c826700ad07c605180a11eae034e71d8ae8800b034c780800482db34841d98d1e800b002c000814d01a619c40b68ae9029e07c42f085df0bba1084734823b06462bb42948695090a021455780051ba606744f441f195d2083411d81f11f1a05ac079420d808e19c48298a2683e3011c7838fcb03e105b60058001029a034c338816d058a090c12285e10da2108425484a1092a19c47df809f006e01f40428f6d06d21214480416d8b0e19c41418d01025a06fc76280151f6e41b40b68e6b0d1a1a546b184ef08ae3afa104c16b1e0e35440fd8d2083e3036406f86fe81a70534000800b041a07c4104855100ae0cfc126824901a507c60058001029a2c740f8820c847b374c6908dc90a2a262a11dc60d0c2e3752106c20d045b226c733420d95d205ec2a1820905a2015c130812e841318343098dda829b0004005814d0412176405180a100f23d5c71d87288413059426280a3014201e40f88f570e5206a60b78e1509de13c470685ec82cf3edc59e404f890a0824027848520b20104104414d8002002c0a685d90b960b441418d0102ce2c7475c41679cd22cf20a6c00100160534023816702da19120b3c00b0002053402382d10c4e06a42088485041207fc2f68df11cd21a5422f846508ce412c0068fcb02cd07fe023820c83530b440d485db083906a6168862707020534100833f102605ac152816781a6113a0a6cae902ce1c4c0a68245010a00da0a6c1670c8a159c5e58ae90b0e023c0a98f59108605343d8839d067e1a2432a416795d20264574822d0822059c04783ad090a0dc431385870bde3d647ab85ed0352070427784fb180e19a421984c3067e35740ff8ea916222cb440f8b6c845b189c574858705a210742ed8f591086021401a844e841b13c4346420b89aa4202104cfb7180d081e5d08e18840307747ab41ff90260b5c3658b0f16ea2dc45788b290a361bd20f8c09915d106a65fc88430259034e0698c33032630620b5c16b183e07ec60c4197849a0cfa0b5c1ff173d0266121833e806f026401b41678b0e1534685414d8a0e17543ff407f80e6254a025cd6515a50006005800100fe059c2a88d7d1afe17cc0b58d7b1cd635dc1a08179032e3a3476d849509521a84144812b145635ac0258d81029a19240e086af0411065e2f9817582ee05d20bccad30d5e39a46c041778dba35920bac953028a2b520b5cd7f0be614a434486931fbe36045728e6b18e61abc21a8ad082cf000458e863e80ff01fc0008165808e05860518e3a82bf0c8c22241478dba3baa097cf8914c903ee731807c80af280c02b89fc818b115c22c85531d5501fe062807f0002002c31f8175008e3fbc06b807d1f963e4c00380f3920a051452f40d789be0212062c07f2086000203fc07f0002002c06280d701da2fbc0c98bbc81db06740c88d2281af2c7400040c5808e3fbc0ba80c504a6001c4e0816d0c7d03160238fef011602940e08b1d01b205d45e48bf117e62fbc5de82130a2215d429c87cf20c901d6062807513d5015602a898a818b02ec272807501871b744f640bb91ae1b7446e400997922fcc5de81fb04de1cdc39986f91c920022044cbf10d5e2fd203fc05b00f7036450c405b848e0cfa02bc6dd140901462a486930175001e610820103fe30da000c001000e014402b8d0d1ea235ec0bc8d792112035461140579d7601460038bd10016001c5748cc300020634686819b1af632140be404d99ca0acc670401183a2376a003c001002201440268ca31ea2338c0038c1302f2035c670400780ba293c003404d801600440288b0f16222ba40068ce120fa0132028c0010332062c84480511832348c0bc80d71a410146000908903323e4461986cb16e6003406b8dd2801b018401e800c806f2e4c06b8bec806b00d45d6819d19c500d60cc819717dd004601a803700222eb201bc0350002065c50c4035800200cc005907d15d100ce508819703162ef2000c00b006600046be8d7f17a217cc01a81c1006e01443208d7900ae308c80683d313f5015e028864117f6070401b803d1afa35fc2f98b5516b2030c5744051838200dc1d7803d1afa35fc2f98cc30a362d545ac8ae9011e0f041dc83c305aa35dc0fc803b00a204bc52e82b9054235ea028ccc300760d040fc81c11afa17cc28d8573028e2d545ac8b5316ae2ba4047807b0482343441e853d0d7e171c3d787ad1c6e1be47208e2f0f02059402d8177069a0d442cc82a9055a0abc239865d047500de01e813d15d100d6000800b00662f4403c80350c8235e40518d7d1afe17cc66180371af63d1c6bb83b313e500de6be8d7f0be6146c29c81611aee00dc3cc815f07aa36041b88530806f35f46bf85f30a36) (ReplayFast.packedGroup 6 0x63603c82a10072063402642ad819a0a82124c24917d90aae1508273819a087a123c09901b60a82110cd211aa2084c6eb421d880e223a0fdc14b0be606a66728d25031a2fc20a5cd2719ce06345f9406780ce37543028dd280cf182c3088dda80cb01946eb85f31ba901962ff860b1bc1014e4c5808500d1003600680a3014238ec0068053082e0004051809d00ca1b4c1564065801a014c20b800104ea002c0518079013a026403282ab16ce41cc78d4065801a028c04e800b00f2000413a827300a6105c0fd4053801a02840518e3b001a000402982750146019410e80a3013a002c03c80a11a9209d413980670c5a10e4110406784020a9c13a83af0bde18f420683c100ce052c10f854506f21d74382877d0f4e0abc0cd833319ca339c1238cdd0352163c31b42af937202bc4f241a999ca32cc2ba859880cb000402982751f3d014e00680a1014638ec032800104ea002c00680a300f2027402986290c5a05242eb820101320acc034827306f6279c1fc89e480cb000413a800d0142028c26280650352000403281490c5a18a413a800b001a028c03c809d0132080415782b3976a0aaa157c07900d209cc1bd80c393ce030c4f54065801a02840518e3b00a7000400682750016028c03c809d0bde019431e83c1010a0ebc139805305660b545958b1116da0abc5b942b396522c3c5b58b71055f0de41a7406584ea17bc31d808500c906ee155809880cb028c03c809d0142131413981fb0376200c7d08dfb00ca15c41e7811706ba225c5958adf16f22dbc6888af283f7036c04c4053875e01a40298272809f013c0fd42ad8ada18f204ac379012908365e4820d17e5014e100803902960a9c29d837900a509ce5718ae105aa0a82126cc13031a3062124cce1031a3482110c09901a2087a10ac2491bba30cc1108dc080cf019c791414b82963732108c04f1b9607ee1bd8bea82db0854139404f86ea0ddc5f7400d849a002c006804f04ea09dc5af8f8104ee18b40a482750c5217bc1568079013205b403c803d014a022c155416d80f200e404c81fb0e860f8c1cd816d07fa0ffc4f341fb80720804153821f042207ea156cb5f1c8601a2155c0d5043d0a9e288851719c908061008dda842300e410f821101a22f2210dcdd319c2066c5f64215842a30641078c1e842b086c10a8d0485432eb45f881cb179109ce6168d1d0422353204cc0991ba9094e6a68cdd0396370a027c04f049b39540064249848e066c5f98b9304422fa2123cce71826088466e406980d224d211dc8970cd108760c08183003a3ea20dcc2730371013e0068275009d00e601c8d248403338c0e58d52832b376c6728d1b1a4901a6100818f032a2eb2027c0690016003410e804f01270ccc37d404f96be390c0278b5f0476091c03c821f04920584199844f174a2d2c049424996be0602123c1811fb60584152423b809e18f45af8079011605e475280a50222005c0228f8b075604ac11d8333029902ee05d88da84770a947998c4101262e9435f8a45050e29448178a4a845b124c25390990149087e61a8c130396307a10ec2770019085e5e48bf304322e4a106c213177908066718bef031a348a0ffc42b162d05360ff814d1a4e083c6ab41ff9a9a37141098d1c83331ea4269848108b2378a0bccbb5082241820a6c21d042e3412049cdc11a3a06545f4406980160034027863d011e07647e38017007a012413a81a710063e84280811716be01a4752814d01260ccc76a414d87da21a420e409388ae119c3e0869480d30c741458e0280cb200c425809302f2019403483e50f9a031a027c63b0bde05346f08dd519ca06646aa857704ee09d45af8af71a4a084c0278c3507a6241c7218bf0809f09dc5af82751baa37840278ea502220eac15282e51b86136435f82c683330534672863b1baa37842f7808f03b23f1c5af803d17e209d426d81a71f42200c692857102f206346888c34829b18ec0a6827704ea01e404c8b5f00f215b4847814b0766158c0c2803902db136467c414d8c7617bc04781d91f8e2d7c01e804904ea136c0d38fa1100615c476d81790ada05320b3cd21177a034460c414d87d2059c0b68199076605340ff8c3701a22fca0ffc21d043e0ccc616419999be373c5f58c2f031a34420bccb3301820f9423487cc82db375c6708bed031a17ac1998dbe82cf34845de8d1f02da0ddc5588ab50dba2ada0b0c1611a4e341410c8c1882c3058450b8213186d05866ab821f183d053652983f914a9052e66f81cb1a9d02666a881cb19c1013e5af84a5092a3c8c04580c107ca11a481640399946072c682400d8aa20002002ca39127500060278ded001a002c0008005029a02646be8d7b0c0a05d40bc400d809e002c0008005013235f40cc85db0b9e05343228e691b02011c6bd8511015a17bc5aa8b5902c20dc424284170d2a3fbc233866f0f6234e429a814b0aea35dc1cc8341001a343429d85590f2e1e64276875f0c9200e46b586d518e505860b2841c809f002c0008005013235f40278161029a35ec3028671008e38ec51080a3090a08340428d7917a2111c03989e882c3013c0058001000a08b404c404f801600040028099029a059c0a680050016000404c804702c21914100804f082207fc2f64201840235f46bd85110c8a17bc1c08f8d010a343411d81d682cf))) (q (q (ReplayFast.packedGroup 6 0x3f60f48f4281a701fc06940ed9cfe0002069c0ed177900260008e7f0011031609780c50dbe41da062ca630dc229a2049c6110bfe377202bc57f0e59002602b80930002002407e80fb016a053404580531d1a0c9425280c706da0f143eb400980ae024c00080fd023e169c00486bd09a61ea422280d30ce20c945198147016a088404580ff1ff2031c1ee8133018a11b20a3c445021b0c944ab40098382019405a810d0bde036406f800902f2088208fc09300ae03f408f8445064a113a08fc06500f2097c08640fd8126015c12881f9054a113a07dc2b31381015e04980fb00ae024c07d815f00a503ee04980fb04ee09d401e80fd02c22ed4830808b03c503ee04980010c7203ec07ec275188103ee11080db0419024e0498033007a019c596811f01122ca40c58b0e81c700fc07d4093812600040f7807901fa22041e280e3029609242ff84d9110e036c5d640fd81c601a2049c0fd00ce024c01940fd800218cc31c827504ee01a407e8ca50666053426c885701aa00f40a38a630d7e3f2c6164147807a2fec1f084810b4a11642338b5f1fd6020208fc06700662cb45aa8088821b343469c82131afd03fe2f786310ada375c6908d51176a34dc5f640d3966e1a841f7864317f615b4414827e80cf034c6868f511af500ce03380331a1903f66938ddd031e339a003c0070ead00d601a8cc317a2066c6bd40cf806e033c5e8407b80f6287a05ec0bd175901ee03d817c81e7036c6ea40c98a860f7c70d40bd82c62faa05ac16b01fd024e2b6808481131a0c3498f6d0dda021203fc983032606445f740678066090c6614057826e09e2029c05300ad01964df89c30dba271202fc3331e090156242839b0a260d9a029cc3d16922802028c233045e1112026c2830f3d00e6776800d8286230a000c04d02ca0134051800d000200e402f800100160134051803900f2014436b843905550146005804d014601e4079803900a60154235805080a700e402680a3001a0004029805f844e09e2029c0390016013405180790002017c36b805280bf00e475d8039001601340518079001a00041508279045e1bec03f805680b3274c4a686db129d014e0a482ab02b6091a01cc001009a028c0068279009a0034005800100ca00e40a98149045208ac37d8baf00a6015605a809280a7027405080bc80772a1c540403980ca00040fc800b009a028c03c83af001a00e410082a70a76022411c821f00a6019c30283c119ca35546e6818f0076032443a871d05421d7c7a9808480a7002c02680a300f200e4000800d00ca022411c821f00b208dc100853b054e03cc0fc83af00aa014c4c58e4306e212140c7805f00c615640ca8b0f1966380423687990aea3bb43388781028e1662044c079040202d40fc807901c60152032c001009a0274050800d001601940a98149045208ac37d8baf011202f40fd8207089d022626280891c86021402f8063090a15ac1c583cf093e12641d28ac0817b081c77681771dd5019603280010016013405180fd00f1019605e804d001a002c0328089009a002c05e8065078200040518079098a0a840fd8273046a1a24260844f022204643f040bd801601340518079000202f407ec239043e03cc08682ac81e71b0c58840bd809a0034005800102be028c03c80570666094c12c90890542052c03986bf12a502261c780888127376c2f98ddc8113028404080bd0845015610082a7007201a402a82a0809b0134023800103ce38ea026c093009a3e3404440b781fa0a7205ac5f90c0a3782044c0930112003421084d1009a3e2c396849f20a6378a049c00101120034210842506ca0134138823304621cb405b822c80ff01cc03f9013129502260058001009a02240498f8d00c9024e000800b009a02247c68001001601340448f8b1d760004006800b1f3e024c097805706660852044c271044e08c40dd8078809b0034000804d02ea027c0ec808901e6047c829842508420e1c199800d001602d42358e431f961e3400f816d0ce219bc33e828b1092398c14e8a871485047e006800b00ca019c597810d8d061a4c05a846b0f72390a079c089000205d40ec809f009a003419980f31f9605b2044c00102ea04dc0268175000207640d48089001a109400581fb00d221fc19986830d120e142b5816d10921fbc08f86d1021a1254254802b0fc1047e03485430bca1f542c1811f05120634066824c831b2f245de8be90ee62f82044c001001a002c0c6887f026e01a4199868902da02220d4c00102ea002c15781a9026d0ace4df86e1138506a6124860b03510abe0008175009a04dc006800b00d21a24491808902e62ef406d8d2081132994482807301110636000800d00160ccc37d814d025d05d6026800d04f20002026c00104e22d7c7218001001a05d4026814904563f1c39680451da101360008175001609c403c82a1009a056c139404d801600041388079054200340ba8421009a07ec13980bf089d05d6026800104e22d7c005807900ca052411c821f1c8601e404c80d1054101360008271001a002c0268421166201e40ba8a35110e3392026c00104e22d7c006800b009a0524721818c809b0004138800b00f2013401e90891f8e06ea026c00b000209c403c800d031a08a411586fb00ae01347ed8eed02b2051c76e418d80f202640c6848b13f9) (ReplayFast.packedGroup 6 0x29da064c7cd063a0bec283809f019104be0a2812f02b7050c462412f828a3d140518283089e12cc0a188b5118e04bc45e81730d2e1b7433682b6829b0c4c8224147906a0c4c3ad8e868267040c53d867e825f22e418988b4821b2c0482640b1862205cc058831102e6411a07ec8951021036e13680da81f703ec4d786df135503ee37086dd135903b603b877681d701dc1bf40dd8d1e1b2206dc9b30806155c30d40d3899621ba00fc321003d03461188d28819f17c46c740c9a00604740828ba1036213f2062c3131de1030e50784fc816f17a446688f71232170c68a40b5865600c2026c04d188d02c619e8d32806302c401884e880b317bc02c40b3874e0b8a054c6df07ed025612280c8812712641ed40898cf620da041c313193d02065e08bc280ff02fc05680b2800300046c1407b8db2000203ac6e10dba2ab2038c6e51e9606e2033c17303463422032c6e10966120c7eb405b9b36071c6b3405581ea2a8a004c4b7001100762c985971339004e009802316b5004e5ad801d0026008402e820680a32e84700404d85961aea018cb091e29007e08c8b4c801739f43b68254801312e449d4007801600060048001000e08c47c540078012016c000c009000200c4580400180ea00c40048001000e007c31c863300a2066473f8325009a113a028c6330c7217bc0288b471cfe07bc0268065042e01545af818500af13bc033404d8436036c06a8b92803f001c018800103de09e2003c075175e00c400481510002007c02681991f0a015c5a38007021901360678b470c62001c02b8064803f01d45d780310012000400f804d1d1a001c038805701f5007e00f80c480eb00c47c6800880a330cc5f780d11ba500c60048ebb00f609c413a8009046600c400085b1077e0f141f4800104ea09c42d883c507960e5c73f800904660144029821b01262ae403a407b80123aec03d40579cfe00d2018c0310012015c030803d0101015e01880010c6218cc067403180123e44000805704e216c400485490a4615bc03f83cb00622bf203fc00100ae09c41e285b080af00247c880cf00120004291807f078a015c2d5407f9f2a008c2a485230ade12140a8857b085a3dd43d8806a80eb084455d407182a2152429185650add019e27c85b280ab0ebc1e580951b9e30bc10c8d4e8067246448b86dd1225007e5a3800680130004004801f006617642eb805500ce169c2d2874280cf007c00480330bae176402a80010c46031c7fd88010ba215ec3c58ae70979015600480010066187c31280ed00ce007c2ec8b470bae188c2f780b5137e26f41fc8c311ba6338469080a9028d00ce000803300aa09e4004857b00e2028c0f485ab05ea1ecc04280748067015400f84d300120004038807f01da0f2c0198e43007a013c010842d011100ce01980cf016e020c28e40b78af6150c39e85e707c62bf203fc07100aa007c00480010ce20a0c69f8b030106019c4e089fd0916050c6bc8d2112be08241018205064a12f41968c3a80e3007c00083c50fae000202ac01f000200242bd83230bc2177c02a8071047209c437385ad00fe00043d9813b010a01a4227407f803e000403882710012424437385e1084619c463b40719bda007a02ac57b029e14bc576403781d60a1a00fc001016e14bc01b80010012007c0388055018601fc02940b780aa01c400f8009000202dc061c19705f1015600f805500a502f678889fc8107020c30b86111af5020e6bc86131ba5015600080bd0a5e020c0388054817b020c038801f016f019c0294083803e0004004857b0a46150c39e85e31c2216aa03ac069026d01c60008071003e03f4029806920da07bc01e80a507960f140274071803e0004004857b0a460be42a1873d0bc640442d5405580ce01fc01bc0410d19007e000801f0012187c3128e7f00ce00dc2d4812f0106022c0f286230af601c403280bb016e422402a807503e102de311862516b22d546868d791a72083c1f883ff07fa35d441789f913ce04cc2d183e3077501c600480010c3e189473f8067003e00dc2d381c10c4617bc0fc85d50cde053454780bb009e02dc13787371c6e02f406e8071047902de0338d0d198635ec6b883b08107000400f81f30012000430f862500ce007c311811f006e168c2d381e5016a01942ea814d151e013c03d4037906220cc36e882c803f000401b8b91000200242bd86250c3e188c01b8067003e018e1e5804f810a390c24280630725007e2d9852b0a5a13cc01e87b302b6020c00f8849051602da01bc0011cfe0024000861f0c4a01fc03c862301860f2c1cb804f00020f2c1d780090c3e189431185ef006e059c6618d7b1ae20d3c6bb40c38012000430f862500fe01e4311857b0b6614b43d980d3009f2c2465c83f5009e030a0adc9cf13a21b744e640d38012000430f862500fe15ec2d9850f00f2188c2f780d3006e075c65c414d88fe199434a41478a2e05ea08fc345068e0f9a004c11f0002002433886cf1c79047e0008009028e047c0ef4147828e0534033811f00a50536004800103b6047c0a385811fc6077c2d6835700a601a483680e31fa613146ae401d803a3b1a0a5c6db1509051e00080091f66047c0008523034a0022097c9f713ea1b744f8411f8002034c00440ff811e2efa069ce3d21362d1a040c56d010101fe03f80d31a19)) (q (ReplayFast.packedGroup 6 0x256c001c2d1019200e4051803b016e1b6405f88a9154e253456988a515062a64562827b00e610040018ad70cda1a7c184896b0e9a1d240d687db0f46132456685bb0fa22982001c0a305a20c9409d86fb00963c1c0098002817f02dc01c803b028a20144039015064a1e5408c810701363c3a05bc0390076028c1688301019202dc553894d15a62a0c54c8ac5141a10040438ad6816f032418082d10072028c01d80b1028a249448b8941088e3c24258808712aa19b470e8309016d02c60a2893080eb1ba473a403b8072028c1688301019201d408080b10db201ec359803b064a3c0c09d86510df6317c09682ba81630b4405f892301620c3205fc46b05a2034405f887714da21e4548817505da100454a8891010e1f443e58a9b20c6292205fc2d104da056c0b88a75150a051c3e182a5148602fc53c4171822213541688a0d087a0bb445688ab158e2b3c2c884c308fe1f445498de3196a34920adc3250dd2194404381832105034608884d505a2133422380d1127a224404387cb1d9a253a080c0750072028c1688301019224b45468aa5110a220c54e80730b22100408086d900f600ec1928f0302761bec0258c5f1e0e004c600410185a22a9454e84010b2209b40808aa9028e1f0c1528a4d153e02fe05f8fda82030c943748f0302761bec62f8f071be901d601c81110146135418080c900ea248c37080c5028a034649182d1121624740bc826d05da1644261847f152636b46f240c5828a246a03ac039028a01d2058c111064a1ba473a8651030604ac436886b01cd01d603a82d1060202c403d86e105da2452058c0a305a2111c03a84b30602032404380b112a624543368e1d061209ec05bcf190fb6112c3de40b1819202c419a8333054a0c8408040b18602032408c8fdb050e09b4058833d04e203440c188f7016e24645358c65018902c670081071fb60464180808b01621fcc3f88f0e81630bb47134087864a1ba409d86510df60cfc096887f0ea101d60a284b30222028c16880c9125e1fdc22389290fea1b84136859107e6249c02589330ee224ac77f88fb0b761864623404b890a0c0423581110ce20c943748e75010e046404d812b01f21f8201cc03905a2012c3e389a6809700e40a2815a8077012c03a82ed007501d603a8aa480971b6c3708a8505da2aa201cc04b00720c04168807b019202c40bb82ed028a2a02058c04b00720c04168807b0dc202c4176817a81630b440648ee280730c04168807b01921334370803880970b4418080c90162012c0b883351dda00e4771814102c2261a0b8c92305a2032401c8171028a26945408aa502fb0c3c56a417181920b44491803906021ba4328833f04e205c40a08eec82e325fc4ca8661130d02c605882d102c502c61688301019202c419a833302fa05c40c280c906020b4419a833302e206042618113028a3b8c0bd818384f60bb46d441818192028c0c0417184da360c77182ed02e105f60588333066a0b4418080c90646001c0be8185020205145268161148505f60be81011f2d05f647b82ed11f504061318173020105c60be891282c30bb400340b185a20c0406480a302c20cf413881830312130c23f8113016205c408189791709060e138833d05a20c040648651081e1a8c04d81bf03de001c77182bb05da1644487416185a20cfc37481890986044c0b081851f2d05860b081451dc605ec5068efd1351058677181611182060c489416182fa0bb477e8161130106260c08179030b05147724181830205147778ee3141a05ea0c0c44703022304489892d03070c3c4a741819dc605f44db88be82fb050c45b4179888e247c490890b0de6246a058c179171e02c46d88ee31dca09ec0bdc13f130905e60a28f4502f223ec47b8efd116905e64cc904482ef04fc4ca416382ee05140b1417782b625320bac69b02e9044e18c8113050d05d6176842682db0cd4080416b82d626341858a4882d70c1c5454165828a24ca0b0c8c3117209b41848d7482af0d2c5ea413384c205cc097413184c204060808d16825f343c3cf8f8d1f1634ec6c38219184904063cf8f8d1f1635146ce8219185502c649088c1120602c44a540f1820203c482f8cac81930b44064410383063e7c6f184ef0ce62c92080c0f11772062c5e240f197be417c66740c981e20c74785811705f6032427e81d9108503c60b0812f05f603c426184c502020c0c18f81310205040607884c3025e0bec79981a105060404098c44f027e25f44d489a7131a268c4c2810d906a1c8433a41019242235c48188c1129e19b40b9831117fe09840558d43044503c609782fb02ca0c0c18f833301463574227810308d603c4099897d1352269c4c68985026201cc13081010f5605cc03d874d0e9606b43928e7b033e11bc0ab810d18b904ce09f81028263051c772410391ae240c4a688c1129e248449e80ab020604cc3d584b900f61acc02c87470e9a1d2c4a5876b03da1cc409880830912250c1da83b7073e0d2419441678306060427d818882cb045c17d8d5d013e11ac71681d903ba0cfc34086910d1e113c08686c912c23db43dc807c82c704fc4d3412f825e058618d82fb035e3ccc47c82ff02bf1a9c36a8d5c825f04bc18e8f0b022e0bec27e81b30192069c42140c98f9a116c785831d022e0bec34380c90e1a12543f083d90686) (ReplayFast.packedGroup 6 0x206c407847100c901e60568811081a047a018c0ad01fa10343ff40098062002447a8103014e00c403c8795064a25d408280a9050e02d40a288e311ca1ba433088df00ee2cc4064877911d502d601881450fd502a608182fd0169029e018814511c101de0888eff015a1f42004c031028a00c40a188b311c601e43f680090192130c1ec88e51c3a1f7c39f87db0e92238413d87eb0fa2237c189866d006201dc47484b107fe131c22582b480ef238c03c87ed0012032426183d911ca38743ec84eb11c200c403b88e7087e195c4ba82ed03d501de00480c911c601e43f684c307b2239470e87df0e7e033c018400980121e0c38d80a700f202a403b85b5006101de4ba807700121e0c38d80a70cda0bf403c89511c1216dc06e88df1b4623ac2dc884d11e102a633f8974801300c40a2807900621e4403b8009022e00c420483ff07f21fb43f588e711d223ac1aa88f080ef00c415f80a70cda01dc0188471095e01e41848f1907f200c40a288eb006212bc238866d00f20c2478c83ff028a002447488e711e200c425784710cda01e41848f1901aa051470e87dd0e620ea42db848d01a2237a053c83b006101de0188471095e01e403b8a230812050c26389670f06044438d86c514160a94053407792ea1a5c03b866d006211c425780790812050c26380e112d21e0c3ba81110e363bfc4158a2c80ef19b40188471095e01e418484091e3100263938009006212bc03c810113661e243db87870ed2100c238855700ee3b0c06d80ed0286282c2db8a251b46259a03bc031095e01e44d987830e36387415f4009806212bc03c810113661e0c38d876f0bde0dc426b811712ea0434075872700ee19fc1b180091dfe021421189b111d501de0188e71020200c4257807913661e0c38d8975021a03ac03b8117014f3f6c77f80a701522892086c03100f21b1c41d40eb8062051446f407780f20c0c18e831b1d0e04345054009806212bc03c89b30f1e1c0c3c38769080611c4136855701d603b406d8077069625bc2db837d12da0d841d1800907d9043603c864b0d8e259a080c031028a040408186ef006211c4257807911c6101426387830e36387447290a9063a1c9c46f8d290299040e3668030820323c406ec14500630b44018407f823201fc7ed404b81ba03c2018ca2911de00c45178079009629045068a1c809728743748a2912ea23bc0188a2f108a211c03c843d019204fc4b98795064a1f4401b8661142500c647782fd0096290418f813f006225ca025c27d143a0bf408b884700f20c7478583d912ea13f426184c50d2e0f5c064804b0186213451a40e18966352a068c2250e4d0326064814511d9033e202847712e903261688a36816f096c05b80b8818b369c0628cfd039a32fa062c1c903aa359a05fc0bf1b16364c2fa8d94817f02fc30385fb1b2d02fe0678d8c81732f64301860f1bed02de2fe86151be502c61158278814709746628caf041e328204fcfa10e51026e0558a5a80b3171402c408780e6407a041c11705c9016610e8abb07fa2b0a026ca81159605d4552400d9dda0514006404b8cbe03d435b403b8286262201cc16b132605ac5268311151900ce02c894a8027052c5404009814e0382001c301000609dc0098f310146032416886ef067e0c0c15280090e2a17bc0198a83154e2a6456b894d1146229c13d8a0d0cda1a7c0398261106a1b8c03d87470e961d243f187250fb6067c264829f02ba16fc2e084291c5d00ce01d8033028a2492019c0b10d3e05143368173122e3c2413082b10e961d2439887db010613244a285b70072021449c803300ee130c0898bce806725244a08085017224e403b81568013000c13b801306021bbc1688f310192002401989cd11ae27744eb804d140100ce457814502c22332004c013000609dc18086ef067e0a94181884d05a23cc408880a309aa032400484c308fe026c0658103013e001c01984cd010e0bb463e886700e609840254087951a220c039826102e6012e1038fcb177500ce0438033028a242c13082ed000100ce043814502c200cc02540098dde02dc0628009124229b405f8a9480131bbc05b80c500120584542891314ea29f4025883508ea01ec3a3874b0d62158439884b5086e020c5398349065229e2062caa9125a2a34550810d14dd02de04380b70dba012c0a2891d123e242c1ff86f2816f051405b40bf85da01ec0ba40b782c22462043c0c502ca1b74025c173026609840b6401392b60b440098162807315b42a3401380061bbc1688277060203240258013164600e40438145135226144c6804d809a283201cc8b702c222ea009c039010e0514009804d1309021e0a28992807300e445b88bb009b0bb403d404b85a2012c0a1813f125a253c49084cd122601ec187404b9646050c771810f027e1a6c4818921099a28fc489403b828a2552009c98d002625f201cc8b51172004e0b9813080070c0406482d10006004c0518137009600e44e789ff11b627644ef8a0d0916021c503403988d60b44468803b0071012e36c8f2f00a500ee168803b1246275c4e389d508f2122c2c8828080770b4401d89fd139a056c0b8403b896611e424584c7010e1e0c38d8e1d13a2139c140403985a2233c46b88d90fd21f9c46688d3088e12cc37089b705da164404388d511ba1f4402688ca8027)))) (q (q (ReplayFast.packedGroup 6 0xe619d832f0672000c004807914363f441688039139a2a0c13480131b0a1114141805514de29b46b7830505520b045218d13047e350201cc0790dc2051448b400585fa0012019d0170065001619c81250006002402d8039000a3f444f082a3207e32aa02dc039000a3f44001800906720cbc19d8b45172a015616882870ca2046405a4039800a000c007850120e2005c09e40058036016c7e88019000600240568339065e32c45a2812513c20a5c14d8cbd000a3c9400d832f06721b647e8801905a2000c00486890cce02d439d80390a9e030449f8141131e007405140058672000c0048fd1053632f414b832f168a1a240028ccb197633dc160861300aa24ba002c003001224fc07a80048183332c67b8ca90c26064c05e40b581562f9a056c00300120ce419d8cb1172a049414b8b6518f502ae07d8141202d019e5898b150955016e02d80031c66048c094800f09e214042c4866912123cb409e405b865e000c02d8066814b26ac051c595133d019e0928afb15f200c202dc01b000600247e88339067600641688159024a3e8400784f10e76014c6dc850b193900c6719808f024604a45a8402b806200ac1f883f9158500c61fd840108122af2015cac907fe2afa013c50b193a316a010c1f70e52002200cc0210676008419c80210032208c01382fd00420cbc001800910be21740a8814f104603c40a98067109e4224127402790de0b4443380030012054c0a880d30dc201e41418b2310ba217c3fc884e803300841978031004e00ac01082d100060024284850502a6053c27b815500320bf4413827b196204a409185ad0b660efc59186ab089a113a00cc003001205640aa814f05a2054c17e8019110609ec0528cb0803329c40a88153049e000c0048505029e006427b805b0146054c0a78151168a0aa46548f4919410296538815102a6093c282814f003213dc051c5ad0c3e3f2c364405b800600242828153029e13dc0aa80a48063009c015802105a2000c004850502a6053c0a884f702aa00c402d81590146215c17e885304f602966588cdb0b660f1426c8cd480b700c4013802b00422084681827b05fa209a018c32f0041009e010832f00560b44013887710f6000c0048153029e00640a8882502b2028c428824f14e2176443e86dd1f9603c2013c02b05a2000c004850509ee16b40a9814f10f6009c491859300b500ae19c8020804f21dc49186e110f50086284814f0056006427b81550042009c01884bb136a19a414e40318de2009e00180090042054c0aa80ab05be02d4282814f09ee01ec05680a5004e00c45338cd10396394415d40ad80060024010815302aa02ac16f80b500f6053c0568c04816b0bc41758888815b054c0a7800300121ca427b85050dde16b2055c021000600242828153029e13dc05683330e5216b43778153029e000c004872909ee14142d983c507ea02ac60282f109b22292056c333000600242828153029e13dc39490970b5902ae001800902a6053c03d833318090296052815302aa0b7c0018009029e0544413815919ba328c1548872814b054c0aa82df000600240a78cd102b2209a018c0270042000c00482eb029e00ac00c82c119ba0cf414b8031136a3222013c021000600241758153029e00ac00c81551a8e32cc14b8c69067a299c4da807a804300844278027064621c40528079000600242828153029e13dc43785ad0db61ca419b80c4804f00844278c1b10be029400180090a0a054c0a784f702aa009c05582bd058233440e585ad057502ae010884f1836217c05280790006002428284f710de16b42c98d34804f00844278c1b10be029405640218042009c42f831d1e6d009e0fc80a5016900860fc80270042203406080ab014a01e400180090a0a054c0a784f710de16b42c98c14814b21bc0018009004e0084052884f0192217c79b831d10ba203406080ab019605cc41140cb82a6053c0a88c171832072460740c980060024052884f02a6054417781a31a0a208c0b9885c814b000c0048153029e006401382750e5202941e2841907ea219c1fc840510c6123443040b5909e000c00481a3015b01e44378003001214140a984f71ec1029e5438013150501e63fe82d1150101d600d81531d8100c603d8dc6805b2784658829b197900a60ea8cce80470c74799401b805a008c00180ad0062044477f801b0dd201d405a880104f1006e01881110006006c01680ad09a200a406584c5014900b6011800320ae13140168117015a09e477f803185a2216c25687e4805b02b41a183451c1a189480540238006006c01480a500f20b440018009015a13441a185030a0e131470680230dd200b435580cb1d6a048422080a6805b0bf408b80ad000600b40148031063a3bfc061403185fa045c0118343098a00b401884c10fc100c605684d10d0a19e47d7402380460a0c17e88431f4a00c2011c079098a000c00480ad09a2006c016802909ea008c7d380c90196048c0b78728819313141a1834700f20f3c05a8023005a000c0568e0d05a2002426883450ce204240ff80a790b6029a05ac0ad09a20444065813b064a0f7c37d4079800602b42688503068a00a427a80230b6616b42628eb3016a1bbc03c80c10222210c06540b5815a10342ed8bfa81533304666829b1899029e00d802d0052008c40a88171032) (q (ReplayFast.packedGroup 6 0x714625402b89a2127424c84cf005621045b7806703922d02069cc79038631b2048c52302c201d40488123024a04a406984d30f52397a069c2fd0a46058403a857d0afe02c4002863100260b44197844d051206c43448027025e13645f340af8de202bc37780d300060cf4057833b0dde1a3c0a38b05078a0f2c0cf86910d02013c03581978d92113a0c6c2f105d6265a0a0c1c3169d02be19e833b0041007600e893f0282065a04cc4210131026e04d897d015e2682089c119022603b20bcc0ad0019040660183d7020101661f7802b07d60162005c48b001610044f841058b020d7a04cc02b013204140e681d5196d04166af81c919e1027e17880a280370b4400d40258396307200bc025002e187203bce53000501c60018179013d006e00d80a280ab14ac1e581a88037000c00981050046063400981050046000c0ee825f00361bbc0ad8077028a01c448680550e8a068c811415b80263d345378a8305de056a061cf2b14dd008e7858111000603ec18e802307ae030a082c0131099006e08880190dd61e541928e75020a006c3f041dd85a2138452141db8256011409e41d98332390a018c03102b902ce05980028383194c0e040958c4e025202fc33900bd022633c808883af006407341cb839230420e0c2dd167d06fe0df8b071632074c58741bf837e073c0ea8b5c837f2dd40e88b54837b06f46c641bb837e07040dd8ba8838307440e98bac837f2f6c5d981cf17e106f60ea8cc681f30e8c2d280f8837707545e840938c8a024c31f418385a6060a0dcc6530d5504ee3728102815302a409d8c71053231e209dc297161504be09d812e836f32fc63782a31ad106ce6678c7b0546367a0d8c0130d1203020d4c64f2055041e6b68c7a804f009c66d81071b7504ee09d8cef0536334a09dc2a3052e36ba097cc7f18a60a6464a40c1818233cc66a829b18a903060608db3052e325a083c2a3190d030614c82a3190102fe166818e817308ac1148fda80cb2e6c5d5405b803202b2009c05b000a0b440098019015a028a02dc06505a2244c4e680bf0145004e18180131b120b44051800304be0a92009c06505a2244c16880650172016c00989cd017f01cc05f40138172016c1688065150600640d48012817f000c1688065139a099c08882fd06720cbc09c80bf164603048448bd2817f01941688a6d14de290c1828c7d025d02e603282d11dbd019617e806480ef051448540658286016c03286d900e20c943ca813b020e051436c8445122e1b8403c8b230bae3c8a038cee7028a1b7448b406580b6019400c8077028a243447b890b060a23dc001825f1b11019602d82fd017205144868003122e242c0328079119a099c038891906123622038c6ef00060c9416788f700e21d1205cc47108f2244202dc2d100b62612026c587009902de05f80b70c1202e20d7c10903fd06b603d8b7c83530c940568004834b0c740564133838204ca098c1c117ad03de0e081308063070401840b1838203da004c1c10161000e001800880af070402b41a1838239da038c1c100e1030e0e080c2833f0704523419983822d7a07fc1c101fd02ce0e080b2812307040484197838228d20cac1c112ed064e0e082d48323070466c418f83822d0a04bc1c1012d06360e08fa0831707043a1418983820f1a0c2c1c10779060e0e09032830307040db417d838241520bdc1c11bf905e60e08fba827b070409e417783821b4a0bac1c1161105c60e08f4282df0704779416d83823ada0b5c1c11c6505960e08dfa82c307d4004415d83c20022043c1c104f101fe2d4800880eb07042d9404d838206f200ac1c105c1002e4918015113e002c18d8eed12c60c9c03f80ad1296116c234803d0092108401589fd072a021a005caa500f201340058eec809b0584569800300120bbc03d801506420c8c0be89a480170584569800300120bbc03d8015113e044477f80ad1592002c561401580f2252c776816100060444026831d0f9a3c547858107018613f400a8074809b0584001800915a60bc403d889f154a0134506815d00350586001800905d20bf403c8aa504f6058452f830503460b0c3a9874919fe0ac20b0c94b05fa2a9403c8ad3113e10f456580771dd905761928ad482b701ec6ac415785d60bc4555414d853632c20a5cd9118ea0a8c66341478526051c0e281c3161d051e5aa81c9160d04de1e280108267011409082850b9904c604782d516bd04b64c28a85062a29b208fc07b1bc9046e0938fd880ab015448641159baa33840e88d788037006c54b411380363cfa00fc01b003d043e00d820a821b006c622410980361ec2081c01b07c1022600d80888203006c5d040fd803634b207dc01b07b103e600d836a81cf006c07340f5803603e2078c01b1e4903b600d811a81d7006c13f40e18036045206ec01b0739036e00d850c805f006c01740d3800616c2068cf51194500460688ce3002235ea068c0d1039e07546c940d199ee074c66440cf838a2e9a065c003112503266748cfb03a6333204fc003013e0022062c50109e6000c2d940c185fa0b445378a85061229b205ac2fd1c7902b604e80a100a3006c02840a595de2cec5c18af481473b840a1805b828a22da02ac2ef122d00e677182ef02c5007600e80a4800b05a40028003001201e450d8fd106720cec01c826b1b35) (ReplayFast.packedGroup 6 0xc401383c5024a0cec094804b009a070c06f8cf4809b0cec00981b300aa041a025c16900060ce40188027078a0494007833b002606dc34480628063003c19d8b9500622e5a015c03d011600aa024c119116100c6007833b172a071c621400f82ba0ce405a832f0676023c0c1840f00260b4417e8125024605ac007806d09e2140474280bf00621a24224823b0c7e2bfc00280530356021456d4031801e13c47428125002602a409d81d115f62be401840398a56041201ac64d2055004601a80030022000c72986d9081e19c401c80030032040c35080eb1d9211142eb84a91e020ce42a78049090e02b404281968093062c0ec8139032d00e600c80391e0201240bc8004807300e43708f010092001400c80ad02c501260018035002100e601a86d9000600e4008c077002100e6001840f0d421254002803903120ce42078e17000611142c18f010ca200ee00c8013001e02b46588ee504f63b8a01cc40f1c2e000c25084d3067219447298126806b000c36c8445026a103c25484a1092a3c043388e17004e006405280350d2a0ce40b880e50ca200e400980e1024a03040548617001900d601a80268073169408140118db2103c22285831c2e04c436c840f0952125400881d702550046780807b0db2385c0c68f0100f61b64338803500360044757809880233c0436c8e17003600440ad86e1007500d678086d91c2e01ec00c80a1013a014401c401182ae01e2005c33b00060cf402580fd009e0044047803d01fe131403b800b163606fc0598193003e0cd403e808500c2048420a8d5d02c6021420a844f01c600d41a9815905e20e3c0688136806b021420a80a28023000c027833b00960cf403b808f0016004401a832100e203f400f8045053a02bc026807900ce0124378868f016e3c6c6b140af86762ff407d4071867a0cec008804f00ee002c047803506421c2201ac00300e2059478b40118dde1ba4378833b00960cf403b800300160cd4343868f107a02bc0b1803505e2004405e859319ca0a646d240af8676256409680110075013e19d833d009601dc010404b804e012c00c83350159012e025804e80d701ac74089a280d7050c09f8946809f39fc057404b82960cec19e8e3d021a009c38f83c51c9e126c2508153008a040473f83cb00061b6437886ef0d021a44347804f033e113c035804a8297009c1e68d5d1c79043673f800a819318bc3108fe70219002e0058ed706760cf4005864f019238a409584c30e12002c22480ca8193002c0aa833d067600840578027034a0a3478d400b82aa0cf4001833b0016009c0648b05015e051c0888285015a194c83a40c98006002c04b80c9004e131419d87e10006002c04b8027098a0cec074812a8193002c01384c5000610ac0a580af012e03243a08455029b38f416e82848297009c26284d502220efc80c844281930f2c01340b183720a1204bc4a9093a128c24b82db012d00d60648d98802306ec0088035033a066c66586b51999002e19d8003067a008404781bf16361b64168868f0dd21bbc0e0818f05b6052c262861d01fe01248138d630096002c058414b800635740c280e910921f82064c0c903aa07446c0413d89261314396413b827604f46db8297193104f61518299190504ee67d8c570536335a093c125002600c4093814d13c1049e0188cbc80f3006c03c412180ba0184127804d04ad045600c86650cce06bc1b780da8217042c5d68bb7052a2eaa085c10b17ca0a7c5f0410b85220a645fa40fd829e054c01040e1878a11ea058c115037a074c0e78cf0814b134c295813b0321011e02381a0811b06b459081d51711018e03181d880cb376c43a8dcc80470bf4011402b80ba00ba013c091004e0ce419e8e7f000600ac03284530922128c74781db0256001c14980450392068456c80cd15d500ae0018199004e0ce4199833d1cfe123c26a84cf09361274268800703b63dc401580830c4a09d400d80a505d625ec5264065800605f4013833906660cf4032804501ce3f1c058847b0c72138c046816d05bd03161788162811b001c001818d0035019601383390666000c23d8275168e3f240138339000611ec0588017033239fc032801b051e0a72013c00308f6006c1688019004e011473f8003027a0234057833501cd02360018027024a001c178833f011a0c740b1408d804e049400181270242031473f8045027a001c19f81470c3a2c140468e5f00720c9435540d39642073c5b14027804e38f417e800308f61c7c377833e819f33cc0a581c31ac1009e013809183b2000a033c29d0035009e0018e7f004e051c5828017033202c423d801b1812019605880190a56406c345807509863cb40708e5e804f000c0cc80191cfe0b4419780570162009c80d868901e2061c0cb4027800602c400b82fd051e015c197833b000a004c1688199003239fc0328027030e0244364844f0176039407e40658006019473f806705a2048c094832f113a38c42bf857d1cbe1a242268adb089d019600180cf1cfe02c4032800302c2034c0858bcd03862f720b0c2fd0026000c15182990512319c054406585fa0194009412f98b2042c5db4065851202a406c8064819f000c73f806782c204bc033810b019e2ea20b0c1610346042c61341a3978e070c5e4416198a2042c5d6412f839e07247944067989a))) (q (q (ReplayFast.packedGroup 5 0x994002802d1bc2007c168811f0c5600641ef8f0708460ebc1b8802b19ca00841258095167205d41e08069006d00ae002802d1bc23a4c002801f005a3784168811f0c563c1c00c83c1049634940458d7d0a3e370c6aa81fd07be0ebc07e803100ca2fc4024802a8063001400f802d1bc200646be8043006100de3da8dcc805b00140168bf1003203646be402d800a00646be82650b6e00b40018041029e00ac0458047176a0ea4458904f06420142016c003000a00b400c80211afa03f400f8037048200c402e802b01fe00f408c8f710816395a01bc005005a007c04580211afa2dd45bb818102ca03dc752811d193603fc018c0d917e1007e002803117e2007c0028dd501be35f2018c00501e500b6002802d04ca35f2016c005005a007c5f8402d80de001461a80cd17e1007e002833d01ae047a00cc005067a0b4408f4013800a004c0b7801f08f605ec5828147077e15f408d401380320014295816f002600b400f8b05006e00140b78b050a56004c01680db0c9a04cc1e68074805b0014217814702a6160406d4013800a004c02b83c5083205bc00f8c0500f6051c27f84f9008a14ac08485630c86152c04e868b0036043c0624013800a05bc295801f160a051c01b8075006213ec27f80130cf21a1401d809d005900ee27f84fb1bc6032201bc57d0afe046a018c00502de007c0a38b050a5601d41df811b0c9a006406d40138c6a13fc02b8089013a004a00fcb470b0200e4343801e802713ec009802d81ea406a00fc005213604c2009c17f019100460028b8a801f001436a8e4e800b05a40928011001e006419d801300060ce419782fd003e044402d80f11c023f6c0138005006e022c01681290d1234bc049844c803f00c4092803b12ca000c00f801305a2012c2278159025d00c6092803b12ca0ce400180110062004c16880bb04ce05640258ccc80770bf419783390006003c00982d1207e3b8c227815904ce2e646624035807e021403e80e31eda045421f401f824a00d400c86890672000c19782fd003e40fc04880850356112401d83c500c500ee17e832f0006004401882d10ff602ac01d4035865e00d400c8965003e012e00982d102c6197c0354035801e004c0018339197a00d401383c5019e012c06f80d51851012e01383cd007a004400c802b13920bf40918f6d01de397c058401f807a007c076811320c100d658f814116c10046018832f002100c60b480310676004c092804b067203640d9403180060cec0098169024a04a409183390062009c295889d009a0efc1e58aff006a12aa026c055004d012e025833b00262ee45d182a31815012e0b480030672) (ReplayFast.packedGroup 4 0x126c35286a902f6009401a8021003640640024025803e009c2628003000e045c00981951aba00f402286d511f1008602980730065004e0018077003e008419980270026106400383c500821364854802502a220b443b885702e6010a012c01f0042009c20c8007098a000c03b83330026045c1e2804109b2011c18e90a90b4203e4063809b01be0092010c0270832001c04e80a1098a357485485a5007e23e4016802b01d23b64312863301ba059c7f3802e803f01dc00f833300420b440034021807623e40af802a800300040148037004100a60148fd4800300040148d9a808b001c03b800305b20ccc0224005800a042a024c005011900060028000808f001403d4045800a3012021c0050101010600283f4807f0014801403d800a3f3201dc0051e6500c600287be80430014675401f800a008200dc01b014d001e0028003003e00c403d800700ee002c6758c05000238f401bc1d10031001e002833d003e000c003803181860bc41758aa6803f002c00280310006007c1778006803f00c4001801f05e205144864031828a24c40a2800b0006245c175801e805b001419f402983a600a2015c0050105007e00280068027001403f8c051322106400f8013012e053200fc00501a606b2009c005003605c43df801320b9006600280191afa)) (q (ReplayFast.packedGroup 3 0x1c001828300460026062801a80030b440038117000a01dc001800921522d1c00080110092023c0d3819302ca140400b805e80130b4403b8003001e012403b8003001e0014168800102920ccc0038153002600246ae80e7001a058c2c9809f003100260028003001204f2009c0770006003c00282d10002052400984c5010e002405c8059003a37d2009c00305a201dc0078001066600140478011000e054c6ae801501ce08ac00681630b2637d406a8c48801f0b44003800502a601dc00180270b02065401c84c5034a032c6ae800f05ba00c4051400585a2007c01384c500ee000c0098195000e045c6ae803d077e) (ReplayFast.packedGroup 1 0x5800500060b440038001008e003418d81b5005a05dc05c8edb0011003600082d1008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25099 : (runProg 6 (evenMask 217) (s25099,get4 s25099 0) p25099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,(R Z5411 u84 84),Z1152,Z1152⟩,⟨(R u8 Z2065 8),Z6870,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2849⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4528,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,(R Z5643 u90 90),Z1278,Z1278⟩,⟨(R u107 Z2273 107),Z7242,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u43 Z522 43),(R Z4973 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 (R u78 Z1559 78) 96),Z6296,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u113 Z2515 113),Z7489,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5234,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1866,Z6600,Z1866,Z1866⟩,⟨(R u113 Z2714 113),Z7658,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4258 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,(R (R Z5441 u90 90) u126 126),Z1168,Z1168⟩,⟨(R Z2099 u72 72),Z7103,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2868⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4696,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1326,Z5738,Z1326,Z1326⟩,⟨(R u109 Z2323 109),Z7399,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4997 u76 76) u91 91),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u96 Z1606 96),Z6346,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨Z1042,Z5293,Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z6762,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2763,Z7697,Z2763,Z2763⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1188,Z5502,Z1188,Z1188⟩,⟨Z2203,Z7158,Z2203,Z2203⟩,Z2890⟩,⟨⟨(R Z347 u72 72),(R Z4932 u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1477,Z5823,Z1477,Z1477⟩,⟨(R u109 Z2360 109),Z7423,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3232⟩,⟨⟨(R u16 Z784 16),(R (R Z5034 u76 76) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6428,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2591 49),Z7574,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3559⟩,⟨⟨Z1095,(R Z5336 u84 84),Z1095,Z1095⟩,⟨(R u70 Z1982 70),Z6801,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2805,Z7771,Z2805,Z2805⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4434 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1207 8),(R Z5579 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2234 107),Z7206,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R Z4953 u76 76) u90 90),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1514,Z5994,Z1514,Z1514⟩,⟨(R Z2485 u80 80),Z7455,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3278⟩,⟨⟨Z905,(R Z5207 u84 84),Z905,Z905⟩,⟨Z1784,Z6488,Z1784,Z1784⟩,⟨(R Z2654 u60 60),Z7621,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3635⟩,⟨⟨(R u70 Z1129 70),(R Z5372 u84 84),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2038,Z6830,Z2038,Z2038⟩,⟨Z2833,Z7791,Z2833,Z2833⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4120 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,(R Z5418 u90 90),Z1156,Z1156⟩,⟨(R u8 Z2069 8),Z6875,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2853⟩,⟨⟨(R u1 Z206 1),(R Z4546 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5649 u90 90),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u45 Z2310 45),Z7257,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4978 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1585,Z6304,Z1585,Z1585⟩,⟨(R u113 Z2519 113),Z7500,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3437⟩,⟨⟨(R Z988 u91 91),(R (R Z5245 u90 90) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1877,Z6698,Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7666,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4278 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1176,(R Z5449 u91 91),Z1176,Z1176⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7116,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2873⟩,⟨⟨(R u8 Z307 8),(R Z4704 u126 126),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1371,Z5746,Z1371,Z1371⟩,⟨(R u109 Z2327 109),Z7407,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5004 u76 76),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1613,Z6366,Z1613,Z1613⟩,⟨(R u113 Z2552 113),Z7537,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3519⟩,⟨⟨Z1065,Z5306,Z1065,Z1065⟩,⟨(R u109 Z1930 109),Z6781,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2776,Z7704,Z2776,Z2776⟩,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4356,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1192,(R Z5527 u91 91),Z1192,Z1192⟩,⟨(R u43 Z2213 43),Z7169,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z351 u72 72),(R (R Z4937 u76 76) u84 84),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1493,Z5843,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7429,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5045 u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z6438,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z7580,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩,⟨⟨Z1100,(R (R Z5341 u84 84) u90 90),Z1100,Z1100⟩,⟨(R u70 Z1987 70),Z6809,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2810,Z7776,Z2810,Z2810⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4452 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1214,(R Z5586 u126 126),Z1214,Z1214⟩,⟨(R u107 Z2239 107),Z7218,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4958 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,Z6012,Z1519,Z1519⟩,⟨(R u49 Z2495 49),Z7459,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5211,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u107 Z1819 107),Z6570,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z7632,Z2666,Z2666⟩,Z3654⟩,⟨⟨Z1134,(R Z5386 u84 84),Z1134,Z1134⟩,⟨Z2046,Z6848,Z2046,Z2046⟩,⟨Z2837,Z7796,Z2837,Z2837⟩,(R (R Z4060 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4224,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,Z5425,Z1160,Z1160⟩,⟨Z2081,Z7070,Z2081,Z2081⟩,Z2857⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4644 u126 126),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1312,(R Z5682 u91 91),Z1312,Z1312⟩,⟨(R u109 Z2314 109),Z7263,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4985 u76 76) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1589,Z6316,Z1589,Z1589⟩,⟨(R u49 Z2523 49),Z7507,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z995,(R Z5257 u91 91),Z995,Z995⟩,⟨Z1883,Z6736,Z1883,Z1883⟩,⟨Z2748,Z7676,Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R (R Z4306 u84 84) u126 126),Z35,Z35⟩,⟨Z1180,Z5460,Z1180,Z1180⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7139,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨Z320,(R (R Z4921 u76 76) u84 84),Z320,Z320⟩,⟨(R Z1381 u28 28),Z5791,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2331 45),Z7412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3171⟩,⟨⟨Z750,(R (R Z5010 u76 76) u126 126),Z750,Z750⟩,⟨(R u96 Z1653 96),Z6404,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2556 113),Z7544,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨Z1076,(R Z5322 u84 84),Z1076,Z1076⟩,⟨Z1944,Z6788,Z1944,Z1944⟩,⟨(R Z2784 u126 126),Z7711,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4374 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,Z5541,Z1196,Z1196⟩,⟨(R u43 Z2225 43),Z7193,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z360 8),(R (R Z4941 u76 76) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1500,(R Z5858 u126 126),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7435,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5052 u76 76) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6446,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z7599,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩,⟨⟨Z1108,(R (R Z5351 u84 84) u90 90),Z1108,Z1108⟩,⟨Z1996,Z6820,Z1996,Z1996⟩,⟨Z2818,Z7781,Z2818,Z2818⟩,Z3876⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4466 u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u96 Z1229 96),(R (R Z5606 u90 90) u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u43 Z2243 43),Z7227,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z459,(R Z4962 u76 76),Z459,Z459⟩,⟨Z1537,Z6134,Z1537,Z1537⟩,⟨(R u113 Z2507 113),Z7475,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨Z936,Z5216,Z936,Z936⟩,⟨Z1837,Z6582,Z1837,Z1837⟩,⟨Z2681,Z7641,Z2681,Z2681⟩,Z3684⟩,⟨⟨(R u70 Z1138 70),(R Z5392 u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u8 Z2053 8),Z6852,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2841,Z7834,Z2841,Z2841⟩,(R (R Z4070 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4240,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R (R Z5431 u90 90) u91 91),Z1164,Z1164⟩,⟨Z2089,Z7086,Z2089,Z2089⟩,Z2864⟩,⟨⟨(R u65 Z239 65),(R Z4668 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R (R Z5700 u91 91) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2319 109),Z7288,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4990 u76 76) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1593 u32 32),Z6334,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2528 49),Z7513,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨Z1002,Z5267,Z1002,Z1002⟩,⟨Z1887,Z6745,Z1887,Z1887⟩,⟨Z2755,Z7683,Z2755,Z2755⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4318 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,Z5495,Z1184,Z1184⟩,⟨Z2178,Z7144,Z2178,Z2178⟩,Z2882⟩,⟨⟨Z343,(R (R Z4925 u76 76) u91 91),Z343,Z343⟩,⟨Z1466,Z5798,Z1466,Z1466⟩,⟨(R u45 Z2337 45),Z7418,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3181⟩,⟨⟨(R Z774 u80 80),(R (R Z5027 u76 76) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z6418,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u49 Z2576 49),Z7569,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3551⟩,⟨⟨Z1090,(R Z5331 u84 84),Z1090,Z1090⟩,⟨(R u70 Z1973 70),Z6792,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2795,Z7729,Z2795,Z2795⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4404,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z5564 u126 126),Z1200,Z1200⟩,⟨(R u107 Z2229 107),Z7200,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2952⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4948 u76 76) u84 84),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨(R u16 Z2455 16),Z7442,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3264⟩,⟨⟨Z894,(R (R Z5195 u84 84) u90 90),Z894,Z894⟩,⟨Z1779,Z6460,Z1779,Z1779⟩,⟨(R Z2649 u60 60),Z7604,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3613⟩,⟨⟨(R u70 Z1124 70),(R (R (R Z5361 u84 84) u91 91) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨Z2822,Z7786,Z2822,Z2822⟩,Z3882⟩⟩,⟨⟨⟨Z161,(R Z4496 u91 91),Z161,Z161⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5633 u90 90),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u43 Z2249 43),Z7236,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 Z492 78),(R (R Z4967 u76 76) u91 91),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1545 u14 14) u32 32),Z6174,(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u113 Z2511 113),Z7480,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨Z959,(R Z5223 u91 91),Z959,Z959⟩,⟨Z1853,Z6592,Z1853,Z1853⟩,⟨(R u49 Z2700 49),Z7654,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3715⟩,⟨⟨Z1148,(R Z5398 u84 84),Z1148,Z1148⟩,⟨(R u8 Z2058 8),Z6857,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2845,(R Z4088 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,(R (R Z5413 u84 84) u126 126),Z1153,Z1153⟩,⟨Z2066,Z6871,Z2066,Z2066⟩,Z2850⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4534,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1279,(R (R Z5645 u90 90) u126 126),Z1279,Z1279⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7244,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u43 Z531 43),(R Z4974 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,Z6298,Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z7490,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3399⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5239 u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1873,Z6620,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7659,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4262 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,(R Z5443 u91 91),Z1169,Z1169⟩,⟨(R Z2100 u72 72),Z7109,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2869⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4701 u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1327,Z5739,Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z7402,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4998 u76 76) u91 91),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u96 Z1607 96),Z6348,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R u109 Z1918 109),Z6763,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2764,Z7700,Z2764,Z2764⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,(R Z5516 u90 90),Z1189,Z1189⟩,⟨Z2204,Z7159,Z2204,Z2204⟩,Z2891⟩,⟨⟨(R Z348 u72 72),(R Z4933 u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1487,Z5828,Z1487,Z1487⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7425,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3234⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5037 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6430,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7576,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩,⟨⟨Z1096,(R (R Z5338 u84 84) u126 126),Z1096,Z1096⟩,⟨(R u70 Z1984 70),Z6803,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2807,Z7772,Z2807,Z2807⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4442 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1208,Z5580,Z1208,Z1208⟩,⟨(R u107 Z2235 107),Z7213,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2971⟩,⟨⟨Z406,(R (R Z4954 u76 76) u91 91),Z406,Z406⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨(R Z2486 u80 80),Z7456,(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R (R Z3290 u32 32) u60 60)⟩,⟨⟨Z906,Z5208,Z906,Z906⟩,⟨(R u43 Z1789 43),Z6490,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),Z7622,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3639⟩,⟨⟨Z1130,(R Z5382 u84 84),Z1130,Z1130⟩,⟨Z2041,Z6833,Z2041,Z2041⟩,⟨Z2834,Z7792,Z2834,Z2834⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4200,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,(R Z5419 u91 91),Z1157,Z1157⟩,⟨Z2076,Z6883,Z2076,Z2076⟩,Z2854⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4548 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5652 u90 90) u126 126),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2311 45),Z7258,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4979 u76 76) u90 90) u91 91),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1586,Z6306,Z1586,Z1586⟩,⟨(R u113 Z2520 113),Z7501,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3439⟩,⟨⟨Z990,(R Z5247 u91 91),Z990,Z990⟩,⟨Z1879,Z6700,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7673,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4288 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,(R (R Z5452 u91 91) u126 126),Z1177,Z1177⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7117,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2874⟩,⟨⟨(R u8 Z308 8),Z4706,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1374,(R Z5748 u126 126),Z1374,Z1374⟩,⟨(R u109 Z2328 109),Z7408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5005 u76 76),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1614,Z6368,Z1614,Z1614⟩,⟨(R u113 Z2553 113),Z7538,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨Z1067,(R Z5308 u126 126),Z1067,Z1067⟩,⟨(R u109 Z1931 109),Z6782,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u126 126),Z7707,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4362 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z5531 u91 91),Z1193,Z1193⟩,⟨(R u43 Z2214 43),Z7189,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2916⟩,⟨⟨Z352,(R (R Z4938 u76 76) u84 84),Z352,Z352⟩,⟨Z1494,Z5853,Z1494,Z1494⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z6440,Z1742,Z1742⟩,⟨(R u113 Z2613 113),Z7584,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩,⟨⟨Z1102,(R (R Z5346 u84 84) u90 90),Z1102,Z1102⟩,⟨(R u70 Z1988 70),Z6812,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2815,Z7777,Z2815,Z2815⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4454 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1217 8),(R (R Z5587 u90 90) u91 91),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2240 107),Z7223,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z446 65),(R Z4959 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1524,Z6110,Z1524,Z1524⟩,⟨(R u49 Z2499 49),Z7460,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u96 Z3299 96)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5213,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u107 Z1827 107),Z6574,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2668 124),Z7634,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3672⟩,⟨⟨(R u70 Z1135 70),(R (R Z5388 u84 84) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2047,Z6849,Z2047,Z2047⟩,⟨Z2838,Z7807,Z2838,Z2838⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,Z5426,Z1161,Z1161⟩,⟨Z2083,Z7073,Z2083,Z2083⟩,Z2858⟩,⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1313,(R (R Z5685 u91 91) u126 126),Z1313,Z1313⟩,⟨(R u109 Z2315 109),Z7264,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4986 u76 76) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1590,Z6326,Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z7508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨Z996,Z5263,Z996,Z996⟩,⟨Z1884,Z6739,Z1884,Z1884⟩,⟨Z2749,Z7678,Z2749,Z2749⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4310 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z5462 u126 126),Z1181,Z1181⟩,⟨Z2155,Z7140,Z2155,Z2155⟩,Z2879⟩,⟨⟨Z340,(R Z4922 u76 76),Z340,Z340⟩,⟨(R Z1382 u28 28),Z5792,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2332 45),Z7414,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3173⟩,⟨⟨Z767,(R Z5011 u76 76),Z767,Z767⟩,⟨(R u96 (R u92 Z1656 92) 96),Z6406,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u113 Z2557 113),Z7545,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3545⟩,⟨⟨Z1077,(R (R Z5327 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1955,Z6789,Z1955,Z1955⟩,⟨(R Z2785 u126 126),Z7721,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4378,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z5559,Z1197,Z1197⟩,⟨(R u107 Z2226 107),Z7194,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4944 u76 76) u84 84),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1501,(R Z5864 u126 126),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7436,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z6457,Z1768,Z1768⟩,⟨Z2626,Z7600,Z2626,Z2626⟩,Z3593⟩,⟨⟨Z1110,(R (R Z5352 u84 84) u91 91),Z1110,Z1110⟩,⟨Z2006,Z6821,Z2006,Z2006⟩,⟨Z2819,Z7782,Z2819,Z2819⟩,Z3878⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4470 u91 91),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1231,(R Z5620 u90 90),Z1231,Z1231⟩,⟨(R u43 Z2244 43),Z7229,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z469,(R (R Z4964 u76 76) u126 126),Z469,Z469⟩,⟨(R (R Z1540 u14 14) u32 32),Z6136,(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u113 Z2508 113),Z7477,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u96 Z3310 96)⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨Z1838,Z6584,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7642,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩,⟨⟨(R u70 Z1140 70),(R Z5393 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2054,Z6853,Z2054,Z2054⟩,⟨Z2842,Z7837,Z2842,Z2842⟩,(R (R Z4072 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4246 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,(R Z5435 u90 90),Z1165,Z1165⟩,⟨Z2092,Z7092,Z2092,Z2092⟩,Z2865⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4672,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1317,(R Z5701 u91 91),Z1317,Z1317⟩,⟨(R u109 Z2320 109),Z7289,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z4991 u76 76) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u96 Z1600 96),Z6336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2529 49),Z7514,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨Z1005,Z5287,Z1005,Z1005⟩,⟨Z1888,Z6749,Z1888,Z1888⟩,⟨Z2756,Z7684,Z2756,Z2756⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4320 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1185,(R Z5497 u126 126),Z1185,Z1185⟩,⟨Z2195,Z7146,Z2195,Z2195⟩,Z2885⟩,⟨⟨Z344,(R Z4926 u76 76),Z344,Z344⟩,⟨Z1467,Z5807,Z1467,Z1467⟩,⟨(R u109 Z2356 109),Z7419,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3182⟩,⟨⟨(R Z775 u80 80),(R Z5030 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 (R u92 Z1664 92) 96),Z6420,(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨(R u49 Z2579 49),Z7570,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3553⟩,⟨⟨Z1091,(R Z5332 u84 84),Z1091,Z1091⟩,⟨Z1975,Z6794,Z1975,Z1975⟩,⟨Z2796,Z7732,Z2796,Z2796⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,Z5567,Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z7201,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2953⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R (R Z4950 u76 76) u84 84) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1509,Z5972,Z1509,Z1509⟩,⟨Z2456,Z7443,Z2456,Z2456⟩,Z3266⟩,⟨⟨Z895,(R (R Z5196 u84 84) u91 91),Z895,Z895⟩,⟨Z1780,Z6476,Z1780,Z1780⟩,⟨(R Z2650 u60 60),Z7608,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3620⟩,⟨⟨Z1125,(R (R Z5362 u84 84) u91 91),Z1125,Z1125⟩,⟨Z2025,Z6825,Z2025,Z2025⟩,⟨Z2823,Z7787,Z2823,Z2823⟩,Z3883⟩⟩,⟨⟨⟨Z165,(R (R Z4506 u91 91) u126 126),Z165,Z165⟩,⟨Z1255,(R Z5634 u90 90),Z1255,Z1255⟩,⟨(R u107 Z2269 107),Z7237,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 Z503 78),(R Z4968 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1547 96),Z6176,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2512 113),Z7484,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3326⟩,⟨⟨Z960,Z5224,Z960,Z960⟩,⟨Z1856,Z6597,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7655,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩,⟨⟨Z1149,(R Z5399 u84 84),Z1149,Z1149⟩,⟨(R u8 Z2059 8),Z6862,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2846,(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4114 u76 76) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1154,(R Z5414 u84 84),Z1154,Z1154⟩,⟨(R u8 Z2067 8),Z6872,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2851⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4536,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1299,(R Z5646 u90 90),Z1299,Z1299⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7246,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u107 Z551 107),(R Z4975 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1583,Z6300,Z1583,Z1583⟩,⟨(R u113 Z2517 113),Z7492,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3417⟩,⟨⟨(R Z985 u84 84),(R Z5242 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1875,Z6626,Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z7663,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4266 u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,(R Z5447 u91 91),Z1173,Z1173⟩,⟨(R Z2101 u72 72),Z7110,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2870⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4702 u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1328 u28 28),Z5743,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2325 109),Z7403,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R Z5000 u76 76) u91 91) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u96 Z1608 96),Z6350,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2550 113),Z7535,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3512⟩,⟨⟨Z1063,Z5303,Z1063,Z1063⟩,⟨(R u109 Z1924 109),Z6779,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,Z7701,Z2772,Z2772⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4350,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1190,(R Z5520 u90 90),Z1190,Z1190⟩,⟨Z2206,Z7160,Z2206,Z2206⟩,Z2892⟩,⟨⟨(R Z349 u72 72),(R (R Z4935 u76 76) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1488,(R Z5830 u126 126),Z1488,Z1488⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7426,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3235⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5040 u76 76) u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6434,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z7577,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3569⟩,⟨⟨Z1097,(R Z5339 u84 84),Z1097,Z1097⟩,⟨(R u70 Z1985 70),Z6805,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2808,Z7773,Z2808,Z2808⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4444 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1211 8),(R Z5582 u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u107 Z2236 107),Z7215,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z414 1),(R Z4955 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u49 Z2490 49),Z7457,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3295 124)⟩,⟨⟨Z907,(R Z5209 u90 90),Z907,Z907⟩,⟨(R u107 Z1815 107),Z6492,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2662 124),Z7628,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3641⟩,⟨⟨(R u70 Z1131 70),(R Z5383 u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2043,Z6837,Z2043,Z2043⟩,⟨Z2835,Z7793,Z2835,Z2835⟩,(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4202 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1158,Z5420,Z1158,Z1158⟩,⟨Z2078,Z7044,Z2078,Z2078⟩,Z2855⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4604,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1305 u90 90),(R Z5658 u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2312 45),Z7260,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z589 u28 28),(R (R Z4980 u76 76) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1587,Z6308,Z1587,Z1587⟩,⟨(R u113 Z2521 113),Z7503,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨Z992,(R Z5253 u91 91),Z992,Z992⟩,⟨Z1881,Z6734,Z1881,Z1881⟩,⟨Z2734,Z7674,Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z5457,Z1178,Z1178⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7137,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2876⟩,⟨⟨(R u8 Z309 8),Z4708,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1377,Z5749,Z1377,Z1377⟩,⟨Z2329,Z7410,Z2329,Z2329⟩,Z3160⟩,⟨⟨Z724,(R Z5007 u76 76),Z724,Z724⟩,⟨Z1618,Z6384,Z1618,Z1618⟩,⟨(R u113 Z2554 113),Z7541,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3522⟩,⟨⟨Z1068,Z5309,Z1068,Z1068⟩,⟨Z1939,Z6784,Z1939,Z1939⟩,⟨(R Z2782 u126 126),Z7708,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4364 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,Z5537,Z1194,Z1194⟩,⟨(R u43 Z2222 43),Z7190,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (R Z4939 u76 76) u84 84) u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1497,(R Z5855 u126 126),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7432,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5049 u76 76) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z6442,Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7597,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩,⟨⟨Z1104,(R (R Z5347 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u70 Z1989 70),Z6816,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2816,Z7778,Z2816,Z2816⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4456 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1220 8),(R (R Z5593 u90 90) u91 91),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2241 107),Z7225,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z449 65),(R Z4960 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1526,Z6118,Z1526,Z1526⟩,⟨(R u49 Z2505 49),Z7464,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z5214,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u107 Z1828 107),Z6576,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2671 124),Z7635,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3677⟩,⟨⟨Z1136,(R Z5389 u84 84),Z1136,Z1136⟩,⟨Z2048,Z6850,Z2048,Z2048⟩,⟨Z2839,Z7816,Z2839,Z2839⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1162,Z5427,Z1162,Z1162⟩,⟨Z2086,Z7078,Z2086,Z2086⟩,Z2859⟩,⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1314,(R Z5693 u91 91),Z1314,Z1314⟩,⟨(R u109 Z2316 109),Z7270,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4987 u76 76) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,Z6328,Z1591,Z1591⟩,⟨(R u49 Z2525 49),Z7510,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩,⟨⟨Z999,Z5264,Z999,Z999⟩,⟨Z1885,Z6740,Z1885,Z1885⟩,⟨Z2750,Z7679,Z2750,Z2750⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨Z2175,Z7141,Z2175,Z2175⟩,Z2880⟩,⟨⟨Z341,(R Z4923 u76 76),Z341,Z341⟩,⟨(R Z1383 u28 28),(R Z5794 u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2334 45),Z7415,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3176⟩,⟨⟨(R Z772 u80 80),(R Z5023 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R u92 Z1658 92) 96),Z6414,(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨(R u113 Z2558 113),Z7558,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3546⟩,⟨⟨Z1082,(R (R Z5328 u84 84) u91 91),Z1082,Z1082⟩,⟨(R Z1967 u6 6),Z6790,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2786 u126 126),Z7722,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4396,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z5561,Z1198,Z1198⟩,⟨(R u107 Z2227 107),Z7196,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2942⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4946 u76 76) u84 84),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1503,Z5865,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7438,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5056 u76 76) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z6458,Z1769,Z1769⟩,⟨Z2628,Z7601,Z2628,Z2628⟩,Z3601⟩,⟨⟨Z1113,(R (R Z5355 u84 84) u91 91),Z1113,Z1113⟩,⟨Z2017,Z6822,Z2017,Z2017⟩,⟨Z2820,Z7783,Z2820,Z2820⟩,Z3880⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4488 u91 91),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u96 Z1236 96),(R Z5627 u90 90),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u43 Z2246 43),Z7232,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z475,(R Z4965 u76 76),Z475,Z475⟩,⟨(R Z1541 u32 32),Z6140,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2509 113),Z7478,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩,⟨⟨Z957,(R Z5220 u126 126),Z957,Z957⟩,⟨Z1849,Z6586,Z1849,Z1849⟩,⟨(R u49 Z2688 49),Z7652,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3710⟩,⟨⟨(R u70 Z1141 70),(R (R Z5395 u84 84) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u8 Z2056 8),Z6854,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2843,Z7839,Z2843,Z2843⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4248 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1166,(R Z5438 u90 90),Z1166,Z1166⟩,⟨(R Z2097 u72 72),Z7095,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2866⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4676,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1324,Z5727,Z1324,Z1324⟩,⟨(R u109 Z2321 109),Z7292,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z660 109),(R (R Z4994 u76 76) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 Z1601 96),Z6342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2530 49),Z7531,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨Z1008,Z5288,Z1008,Z1008⟩,⟨Z1889,Z6755,Z1889,Z1889⟩,⟨Z2757,Z7686,Z2757,Z2757⟩,Z3799⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4322 u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1186,Z5499,Z1186,Z1186⟩,⟨Z2201,Z7152,Z2201,Z2201⟩,Z2887⟩,⟨⟨Z345,(R Z4929 u76 76),Z345,Z345⟩,⟨Z1468,Z5818,Z1468,Z1468⟩,⟨(R u109 Z2357 109),Z7421,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨Z776,(R Z5031 u76 76),Z776,Z776⟩,⟨(R u96 (R u92 Z1669 92) 96),Z6422,(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u49 Z2588 49),Z7572,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3555⟩,⟨⟨Z1093,(R Z5333 u84 84),Z1093,Z1093⟩,⟨(R u70 Z1976 70),Z6797,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2797,Z7769,Z2797,Z2797⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4422 u90 90) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,Z5572,Z1202,Z1202⟩,⟨(R u107 Z2232 107),Z7203,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2956⟩,⟨⟨(R u8 Z372 8),(R (R Z4951 u76 76) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1510,Z5978,Z1510,Z1510⟩,⟨(R Z2483 u80 80),Z7453,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3267⟩,⟨⟨Z898,(R Z5203 u84 84),Z898,Z898⟩,⟨Z1781,Z6478,Z1781,Z1781⟩,⟨Z2651,Z7611,Z2651,Z2651⟩,Z3632⟩,⟨⟨(R u70 Z1127 70),(R Z5368 u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2029,Z6827,Z2029,Z2029⟩,⟨Z2828,Z7788,Z2828,Z2828⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4510 u91 91),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1275,(R Z5638 u90 90),Z1275,Z1275⟩,⟨(R u107 Z2270 107),Z7239,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4970 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z6182,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u113 Z2513 113),Z7485,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3328⟩,⟨⟨Z962,Z5230,Z962,Z962⟩,⟨Z1862,Z6598,Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z7656,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3718⟩,⟨⟨Z1150,(R Z5408 u84 84),Z1150,Z1150⟩,⟨(R u8 Z2062 8),Z6863,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2847,(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4116 u76 76) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1155,(R (R Z5417 u84 84) u126 126),Z1155,Z1155⟩,⟨(R u8 Z2068 8),Z6873,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2852⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4540,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5648 u90 90) u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u45 Z2309 45),Z7247,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z4977 u76 76) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,Z6302,Z1584,Z1584⟩,⟨(R u113 Z2518 113),Z7493,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3418⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5243 u90 90),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1876,Z6628,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7664,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4270 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,(R Z5448 u91 91),Z1175,Z1175⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7112,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2872⟩,⟨⟨Z300,(R Z4703 u126 126),Z300,Z300⟩,⟨(R Z1330 u28 28),(R Z5745 u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2326 109),Z7406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5003 u76 76),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1612,Z6356,Z1612,Z1612⟩,⟨(R u113 Z2551 113),Z7536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3517⟩,⟨⟨Z1064,(R Z5305 u126 126),Z1064,Z1064⟩,⟨(R u109 Z1925 109),Z6780,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,Z7703,Z2773,Z2773⟩,Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1191,(R Z5521 u91 91),Z1191,Z1191⟩,⟨(R u43 Z2212 43),Z7164,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2893⟩,⟨⟨(R Z350 u72 72),(R Z4936 u76 76),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1489,Z5831,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7428,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3236⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6436,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7579,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3574⟩,⟨⟨Z1099,(R (R (R Z5340 u84 84) u90 90) u91 91),Z1099,Z1099⟩,⟨Z1986,Z6806,Z1986,Z1986⟩,⟨Z2809,Z7775,Z2809,Z2809⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4450 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1213 8),Z5583,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2238 107),Z7216,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z434 65),(R Z4957 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,Z6008,Z1517,Z1517⟩,⟨(R u49 Z2491 49),Z7458,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3296 124)⟩,⟨⟨Z908,(R Z5210 u91 91),Z908,Z908⟩,⟨(R u107 Z1818 107),Z6532,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2665 124),Z7629,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3652⟩,⟨⟨(R u70 Z1133 70),(R Z5385 u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2044,Z6838,Z2044,Z2044⟩,⟨Z2836,Z7795,Z2836,Z2836⟩,(R (R Z4058 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1159,Z5422,Z1159,Z1159⟩,⟨Z2080,Z7068,Z2080,Z2080⟩,Z2856⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4636,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1306 u91 91),(R Z5662 u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2313 109),Z7261,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u45 Z634 45),(R (R Z4983 u76 76) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z6314,Z1588,Z1588⟩,⟨Z2522,Z7504,Z2522,Z2522⟩,Z3488⟩,⟨⟨Z993,(R Z5254 u91 91),Z993,Z993⟩,⟨Z1882,Z6735,Z1882,Z1882⟩,⟨Z2743,Z7675,Z2743,Z2743⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4296 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,Z5459,Z1179,Z1179⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7138,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2877⟩,⟨⟨(R u8 Z310 8),(R Z4716 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1378,Z5789,Z1378,Z1378⟩,⟨(R u45 Z2330 45),Z7411,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3169⟩,⟨⟨(R u16 Z732 16),(R Z5008 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z6402,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u113 Z2555 113),Z7543,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3525⟩,⟨⟨Z1070,(R Z5312 u126 126),Z1070,Z1070⟩,⟨Z1943,Z6787,Z1943,Z1943⟩,⟨Z2783,Z7710,Z2783,Z2783⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4370 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z5538,Z1195,Z1195⟩,⟨(R u43 Z2224 43),Z7191,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4940 u76 76) u84 84) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7433,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6444,Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z7598,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3579⟩,⟨⟨Z1106,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1106,Z1106⟩,⟨Z1990,Z6818,Z1990,Z1990⟩,⟨Z2817,Z7779,Z2817,Z2817⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4462 u90 90) u126 126),Z141,Z141⟩,⟨(R Z1223 u32 32),(R Z5603 u90 90),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2242,Z7226,Z2242,Z2242⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z455,(R Z4961 u76 76),Z455,Z455⟩,⟨Z1528,Z6120,Z1528,Z1528⟩,⟨(R u113 Z2506 113),Z7466,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R Z934 u90 90),Z5215,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1830 107),Z6580,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2677 u84 84),Z7639,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3680⟩,⟨⟨(R u70 Z1137 70),(R Z5390 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2049,Z6851,Z2049,Z2049⟩,⟨Z2840,Z7833,Z2840,Z2840⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,(R Z5429 u126 126),Z1163,Z1163⟩,⟨Z2087,Z7082,Z2087,Z2087⟩,Z2860⟩,⟨⟨(R u65 Z237 65),Z4660,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,(R Z5698 u91 91),Z1315,Z1315⟩,⟨(R u109 Z2317 109),Z7281,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4989 u76 76) u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1592,Z6332,Z1592,Z1592⟩,⟨(R u49 Z2526 49),Z7511,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨Z1001,(R Z5266 u126 126),Z1001,Z1001⟩,⟨Z1886,Z6742,Z1886,Z1886⟩,⟨Z2754,Z7682,Z2754,Z2754⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,Z5494,Z1183,Z1183⟩,⟨Z2176,Z7142,Z2176,Z2176⟩,Z2881⟩,⟨⟨Z342,(R (R Z4924 u76 76) u90 90),Z342,Z342⟩,⟨(R Z1385 u28 28),Z5795,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2335 45),Z7417,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3179⟩,⟨⟨(R Z773 u80 80),(R Z5024 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1660 96),Z6416,(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨Z2575,Z7567,Z2575,Z2575⟩,Z3547⟩,⟨⟨Z1089,(R Z5329 u84 84),Z1089,Z1089⟩,⟨(R Z1968 u6 6),Z6791,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2787,Z7728,Z2787,Z2787⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4402,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z5562,Z1199,Z1199⟩,⟨(R u107 Z2228 107),Z7198,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨(R u8 Z363 8),(R (R Z4947 u76 76) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1506,(R Z5868 u126 126),Z1506,Z1506⟩,⟨Z2435,Z7440,Z2435,Z2435⟩,Z3263⟩,⟨⟨Z883,(R Z5194 u84 84),Z883,Z883⟩,⟨Z1774,Z6459,Z1774,Z1774⟩,⟨Z2647,Z7602,Z2647,Z2647⟩,Z3609⟩,⟨⟨Z1122,(R (R Z5358 u84 84) u91 91),Z1122,Z1122⟩,⟨Z2020,Z6823,Z2020,Z2020⟩,⟨Z2821,Z7784,Z2821,Z2821⟩,Z3881⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4494 u91 91),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u96 Z1242 96),(R (R Z5630 u90 90) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u43 Z2247 43),Z7234,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z484 u14 14),(R (R Z4966 u76 76) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1544 u14 14),Z6160,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2510 113),Z7479,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩,⟨⟨Z958,(R Z5222 u90 90),Z958,Z958⟩,⟨Z1850,Z6588,Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z7653,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3713⟩,⟨⟨Z1143,(R Z5396 u84 84),Z1143,Z1143⟩,⟨Z2057,Z6855,Z2057,Z2057⟩,⟨Z2844,Z7843,Z2844,Z2844⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4252,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5439 u90 90),Z1167,Z1167⟩,⟨(R Z2098 u72 72),Z7098,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2867⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4694,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1325,Z5733,Z1325,Z1325⟩,⟨(R u109 Z2322 109),Z7398,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z663 109),(R (R Z4996 u76 76) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 Z1602 96),Z6344,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2531 49),Z7532,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨(R Z1010 u28 28),(R Z5290 u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u45 Z1892 45),Z6758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,Z7687,Z2759,Z2759⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4324 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z5501 u126 126),Z1187,Z1187⟩,⟨Z2202,Z7155,Z2202,Z2202⟩,Z2888⟩,⟨⟨Z346,(R Z4931 u76 76),Z346,Z346⟩,⟨Z1471,Z5819,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7422,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3220⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5032 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u96 (R Z1675 u80 80) 96),Z6426,(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u49 Z2590 49),Z7573,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3557⟩,⟨⟨Z1094,(R Z5335 u84 84),Z1094,Z1094⟩,⟨(R u70 Z1979 70),Z6800,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2802,Z7770,Z2802,Z2802⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4426 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1204 8),Z5577,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2233 107),Z7204,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2965⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4952 u76 76),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1513,Z5984,Z1513,Z1513⟩,⟨(R Z2484 u80 80),Z7454,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3272⟩,⟨⟨Z904,(R Z5204 u84 84),Z904,Z904⟩,⟨Z1782,Z6480,Z1782,Z1782⟩,⟨(R Z2653 u60 60),Z7619,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3633⟩,⟨⟨Z1128,(R (R Z5371 u84 84) u126 126),Z1128,Z1128⟩,⟨Z2032,Z6828,Z2032,Z2032⟩,⟨Z2831,Z7790,Z2831,Z2831⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4524,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1276,(R (R Z5641 u90 90) u126 126),Z1276,Z1276⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7240,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z3083 124)⟩,⟨⟨Z512,(R Z4971 u76 76),Z512,Z512⟩,⟨(R u78 Z1553 78),Z6232,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2514 113),Z7488,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3339⟩,⟨⟨Z981,Z5231,Z981,Z981⟩,⟨Z1863,Z6599,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7657,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3733⟩,⟨⟨Z1151,(R (R Z5410 u84 84) u126 126),Z1151,Z1151⟩,⟨(R u8 Z2064 8),Z6869,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2848,(R Z4100 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25099 ok25099)
