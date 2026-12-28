import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s27790 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204101) (lf 3589) (lf 3589)) (node (lf 6589011471) (lf 7261197895761964) (lf 6589011471) (lf 6589011471)) (node (lf 8177095005538440) (lf 6909075267811342) (lf 8177095005538440) (lf 8177095005538440)) (lf 34020383467)) (node (node (lf 71179) (lf 217471) (lf 71179) (lf 71179)) (node (lf 63275697) (lf 8882978900992054) (lf 63275697) (lf 63275697)) (node (lf 16522794081480) (lf 8316590553594916) (lf 16522794081480) (lf 16522794081480)) (lf 32409244369)) (node (node (lf 77447) (lf 14594341644352) (lf 77447) (lf 77447)) (node (lf 33738815155) (lf 8459670142369870) (lf 33738815155) (lf 33738815155)) (node (lf 33612211402) (lf 9023165023965226) (lf 33612211402) (lf 33612211402)) (lf 33355323)) (node (node (lf 43862665) (lf 8878989144779800) (lf 43862665) (lf 43862665)) (node (lf 8740172337) (lf 6907425195051016) (lf 8740172337) (lf 8740172337)) (node (lf 61196965) (lf 9021518172430396) (lf 61196965) (lf 61196965)) (lf 201607))) (node (node (node (lf 83591) (lf 218453) (lf 83591) (lf 83591)) (node (lf 14914706959) (lf 7893829671742510) (lf 14914706959) (lf 14914706959)) (node (lf 11688643994620996) (lf 6696732888421396) (lf 11688643994620996) (lf 11688643994620996)) (lf 17075330607)) (node (node (lf 27829018251) (lf 16514591809560) (lf 27829018251) (lf 27829018251)) (node (lf 64322227) (lf 15418160365626) (lf 64322227) (lf 64322227)) (node (lf 7755433910044820) (lf 7330466323521574) (lf 7755433910044820) (lf 7755433910044820)) (lf 9023792654438576)) (node (node (lf 96917) (lf 30115938380) (lf 96917) (lf 96917)) (node (lf 50690747) (lf 14527762571272) (lf 50690747) (lf 50690747)) (node (lf 65119) (lf 8597929704060976) (lf 65119) (lf 65119)) (lf 6849983639570135100)) (node (node (lf 5370334616419582986) (lf 8457463871340568) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34410429628) (lf 6626774849970184) (lf 34410429628) (lf 34410429628)) (node (lf 64872167) (lf 9023443391535172) (lf 64872167) (lf 64872167)) (lf 199957))) (node (node (node (lf 43324037) (lf 201065) (lf 43324037) (lf 43324037)) (node (lf 32128196267) (lf 14179586578478) (lf 32128196267) (lf 32128196267)) (node (lf 16383207118022) (lf 9020138414176276) (lf 16383207118022) (lf 16383207118022)) (lf 16524812852398)) (node (node (lf 18702447680520) (lf 26218108974) (lf 18702447680520) (lf 18702447680520)) (node (lf 7664854567) (lf 7895481355115584) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 6626779413372970) (lf 102039) (lf 102039)) (lf 25580319066196)) (node (node (lf 22051) (lf 33874050172) (lf 22051) (lf 22051)) (node (lf 66419373) (lf 14525355555882) (lf 66419373) (lf 66419373)) (node (lf 54851) (lf 8390122004863024) (lf 54851) (lf 54851)) (lf 9024618898766012)) (node (node (lf 8245948290253962) (lf 8458425944022040) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 15694935983236) (lf 8316449356544008) (lf 15694935983236) (lf 15694935983236)) (lf 63296229) (lf 199979))) (node (node (node (lf 39657095) (lf 199029) (lf 39657095) (lf 39657095)) (node (lf 17064495) (lf 7050093003833398) (lf 17064495) (lf 17064495)) (node (lf 15187876425) (lf 8174890991509540) (lf 15187876425) (lf 15187876425)) (lf 17343765073)) (node (node (lf 40184453) (lf 17341778556982) (lf 40184453) (lf 40184453)) (node (lf 41890901016) (lf 16519547361352) (lf 41890901016) (lf 41890901016)) (node (lf 59093657) (lf 6697972791801898) (lf 59093657) (lf 59093657)) (lf 126695)) (node (node (lf 60119717) (lf 7048852026711064) (lf 60119717) (lf 60119717)) (node (lf 50691771) (lf 16383604743228) (lf 50691771) (lf 50691771)) (node (lf 100003) (lf 17620136927288) (lf 100003) (lf 100003)) (lf 17346912865)) (node (node (lf 31856089771) (lf 7893279647489068) (lf 31856089771) (lf 31856089771)) (node (lf 14112033289) (lf 6624851509913614) (lf 14112033289) (lf 14112033289)) (lf 65920747) (lf 210231)))) (node (node (node (node (lf 5639) (lf 213321) (lf 5639) (lf 5639)) (node (lf 14911036967) (lf 8879679023906860) (lf 14911036967) (lf 14911036967)) (node (lf 104011) (lf 8386818906552334) (lf 104011) (lf 104011)) (lf 32408717997)) (node (node (lf 104075) (lf 11979106311192) (lf 104075) (lf 104075)) (node (lf 10774259678340642) (lf 13219123986490) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108227) (lf 8177090014781476) (lf 108227) (lf 108227)) (lf 32409232049)) (node (node (lf 6564361) (lf 15418957792832) (lf 6564361) (lf 6564361)) (node (lf 17205419931314) (lf 8459670947676244) (lf 17205419931314) (lf 17205419931314)) (node (lf 32817757) (lf 6626917657633840) (lf 32817757) (lf 32817757)) (lf 65922747)) (node (node (lf 61165193) (lf 12802243720216) (lf 61165193) (lf 61165193)) (node (lf 17331157553) (lf 6626087655197704) (lf 17331157553) (lf 17331157553)) (node (lf 64342725) (lf 9023167439884348) (lf 64342725) (lf 64342725)) (lf 215971))) (node (node (node (lf 99979) (lf 207763) (lf 99979) (lf 99979)) (node (lf 23802500751) (lf 7894104549651502) (lf 23802500751) (lf 23802500751)) (node (lf 14919441935) (lf 12114506833940) (lf 14919441935) (lf 14919441935)) (lf 6597218146260130862)) (node (node (lf 54353551) (lf 20434142744) (lf 54353551) (lf 54353551)) (node (lf 49629845) (lf 13769685110848) (lf 49629845) (lf 49629845)) (node (lf 45639) (lf 6697972254930982) (lf 45639) (lf 45639)) (lf 124531)) (node (node (lf 50146959) (lf 17345008171086) (lf 50146959) (lf 50146959)) (node (lf 49641133) (lf 14522665423892) (lf 49641133) (lf 49641133)) (node (lf 34553049809) (lf 9020279611227184) (lf 34553049809) (lf 34553049809)) (lf 34560407285)) (node (node (lf 5372024291182003210) (lf 7895063669542936) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 35395) (lf 8315624722817032) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 8390126299830352) (lf 8671741968485542) (lf 8671741968485542)) (lf 199973))) (node (node (node (lf 100997) (lf 209257) (lf 100997) (lf 100997)) (node (lf 32123997839) (lf 7895891256059950) (lf 32123997839) (lf 32123997839)) (node (lf 16383071587470) (lf 11704337454116) (lf 16383071587470) (lf 16383071587470)) (lf 17343766125)) (node (node (lf 47000211) (lf 16518892544046) (lf 47000211) (lf 47000211)) (node (lf 8470160935) (lf 7895893671979072) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 8315629286219818) (lf 25473621) (lf 25473621)) (lf 64349909)) (node (node (lf 87715) (lf 6767239608948760) (lf 87715) (lf 87715)) (node (lf 8740697647) (lf 16246161070122) (lf 8740697647) (lf 8740697647)) (node (lf 124645) (lf 8316454993688626) (lf 124645) (lf 124645)) (lf 6886012574028586078)) (node (node (lf 14642600491) (lf 8458838260885528) (lf 14642600491) (lf 14642600491)) (node (lf 20746823) (lf 7331424369671176) (lf 20746823) (lf 20746823)) (lf 123625) (lf 208171))) (node (node (node (lf 52252295) (lf 215971) (lf 52252295) (lf 52252295)) (node (lf 15183667757) (lf 8457467897872438) (lf 15183667757) (lf 15183667757)) (node (lf 29663821) (lf 12941289091108) (lf 29663821) (lf 29663821)) (lf 17343762993)) (node (node (lf 76421) (lf 13770116599866) (lf 76421) (lf 76421)) (node (lf 8471737899) (lf 15420039413832) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 8316453919946794) (lf 47691) (lf 47691)) (lf 67497717)) (node (node (lf 10351220965000198) (lf 7893276963134488) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25684700847) (lf 17620136934992) (lf 25684700847) (lf 25684700847)) (node (lf 30724709) (lf 6909218880781372) (lf 30724709) (lf 30724709)) (lf 67500785)) (node (node (lf 46488229) (lf 7049404466883628) (lf 46488229) (lf 46488229)) (node (lf 28104298181) (lf 6626088460504078) (lf 28104298181) (lf 28104298181)) (lf 61707947) (lf 210235)))) (node (node (node (node (lf 4650039322884967428) (lf 216397) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8468059687) (lf 7895890987624492) (lf 8468059687) (lf 8468059687)) (node (lf 54367883) (lf 8388193296097294) (lf 54367883) (lf 54367883)) (lf 8882986311862444)) (node (node (lf 88715) (lf 13425302336536) (lf 88715) (lf 88715)) (node (lf 49114803) (lf 8457468434743354) (lf 49114803) (lf 49114803)) (node (lf 11967695381) (lf 9023164218658852) (lf 11967695381) (lf 11967695381)) (lf 34557254353)) (node (node (lf 23360025) (lf 17343120734272) (lf 23360025) (lf 23360025)) (node (lf 8740173357) (lf 17345795389524) (lf 8740173357) (lf 8740173357)) (node (lf 59095765) (lf 16241447170096) (lf 59095765) (lf 59095765)) (lf 17346917949)) (node (node (lf 61170313) (lf 8457051554477080) (lf 61170313) (lf 61170313)) (node (lf 33849905) (lf 11700579357704) (lf 33849905) (lf 33849905)) (node (lf 118375) (lf 8601367288536124) (lf 118375) (lf 118375)) (lf 206089))) (node (node (node (lf 5509637) (lf 217441) (lf 5509637) (lf 5509637)) (node (lf 32124526247) (lf 13217513373742) (lf 32124526247) (lf 32124526247)) (node (lf 6020685853485730830) (lf 8315626333429780) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32409243343)) (node (node (lf 21241353) (lf 12804950881324) (lf 21241353) (lf 21241353)) (node (lf 25279678612) (lf 13769698218048) (lf 25279678612) (lf 25279678612)) (node (lf 111315) (lf 8316453383075878) (lf 111315) (lf 111315)) (lf 64349875)) (node (node (lf 49884302) (lf 16522781974624) (lf 49884302) (lf 49884302)) (node (lf 34006726317) (lf 14527769911332) (lf 34006726317) (lf 34006726317)) (node (lf 34418833616) (lf 9020691928090672) (lf 34418833616) (lf 34418833616)) (lf 34560404205)) (node (node (lf 25144153739) (lf 14176633788440) (lf 25144153739) (lf 25144153739)) (node (lf 100933) (lf 12937530994696) (lf 100933) (lf 100933)) (node (lf 24753131276360) (lf 9023448223373416) (lf 24753131276360) (lf 24753131276360)) (lf 208165))) (node (node (node (lf 69127) (lf 203119) (lf 69127) (lf 69127)) (node (lf 8385998717799566) (lf 15416549752878) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15187877453) (lf 8174478674646052) (lf 15187877453) (lf 15187877453)) (lf 15195755089)) (node (node (lf 18969802318852) (lf 26218134574) (lf 18969802318852) (lf 18969802318852)) (node (lf 13081309170838) (lf 8459668263321664) (lf 13081309170838) (lf 13081309170838)) (node (lf 25473561) (lf 8315766725174314) (lf 25473561) (lf 25473561)) (lf 64342741)) (node (node (lf 20079520533026) (lf 7470927055968280) (lf 20079520533026) (lf 20079520533026)) (node (lf 17062723119) (lf 14525088692272) (lf 17062723119) (lf 17062723119)) (node (lf 124647) (lf 13081949796408) (lf 124647) (lf 124647)) (lf 6885977045520137278)) (node (node (lf 8200149541) (lf 8881875362824216) (lf 8200149541) (lf 8200149541)) (node (lf 60661447) (lf 8177086256685064) (lf 60661447) (lf 60661447)) (lf 29153899) (lf 216367))) (node (node (node (lf 40178311) (lf 212349) (lf 40178311) (lf 40178311)) (node (lf 46489261) (lf 15417615620150) (lf 46489261) (lf 46489261)) (node (lf 29672017) (lf 17614231334948) (lf 29672017) (lf 29672017)) (lf 6633810031209914416)) (node (node (lf 77335) (lf 16518895689786) (lf 77335) (lf 77335)) (node (lf 8471209515) (lf 16520352668748) (lf 8471209515) (lf 8471209515)) (node (lf 63003) (lf 8316591358901290) (lf 63003) (lf 63003)) (lf 34424350952)) (node (node (lf 45960839) (lf 6556820569615384) (lf 45960839) (lf 45960839)) (node (lf 13219823971502) (lf 7328125834763272) (lf 13219823971502) (lf 13219823971502)) (node (lf 28625477) (lf 7331843665856572) (lf 28625477) (lf 28625477)) (lf 34560402113)) (node (node (lf 62218925) (lf 8456779360922668) (lf 62218925) (lf 62218925)) (node (lf 28104297097) (lf 8315213211259918) (lf 28104297097) (lf 28104297097)) (lf 16806894181) (lf 205117)))) (node (node (node (node (lf 83589) (lf 216399) (lf 83589) (lf 83589)) (node (lf 14910510607) (lf 15416281317420) (lf 14910510607) (lf 14910510607)) (node (lf 14651005509) (lf 6626089265810452) (lf 14651005509) (lf 14651005509)) (lf 17349582637228)) (node (node (lf 20733455) (lf 26212341784) (lf 20733455) (lf 20733455)) (node (lf 63796915) (lf 17342305179706) (lf 63796915) (lf 63796915)) (node (lf 6128983214411523092) (lf 6626366559638566) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34557252273)) (node (node (lf 29031214228) (lf 26894702664) (lf 29031214228) (lf 29031214228)) (node (lf 21723960603692) (lf 17349553485936) (lf 21723960603692) (lf 21723960603692)) (node (lf 113365) (lf 7331292299425840) (lf 113365) (lf 113365)) (lf 17346902589)) (node (node (lf 31182112904) (lf 13214560583704) (lf 31182112904) (lf 31182112904)) (node (lf 34544647857) (lf 7330049980126216) (lf 34544647857) (lf 34544647857)) (node (lf 29150759) (lf 9023167708319806) (lf 29150759) (lf 29150759)) (lf 211217))) (node (node (node (lf 18098693) (lf 197987) (lf 18098693) (lf 18098693)) (node (lf 25681548967) (lf 8457466824130606) (lf 25681548967) (lf 25681548967)) (node (lf 32132931215) (lf 6909076073117716) (lf 32132931215) (lf 32132931215)) (lf 16524813913294)) (node (node (lf 25097) (lf 13425308103726) (lf 25097) (lf 25097)) (node (lf 16792832002196) (lf 16518473619520) (lf 16792832002196) (lf 16792832002196)) (node (lf 108231) (lf 9021515219640358) (lf 108231) (lf 108231)) (lf 125557)) (node (node (lf 25461273) (lf 30107565152) (lf 25461273) (lf 25461273)) (node (lf 66421437) (lf 14523476500522) (lf 66421437) (lf 66421437)) (node (lf 58981) (lf 9021516561817648) (lf 58981) (lf 58981)) (lf 34021431997)) (node (node (lf 6556273527833738) (lf 17337741776920) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5840189336935760900) (lf 6697968228399112) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 63296231) (lf 204071))) (node (node (node (lf 37556871) (lf 213361) (lf 37556871) (lf 37556871)) (node (lf 90673) (lf 6768205708162102) (lf 90673) (lf 90673)) (node (lf 15192072783) (lf 12116654317604) (lf 15192072783) (lf 15192072783)) (lf 15195742769)) (node (node (lf 40184467) (lf 14182432414774) (lf 40184467) (lf 40184467)) (node (lf 16930540702870) (lf 16518477307968) (lf 16930540702870) (lf 16930540702870)) (node (lf 111317) (lf 15965762908202) (lf 111317) (lf 111317)) (lf 66448085)) (node (node (lf 88741) (lf 11840184145944) (lf 88741) (lf 88741)) (node (lf 17062194735) (lf 14526165583932) (lf 17062194735) (lf 17062194735)) (node (lf 120515) (lf 16792815695928) (lf 120515) (lf 120515)) (lf 17347443265)) (node (node (lf 10562741395806762) (lf 17337742325784) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 14112034373) (lf 9021511193108488) (lf 14112034373) (lf 14112034373)) (lf 62773995) (lf 197939))) (node (node (node (lf 27017941637) (lf 210303) (lf 27017941637) (lf 27017941637)) (node (lf 32397157039) (lf 8458842287417398) (lf 32397157039) (lf 32397157039)) (node (lf 32405562057) (lf 8175715625236516) (lf 32405562057) (lf 32405562057)) (lf 34557255405)) (node (node (lf 40185479) (lf 25812572224) (lf 40185479) (lf 40185479)) (node (lf 25685227187) (lf 30097850444) (lf 25685227187) (lf 25685227187)) (node (lf 128733) (lf 8177090820087850) (lf 128733) (lf 128733)) (lf 34423820504)) (node (node (lf 31050256007) (lf 7260508016634904) (lf 31050256007) (lf 31050256007)) (node (lf 8740696625) (lf 8313700577454088) (lf 8740696625) (lf 8740696625)) (node (lf 26511909) (lf 9020693538703420) (lf 26511909) (lf 26511909)) (lf 67486401)) (node (node (lf 8316454742348964) (lf 7894104281216044) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 29180138121) (lf 8386131711779854) (lf 29180138121) (lf 29180138121)) (lf 15195216429) (lf 211265))))) (node (node (node (node (node (lf 5637) (lf 206149) (lf 5637) (lf 5637)) (node (lf 14911036971) (lf 7472304129867820) (lf 14911036971) (lf 14911036971)) (node (lf 8177644761352328) (lf 7331287736023054) (lf 8177644761352328) (lf 8177644761352328)) (lf 32408721069)) (node (node (lf 11279883) (lf 219519) (lf 11279883) (lf 11279883)) (node (lf 16518490709164) (lf 16517135130678) (lf 16518490709164) (lf 16518490709164)) (node (lf 32271082184) (lf 9020278000614436) (lf 32271082184) (lf 32271082184)) (lf 32409244337)) (node (node (lf 93847) (lf 14594751899712) (lf 93847) (lf 93847)) (node (lf 33738815147) (lf 8881882610581582) (lf 33738815147) (lf 33738815147)) (node (lf 113245) (lf 8390121199556650) (lf 113245) (lf 113245)) (lf 66451187)) (node (node (lf 61165221) (lf 12527378918424) (lf 61165221) (lf 61165221)) (node (lf 17070649) (lf 7329637663262728) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 8319479992864828) (lf 64346853) (lf 64346853)) (lf 203659))) (node (node (node (lf 99975) (lf 210263) (lf 99975) (lf 99975)) (node (lf 5444222897855681550) (lf 8878992097569838) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 11688645606021706) (lf 8315214016566292) (lf 11688645606021706) (lf 11688645606021706)) (lf 15195741743)) (node (node (lf 45948551) (lf 16518886776856) (lf 45948551) (lf 45948551)) (node (lf 47008405) (lf 8882979437862970) (lf 47008405) (lf 47008405)) (node (lf 8600134121530516) (lf 8315628749348902) (lf 8600134121530516) (lf 8600134121530516)) (lf 8495820645179568)) (node (node (lf 113301) (lf 14596229081166) (lf 113301) (lf 113301)) (node (lf 25953662637) (lf 14311929716744) (lf 25953662637) (lf 25953662637)) (node (lf 115297) (lf 9020142172272688) (lf 115297) (lf 115297)) (lf 6849983639568037948)) (node (node (lf 5372024291182269986) (lf 8879676339552280) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17618139969712) (lf 6908249828777992) (lf 17618139969712) (lf 17618139969712)) (node (lf 62770855) (lf 8319482677219408) (lf 62770855) (lf 62770855)) (lf 205077))) (node (node (node (lf 51712645) (lf 202089) (lf 51712645) (lf 51712645)) (node (lf 32123999887) (lf 15416541878318) (lf 32123999887) (lf 32123999887)) (node (lf 14321487285390) (lf 9021512803721236) (lf 14321487285390) (lf 14321487285390)) (lf 16455422287022)) (node (node (lf 75283) (lf 14594747181102) (lf 75283) (lf 75283)) (node (lf 8470687271) (lf 8458431312731200) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 6697148158074922) (lf 126615) (lf 126615)) (lf 66448115)) (node (node (lf 26147) (lf 6133920906631192) (lf 26147) (lf 26147)) (node (lf 129725) (lf 14526160865322) (lf 129725) (lf 129725)) (node (lf 6381115388755739682) (lf 9023440707180592) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 8918858818762940)) (node (node (lf 88621) (lf 8880638412233752) (lf 88621) (lf 88621)) (node (lf 8036632260609156) (lf 8386818101245960) (lf 8036632260609156) (lf 8036632260609156)) (lf 61197001) (lf 203051))) (node (node (node (lf 43851399) (lf 200053) (lf 43851399) (lf 43851399)) (node (lf 15183667759) (lf 13218587115574) (lf 15183667759) (lf 15183667759)) (node (lf 21273161) (lf 8315628480913444) (lf 21273161) (lf 21273161)) (lf 17343765041)) (node (node (lf 78485) (lf 17343528368182) (lf 78485) (lf 78485)) (node (lf 41892737560) (lf 8458432386473032) (lf 41892737560) (lf 41892737560)) (node (lf 111305) (lf 6909079025907754) (lf 111305) (lf 111305)) (lf 126647)) (node (node (lf 85543) (lf 11977609993240) (lf 85543) (lf 85543)) (node (lf 25954184879) (lf 17620555333692) (lf 25954184879) (lf 25954184879)) (node (lf 8530729332999330) (lf 16248963387448) (lf 8530729332999330) (lf 8530729332999330)) (lf 17346912833)) (node (node (lf 45438629) (lf 8456229605104684) (lf 45438629) (lf 45438629)) (node (lf 14114132489) (lf 5992632319232014) (lf 14114132489) (lf 14114132489)) (lf 62772939) (lf 198969)))) (node (node (node (node (lf 9735) (lf 214345) (lf 9735) (lf 9735)) (node (lf 8468585999) (lf 13217258045484) (lf 8468585999) (lf 8468585999)) (node (lf 20748875) (lf 9020137608869902) (lf 20748875) (lf 20748875)) (lf 34020383405)) (node (node (lf 44899979) (lf 13423691717656) (lf 44899979) (lf 44899979)) (node (lf 10774259140674578) (lf 7261199774810170) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 124627) (lf 8317827504185380) (lf 124627) (lf 124627)) (lf 34557254377)) (node (node (lf 14955029) (lf 15419385626688) (lf 14955029) (lf 14955029)) (node (lf 17205419931306) (lf 8881883415887956) (lf 17205419931306) (lf 17205419931306)) (node (lf 24422989) (lf 12942899703856) (lf 24422989) (lf 24422989)) (lf 65918651)) (node (node (lf 46484105) (lf 7260782894543896) (lf 46484105) (lf 46484105)) (node (lf 33849917) (lf 7329775102217224) (lf 33849917) (lf 33849917)) (node (lf 64342693) (lf 8390123615475772) (lf 64342693) (lf 64342693)) (lf 220075))) (node (node (node (lf 99987) (lf 211297) (lf 99987) (lf 99987)) (node (lf 32124526251) (lf 8879266975478830) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485732934) (lf 6626776460582932) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 6597710727469374510)) (node (node (lf 14179603649670) (lf 21917400088) (lf 14179603649670) (lf 14179603649670)) (node (lf 64322213) (lf 7895069038252096) (lf 64322213) (lf 64322213)) (node (lf 61017) (lf 6909078489036838) (lf 61017) (lf 61017)) (lf 32303731)) (node (node (lf 76942) (lf 27700034638) (lf 76942) (lf 76942)) (node (lf 96955) (lf 14522669618212) (lf 96955) (lf 96955)) (node (lf 17622442815696) (lf 7331842055243824) (lf 17622442815696) (lf 17622442815696)) (lf 34560407277)) (node (node (lf 25144679083) (lf 8458013627158552) (lf 25144679083) (lf 25144679083)) (node (lf 101059) (lf 6626912288924680) (lf 101059) (lf 101059)) (node (lf 119401) (lf 9023445002147920) (lf 119401) (lf 119401)) (lf 202021))) (node (node (node (lf 43330181) (lf 203117) (lf 43330181) (lf 43330181)) (node (lf 32128196239) (lf 8881053681887278) (lf 32128196239) (lf 32128196239)) (node (lf 107089) (lf 6626366291203108) (lf 107089) (lf 107089)) (lf 15195757137)) (node (node (lf 47001235) (lf 17340704815150) (lf 47001235) (lf 47001235)) (node (lf 5588619561984085014) (lf 8458843629594688) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374409) (lf 8385998030921770) (lf 23374409) (lf 23374409)) (lf 66448101)) (node (node (lf 91811) (lf 7048714587756568) (lf 91811) (lf 91811)) (node (lf 17062723131) (lf 16383600024618) (lf 17062723131) (lf 17062723131)) (node (lf 117443) (lf 9020142440708146) (lf 117443) (lf 117443)) (lf 6886012574028577854)) (node (node (lf 8199099941) (lf 8881050729097240) (lf 8199099941) (lf 8199099941)) (node (lf 54366919) (lf 7331836686534664) (lf 54366919) (lf 54366919)) (lf 63296201) (lf 211245))) (node (node (node (lf 70153) (lf 199555) (lf 70153) (lf 70153)) (node (lf 29647405) (lf 8879680366084150) (lf 29647405) (lf 29647405)) (node (lf 15192072777) (lf 15964957601828) (lf 15192072777) (lf 15192072777)) (lf 15194169905)) (node (node (lf 55913093) (lf 26221254714) (lf 55913093) (lf 55913093)) (node (lf 8202774059) (lf 8882981316911176) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 8386822664648746) (lf 63069) (lf 63069)) (lf 67497705)) (node (node (lf 10351222038742022) (lf 8456226920750104) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50165431) (lf 5991119685426184) (lf 50165431) (lf 50165431)) (node (lf 27576901) (lf 8175856285416508) (lf 27576901) (lf 27576901)) (lf 67500769)) (node (node (lf 31856089765) (lf 12530050165804) (lf 31856089765) (lf 31856089765)) (node (lf 28104298121) (lf 8385307078052878) (lf 28104298121) (lf 28104298121)) (lf 121453) (lf 212283)))) (node (node (node (node (lf 69253) (lf 218445) (lf 69253) (lf 69253)) (node (lf 6319525391) (lf 8881053413451820) (lf 6319525391) (lf 6319525391)) (node (lf 61707915) (lf 9021511998414862) (lf 61707915) (lf 61707915)) (lf 16524545476780)) (node (node (lf 88709) (lf 13426107645976) (lf 88709) (lf 88709)) (node (lf 48064147) (lf 8879680902955066) (lf 48064147) (lf 48064147)) (node (lf 15725791765) (lf 8390120394250276) (lf 15725791765) (lf 15725791765)) (lf 34557254321)) (node (node (lf 5047131659050690568) (lf 17343530989632) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16794286651) (lf 8882984538136672) (lf 16794286651) (lf 16794286651)) (node (lf 66437853) (lf 16378886647856) (lf 66437853) (lf 66437853)) (lf 17346914925)) (node (node (lf 23665920136) (lf 8879264022688792) (lf 23665920136) (lf 23665920136)) (node (lf 5769115597764849712) (lf 6626362533106696) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 29151847) (lf 9023579756747836) (lf 29151847) (lf 29151847)) (lf 208137))) (node (node (node (lf 9703941) (lf 218465) (lf 9703941) (lf 9703941)) (node (lf 25682075279) (lf 7261198164197422) (lf 25682075279) (lf 25682075279)) (node (lf 32132931275) (lf 12939141607444) (lf 32132931275) (lf 32132931275)) (lf 32409243311)) (node (node (lf 25103) (lf 13425307579436) (lf 25103) (lf 25103)) (node (lf 32798500004) (lf 14182002497600) (lf 32798500004) (lf 32798500004)) (node (lf 111303) (lf 8386822127777830) (lf 111303) (lf 111303)) (lf 64874163)) (node (node (lf 49884302) (lf 16522790363232) (lf 49884302) (lf 49884302)) (node (lf 66419387) (lf 16246159497252) (lf 66419387) (lf 66419387)) (node (lf 34418831568) (lf 8177091625394224) (lf 34418831568) (lf 34418831568)) (lf 34560400093)) (node (node (lf 31590275755) (lf 14588952221720) (lf 31590275755) (lf 31590275755)) (node (lf 11428729413) (lf 13074970472456) (lf 11428729413) (lf 11428729413)) (node (lf 24754071587912) (lf 9023585662327912) (lf 24754071587912) (lf 24754071587912)) (lf 197927))) (node (node (node (lf 3936775) (lf 205711) (lf 3936775) (lf 3936775)) (node (lf 8386960926004366) (lf 8882977827250222) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 21274189) (lf 8315216164049956) (lf 21274189) (lf 21274189)) (lf 15195755057)) (node (node (lf 9716662359303172) (lf 13425310200886) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16930540709030) (lf 8881880731533376) (lf 16930540709030) (lf 16930540709030)) (node (lf 23368217) (lf 9019454172193834) (lf 23368217) (lf 23368217)) (lf 125669)) (node (node (lf 10280714512909316) (lf 7893139524179992) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8471211567) (lf 14527773057072) (lf 8471211567) (lf 8471211567)) (node (lf 118467) (lf 13494268229688) (lf 118467) (lf 118467)) (lf 131713)) (node (node (lf 14642600485) (lf 15413596962840) (lf 14642600485) (lf 14642600485)) (node (lf 54365831) (lf 8317823746088968) (lf 54365831) (lf 54365831)) (lf 28628523) (lf 198961))) (node (node (node (lf 27017941639) (lf 213919) (lf 27017941639) (lf 27017941639)) (node (lf 25950510765) (lf 16517131442230) (lf 25950510765) (lf 25950510765)) (node (lf 30253883081) (lf 6697971986495524) (lf 30253883081) (lf 30253883081)) (lf 6633810031208865840)) (node (node (lf 14430743) (lf 17343529416762) (lf 14430743) (lf 14430743)) (node (lf 5658706694147429402) (lf 15421642156108) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 6237280849675981850) (lf 9020278805920810) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34424350936)) (node (node (lf 60645031) (lf 6767926803721240) (lf 60645031) (lf 60645031)) (node (lf 98881) (lf 5991532002289672) (lf 98881) (lf 98881)) (node (lf 28625445) (lf 8176268602279996) (lf 28625445) (lf 28625445)) (lf 34560393921)) (node (node (lf 49633957) (lf 6768204365984812) (lf 49633957) (lf 49633957)) (node (lf 29178038921) (lf 6626775655276558) (lf 29178038921) (lf 29178038921)) (lf 15195228749) (lf 197951)))) (node (node (node (node (lf 99973) (lf 218447) (lf 99973) (lf 99973)) (node (lf 8468057615) (lf 17340426680364) (lf 8468057615) (lf 8468057615)) (node (lf 14654151237) (lf 6204151675507732) (lf 14654151237) (lf 14654151237)) (lf 122479)) (node (node (lf 9505146761122822) (lf 14182424550424) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8527424342803602) (lf 8881055292500026) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32940337861) (lf 6696735304340518) (lf 32940337861) (lf 32940337861)) (lf 32407659185)) (node (node (lf 14863981684872) (lf 14183106911304) (lf 14863981684872) (lf 14863981684872)) (node (lf 11126791401141292) (lf 14522662278152) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 129757) (lf 8175717235849264) (lf 129757) (lf 129757)) (lf 16807942717)) (node (node (lf 31184735368) (lf 7261195211407384) (lf 31184735368) (lf 31184735368)) (node (lf 34544646833) (lf 8315212405953544) (lf 34544646833) (lf 34544646833)) (node (lf 62771943) (lf 9023580025183294) (lf 62771943) (lf 62771943)) (lf 216337))) (node (node (node (lf 18106885) (lf 200035) (lf 18106885) (lf 18106885)) (node (lf 23533014671) (lf 8879679292342318) (lf 23533014671) (lf 23533014671)) (node (lf 27836386959) (lf 8175713477752852) (lf 27836386959) (lf 27836386959)) (lf 16524813913262)) (node (node (lf 41481) (lf 13217536180270) (lf 41481) (lf 41481)) (node (lf 32798492820) (lf 17343110486080) (lf 32798492820) (lf 32798492820)) (node (lf 126675) (lf 9023164487094310) (lf 126675) (lf 126675)) (lf 16807945813)) (node (node (lf 49729) (lf 30115953760) (lf 49729) (lf 49729)) (node (lf 50690733) (lf 14523744937002) (lf 50690733) (lf 50690733)) (node (lf 54887) (lf 8319478382252080) (lf 54887) (lf 54887)) (lf 9024618900871388)) (node (node (lf 8245948290520738) (lf 20434163736) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 30788651653) (lf 6909074462504968) (lf 30788651653) (lf 30788651653)) (lf 61198025) (lf 207143))) (node (node (node (lf 39654023) (lf 216433) (lf 39654023) (lf 39654023)) (node (lf 8737021485) (lf 7894105623393334) (lf 8737021485) (lf 8737021485)) (node (lf 25469519) (lf 6626778608066596) (lf 25469519) (lf 25469519)) (lf 17343765097)) (node (node (lf 40184467) (lf 15419383005238) (lf 40184467) (lf 40184467)) (node (lf 8739122713) (lf 17343111034944) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 16240641863722) (lf 56994457) (lf 56994457)) (lf 126583)) (node (node (lf 60119717) (lf 6415533324393496) (lf 60119717) (lf 60119717)) (node (lf 11193036841708590) (lf 14527776202812) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 120483) (lf 17617452562488) (lf 120483) (lf 120483)) (lf 17347437153)) (node (node (lf 10562741395806756) (lf 6415536008748076) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 14114132549) (lf 9023160460562440) (lf 14114132549) (lf 14114132549)) (lf 65919723) (lf 199987))) (node (node (node (lf 52761221) (lf 211867) (lf 52761221) (lf 52761221)) (node (lf 50684589) (lf 8459666921144374) (lf 50684589) (lf 50684589)) (node (lf 30119664840) (lf 8316453114640420) (lf 30119664840) (lf 30119664840)) (lf 32409246417)) (node (node (lf 48050839) (lf 26222827584) (lf 48050839) (lf 48050839)) (node (lf 25685227179) (lf 17349552955468) (lf 25685227179) (lf 25685227179)) (node (lf 108235) (lf 8317828309491754) (lf 108235) (lf 108235)) (lf 128635)) (node (node (lf 31052353159) (lf 7471614250740760) (lf 31052353159) (lf 31052353159)) (node (lf 17071673) (lf 5992631513925640) (lf 17071673) (lf 17071673)) (node (lf 62247653) (lf 8177093236006972) (lf 62247653) (lf 62247653)) (lf 17694791418048)) (node (node (lf 89647) (lf 8457054238831660) (lf 89647) (lf 89647)) (node (lf 31327621769) (lf 12938336301070) (lf 31327621769) (lf 31327621769)) (lf 16805829165) (lf 222127))))) (node (node (node (node (node (lf 9733) (lf 209221) (lf 9733) (lf 9733)) (node (lf 8468586023) (lf 7894516598079532) (lf 8468586023) (lf 8468586023)) (node (lf 8177645701663880) (lf 8175712672446478) (lf 8177645701663880) (lf 8177645701663880)) (lf 34019333805)) (node (node (lf 73355) (lf 11841667356696) (lf 73355) (lf 73355)) (node (lf 15450533427) (lf 17341768857654) (lf 15450533427) (lf 15450533427)) (node (lf 43603) (lf 7331840444631076) (lf 43603) (lf 43603)) (lf 34557255377)) (node (node (lf 48049799) (lf 15418957791267) (lf 48049799) (lf 48049799)) (node (lf 33737762475) (lf 15420844720206) (lf 33737762475) (lf 33737762475)) (node (lf 25475669) (lf 9023439901874218) (lf 25475669) (lf 25475669)) (lf 66451179)) (node (node (lf 46485129) (lf 6768201681630232) (lf 46485129) (lf 46485129)) (node (lf 17331157561) (lf 8174062599686152) (lf 17331157561) (lf 17331157561)) (node (lf 62245573) (lf 8389848737566780) (lf 62245573) (lf 62245573)) (lf 205711))) (node (node (node (lf 75403) (lf 214359) (lf 75403) (lf 75403)) (node (lf 23802500775) (lf 12530331708462) (lf 23802500775) (lf 23802500775)) (node (lf 11688645606021700) (lf 8385582761268244) (lf 11688645606021700) (lf 11688645606021700)) (lf 17074789935)) (node (node (lf 54337159) (lf 17339225536536) (lf 54337159) (lf 54337159)) (node (lf 64317093) (lf 16517672001594) (lf 64317093) (lf 64317093)) (node (lf 8599858840176788) (lf 6626916315456550) (lf 8599858840176788) (lf 8599858840176788)) (lf 9023792653377712)) (node (node (lf 113341) (lf 15420862808142) (lf 113341) (lf 113341)) (node (lf 50690747) (lf 16383591111688) (lf 50690747) (lf 50690747)) (node (lf 33866321) (lf 8175854674803760) (lf 33866321) (lf 33866321)) (lf 6849877879488034876)) (node (node (lf 5372023466279846922) (lf 13214573690904) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34410429616) (lf 7330462296989704) (lf 34410429616) (lf 34410429616)) (node (lf 64868007) (lf 8389851421921360) (lf 64868007) (lf 64868007)) (lf 214297))) (node (node (node (lf 76421) (lf 204137) (lf 76421) (lf 76421)) (node (lf 25681546895) (lf 7895478939196462) (lf 25681546895) (lf 25681546895)) (node (lf 16383207117966) (lf 6626091413294116) (lf 16383207117966) (lf 16383207117966)) (lf 123505)) (node (node (lf 13380115) (lf 15416559452206) (lf 13380115) (lf 13380115)) (node (lf 7664848407) (lf 8880643780942912) (lf 7664848407) (lf 7664848407)) (node (lf 16934037458070) (lf 7330466860392490) (lf 16934037458070) (lf 16934037458070)) (lf 125683)) (node (node (lf 84643) (lf 6415395885439000) (lf 84643) (lf 84643)) (node (lf 97855) (lf 14527771484202) (lf 97855) (lf 97855)) (node (lf 118501) (lf 9023578146135088) (lf 118501) (lf 118501)) (lf 9024618093459644)) (node (node (lf 6588487205) (lf 14176646372376) (lf 6588487205) (lf 6588487205)) (node (lf 15696546595972) (lf 8597924335351816) (lf 15696546595972) (lf 15696546595972)) (lf 119525) (lf 204075))) (node (node (node (lf 52240007) (lf 205173) (lf 52240007) (lf 52240007)) (node (lf 29647407) (lf 7261199237939254) (lf 29647407) (lf 29647407)) (node (lf 15192072781) (lf 8385997225615396) (lf 15192072781) (lf 15192072781)) (lf 15195218481)) (node (node (lf 55915157) (lf 13219146793018) (lf 55915157) (lf 55915157)) (node (lf 95803) (lf 8459669337063496) (lf 95803) (lf 95803)) (node (lf 56988313) (lf 7331291494119466) (lf 56988313) (lf 56988313)) (lf 64874167)) (node (node (lf 10347922430116870) (lf 7259958260816920) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 50691767) (lf 17620136928848) (lf 50691767) (lf 50691767)) (node (lf 117349) (lf 16799258171448) (lf 117349) (lf 117349)) (lf 17346904641)) (node (node (lf 49633963) (lf 6556823253969964) (lf 49633963) (lf 49633963)) (node (lf 5911824443228325896) (lf 6625951021549582) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62772907) (lf 201017)))) (node (node (node (node (lf 9739) (lf 211277) (lf 9739) (lf 9739)) (node (lf 14914708015) (lf 13767000756268) (lf 14914708015) (lf 14914708015)) (node (lf 20223499) (lf 7331837491841038) (lf 20223499) (lf 20223499)) (lf 34019330733)) (node (node (lf 53288587) (lf 13424765463576) (lf 53288587) (lf 53288587)) (node (lf 10774259677545490) (lf 7472306008916026) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108179) (lf 9021514951204900) (lf 108179) (lf 108179)) (lf 32408720081)) (node (node (lf 7656974857) (lf 16518487007296) (lf 7656974857) (lf 7656974857)) (node (lf 17205151229098) (lf 15421650026580) (lf 17205151229098) (lf 17205151229098)) (node (lf 32815701) (lf 13080339181616) (lf 32815701) (lf 32815701)) (lf 17351060346042)) (node (node (lf 61170341) (lf 7471889128649752) (lf 61170341) (lf 61170341)) (node (lf 17068593) (lf 9018624975064072) (lf 17068593) (lf 17068593)) (node (lf 60132005) (lf 8601229849581628) (lf 60132005) (lf 60132005)) (lf 211867))) (node (node (node (lf 6836920372497540) (lf 213345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25682075303) (lf 12805209617454) (lf 25682075303) (lf 25682075303)) (node (lf 6020121941324106766) (lf 6697145205284884) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32409245391)) (node (node (lf 7689) (lf 20434159128) (lf 7689) (lf 7689)) (node (lf 64322197) (lf 8458018995867712) (lf 64322197) (lf 64322197)) (node (lf 60999) (lf 7331290957248550) (lf 60999) (lf 60999)) (lf 30729779)) (node (node (lf 97430) (lf 17345805088852) (lf 97430) (lf 97430)) (node (lf 66419387) (lf 14523474927652) (lf 66419387) (lf 66419387)) (node (lf 30256771280) (lf 8176266991667248) (lf 30256771280) (lf 30256771280)) (lf 34560407229)) (node (node (lf 23533541003) (lf 8880226095370264) (lf 23533541003) (lf 23533541003)) (node (lf 102083) (lf 7330599735944200) (lf 102083) (lf 102083)) (node (lf 24754071587940) (lf 9023582441102416) (lf 24754071587940) (lf 24754071587940)) (lf 204069))) (node (node (node (lf 51718789) (lf 209261) (lf 51718789) (lf 51718789)) (node (lf 6697148857535630) (lf 8459665847402542) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 10892384841) (lf 6696735035905060) (lf 10892384841) (lf 10892384841)) (lf 15195757105)) (node (node (lf 14455020267667) (lf 17343526271022) (lf 14455020267667) (lf 14455020267667)) (node (lf 25683650215) (lf 8881056097806400) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 9019316733239338) (lf 23374361) (lf 23374361)) (lf 66448085)) (node (node (lf 84517) (lf 11840171038744) (lf 84517) (lf 84517)) (node (lf 8740695599) (lf 16795916888106) (lf 8740695599) (lf 8740695599)) (node (lf 117411) (lf 8316592432643122) (lf 117411) (lf 117411)) (lf 6886012574026480702)) (node (node (lf 14641550885) (lf 14588963235864) (lf 14641550885) (lf 14641550885)) (node (lf 60658375) (lf 8387367857063944) (lf 60658375) (lf 60658375)) (lf 119497) (lf 216365))) (node (node (node (lf 19149321) (lf 201607) (lf 19149321) (lf 19149321)) (node (lf 29655601) (lf 13218600222774) (lf 29655601) (lf 29655601)) (node (lf 25469513) (lf 16239836557348) (lf 25469513) (lf 25469513)) (lf 17343750705)) (node (node (lf 109205) (lf 14182433463354) (lf 109205) (lf 109205)) (node (lf 8202769947) (lf 17344184776776) (lf 8202769947) (lf 8202769947)) (node (lf 63051) (lf 9020141366966314) (lf 63051) (lf 63051)) (lf 67496681)) (node (node (lf 5299825684776764422) (lf 8878439388961816) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50165423) (lf 6624438387743752) (lf 50165423) (lf 50165423)) (node (lf 27576869) (lf 8316593774820412) (lf 27576869) (lf 27576869)) (lf 67500737)) (node (node (lf 49636013) (lf 7260510700989484) (lf 49636013) (lf 49636013)) (node (lf 29180138181) (lf 6204150870201358) (lf 29180138181) (lf 29180138181)) (lf 16805844525) (lf 199997)))) (node (node (node (node (lf 71301) (lf 210255) (lf 71301) (lf 71301)) (node (lf 14910510631) (lf 8459665578967084) (lf 14910510631) (lf 14910510631)) (node (lf 16108059722890) (lf 6625951826855956) (lf 16108059722890) (lf 16108059722890)) (lf 17349582640300)) (node (node (lf 45159556) (lf 13765812719640) (lf 45159556) (lf 45159556)) (node (lf 63794867) (lf 13219137093690) (lf 63794867) (lf 63794867)) (node (lf 6128983214411523140) (lf 9023439096567844) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32408707761)) (node (node (lf 20574709896) (lf 25812597824) (lf 20574709896) (lf 20574709896)) (node (lf 16793237037) (lf 16522772275296) (lf 16793237037) (lf 16793237037)) (node (lf 115421) (lf 6697973597108272) (lf 115421) (lf 115421)) (lf 17346914877)) (node (node (lf 31184735396) (lf 12802256827416) (lf 31184735396) (lf 31184735396)) (node (lf 25954187953) (lf 6696731277808648) (lf 25954187953) (lf 25954187953)) (node (lf 27577927) (lf 9023992073611324) (lf 27577927) (lf 27577927)) (lf 197903))) (node (node (node (lf 18092549) (lf 220075) (lf 18092549) (lf 18092549)) (node (lf 32128197295) (lf 7472304398303278) (lf 32128197295) (lf 32128197295)) (node (lf 28105873039) (lf 13076581085204) (lf 28105873039) (lf 28105873039)) (lf 32409231023)) (node (node (lf 41487) (lf 15416291016748) (lf 41487) (lf 41487)) (node (lf 32798499988) (lf 14594320930880) (lf 32798499988) (lf 32798499988)) (node (lf 126681) (lf 9020140830095398) (lf 126681) (lf 126681)) (lf 65922739)) (node (node (lf 33305) (lf 17347415701600) (lf 33305) (lf 33305)) (node (lf 50690733) (lf 16795915315236) (lf 50690733) (lf 50690733)) (node (lf 52837) (lf 8317829114798128) (lf 52837) (lf 52837)) (lf 34560400061)) (node (node (lf 25144678027) (lf 15413589088280) (lf 25144678027) (lf 25144678027)) (node (lf 5840188786643076100) (lf 14311925772296) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 24754071586888) (lf 9023997979191400) (lf 24754071586888) (lf 24754071586888)) (lf 200999))) (node (node (node (lf 10228231) (lf 209263) (lf 10228231) (lf 10228231)) (node (lf 8386960926002318) (lf 16516061388846) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 13040393801) (lf 8385584908751908) (lf 13040393801) (lf 13040393801)) (lf 17343766097)) (node (node (lf 18977855382532) (lf 13218609922102) (lf 18977855382532) (lf 18977855382532)) (node (lf 16930540709014) (lf 15418965672000) (lf 16930540709014) (lf 16930540709014)) (node (lf 59093717) (lf 12942094397482) (lf 59093717) (lf 59093717)) (lf 125653)) (node (node (lf 20079518696452) (lf 8456089481795608) (lf 20079518696452) (lf 20079518696452)) (node (lf 17062196791) (lf 16246162642992) (lf 17062196791) (lf 17062196791)) (node (lf 118435) (lf 15968178829368) (lf 118435) (lf 118435)) (lf 17347443313)) (node (node (lf 14645748269) (lf 8882974874460184) (lf 14645748269) (lf 14645748269)) (node (lf 60657287) (lf 8388192490790920) (lf 60657287) (lf 60657287)) (lf 29152811) (lf 201009))) (node (node (node (lf 52761223) (lf 217469) (lf 52761223) (lf 52761223)) (node (lf 50684591) (lf 17341768308790) (lf 50684591) (lf 50684591)) (node (lf 32401366729) (lf 6909078220601380) (lf 32401366729) (lf 32401366729)) (lf 6633810030940430384)) (node (node (lf 40185491) (lf 26221280314) (lf 40185491) (lf 40185491)) (node (lf 5660817894048293930) (lf 16522768597068) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113363) (lf 7331841249937450) (lf 113363) (lf 113363)) (lf 33081643224)) (node (node (lf 60649127) (lf 7049401782529048) (lf 60649127) (lf 60649127)) (node (lf 8740698681) (lf 6624850704607240) (lf 8740698681) (lf 8740698681)) (node (lf 30722629) (lf 8317006091683900) (lf 30722629) (lf 30722629)) (lf 67494625)) (node (node (lf 62216869) (lf 7049679344792620) (lf 62216869) (lf 62216869)) (node (lf 31325522569) (lf 7330463102296078) (lf 31325522569) (lf 31325522569)) (lf 16806894157) (lf 205119)))) (node (node (node (node (lf 71303) (lf 212309) (lf 71303) (lf 71303)) (node (lf 14914706983) (lf 6767929756511278) (lf 14914706983) (lf 14914706983)) (node (lf 5984586550283113540) (lf 11702189970452) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 15195756079)) (node (node (lf 45948555) (lf 15415080173592) (lf 45948555) (lf 45948555)) (node (lf 49637029) (lf 8459667458015290) (lf 49637029) (lf 49637029)) (node (lf 32939281045) (lf 8315216432485414) (lf 32939281045) (lf 32939281045)) (lf 34557239985)) (node (node (lf 29031214216) (lf 27700010060) (lf 29031214216) (lf 29031214216)) (node (lf 21732013667372) (lf 14525078206472) (lf 21732013667372) (lf 21732013667372)) (node (lf 49759) (lf 8316454725253168) (lf 49759) (lf 49759)) (lf 6849983639570143324)) (node (node (lf 31184734344) (lf 7472301445513240) (lf 31184734344) (lf 31184734344)) (node (lf 25953925296) (lf 9018899852973064) (lf 25953925296) (lf 25953925296)) (node (lf 64869095) (lf 8317831799152708) (lf 64869095) (lf 64869095)) (lf 220433))) (node (node (node (lf 70277) (lf 202083) (lf 70277) (lf 70277)) (node (lf 32123999911) (lf 13217526480942) (lf 32123999911) (lf 32123999911)) (node (lf 32132404879) (lf 8316450967156756) (lf 32132404879) (lf 32132404879)) (lf 8460704723606702)) (node (node (lf 21258761) (lf 13426113413166) (lf 21258761) (lf 21258761)) (node (lf 93751) (lf 25802872896) (lf 93751) (lf 93751)) (node (lf 108183) (lf 6274935689863210) (lf 108183) (lf 108183)) (lf 16807938645)) (node (node (lf 18979) (lf 32263437424) (lf 18979) (lf 18979)) (node (lf 66421437) (lf 28364533802) (lf 66421437) (lf 66421437)) (node (lf 58983) (lf 8389847126954032) (lf 58983) (lf 58983)) (lf 9024618900871356)) (node (node (lf 8245123388097674) (lf 7473263518194712) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 15696547384002) (lf 7331286930716680) (lf 15696547384002) (lf 15696547384002)) (lf 119527) (lf 208167))) (node (node (node (lf 43848327) (lf 218023) (lf 43848327) (lf 43848327)) (node (lf 12869165) (lf 8879268049220662) (lf 12869165) (lf 12869165)) (node (lf 29663823) (lf 6697147352768548) (lf 29663823) (lf 29663823)) (lf 15195230801)) (node (node (lf 76435) (lf 16517144830006) (lf 76435) (lf 76435)) (node (lf 21449081646104) (lf 14183076239432) (lf 21449081646104) (lf 21449081646104)) (node (lf 59093705) (lf 16790399774762) (lf 59093705) (lf 59093705)) (lf 33353271)) (node (node (lf 84613) (lf 6556270813797400) (lf 84613) (lf 84613)) (node (lf 25954186935) (lf 15971287879740) (lf 25954186935) (lf 25954186935)) (node (lf 124611) (lf 16243326221368) (lf 124611) (lf 124611)) (lf 17347437121)) (node (node (lf 25413638827) (lf 6556273498151980) (lf 25413638827) (lf 25413638827)) (node (lf 10890807817) (lf 9023435338471432) (lf 10890807817) (lf 10890807817)) (lf 62248651) (lf 202035))) (node (node (node (lf 52769417) (lf 213375) (lf 52769417) (lf 52769417)) (node (lf 63267501) (lf 8881879389356086) (lf 63267501) (lf 63267501)) (node (lf 32267148488) (lf 8386821859342372) (lf 32267148488) (lf 32267148488)) (lf 32409246385)) (node (node (lf 77459) (lf 14182024780864) (lf 77459) (lf 77459)) (node (lf 25416263339) (lf 33855961164) (lf 25416263339) (lf 25416263339)) (node (lf 128723) (lf 9021515756511274) (lf 128723) (lf 128723)) (lf 33356411)) (node (node (lf 8104935922943110) (lf 7893826718952472) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17331158585) (lf 6203737748031496) (lf 17331158585) (lf 17331158585)) (node (lf 64344805) (lf 8317830725410876) (lf 64344805) (lf 64344805)) (lf 199555)) (node (node (lf 6589011495) (lf 7050091661656108) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701663940) (lf 16236883767310) (lf 8177645701663940) (lf 8177645701663940)) (lf 6561611630829422636) (lf 198981))))) (node (node (node (node (node (lf 34309) (lf 211273) (lf 34309) (lf 34309)) (node (lf 6589009423) (lf 8457466555695148) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701662856) (lf 8316450161850382) (lf 8177645701662856) (lf 8177645701662856)) (lf 34020383461)) (node (node (lf 87691) (lf 13423423281176) (lf 87691) (lf 87691)) (node (lf 10770410849977362) (lf 7050093540704314) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109267) (lf 8176265381054500) (lf 109267) (lf 109267)) (lf 34557255345)) (node (node (lf 78361) (lf 15418975371328) (lf 78361) (lf 78361)) (node (lf 13081982624938) (lf 17344990083150) (lf 13081982624938) (lf 13081982624938)) (node (lf 25475661) (lf 9023577340828714) (lf 25475661) (lf 25475661)) (lf 66451131)) (node (node (lf 61170343) (lf 7049676660438040) (lf 61170343) (lf 61170343)) (node (lf 17070641) (lf 8314800089090056) (lf 17070641) (lf 17070641)) (node (lf 62245541) (lf 8600954971672636) (lf 62245541) (lf 62245541)) (lf 209815))) (node (node (node (lf 83595) (lf 210267) (lf 83595) (lf 83595)) (node (lf 25682075307) (lf 7471892081439790) (lf 25682075307) (lf 25682075307)) (node (lf 106063) (lf 9018901463585812) (lf 106063) (lf 106063)) (lf 6597710796861000750)) (node (node (lf 27829018247) (lf 17343520503832) (lf 27829018247) (lf 27829018247)) (node (lf 64317077) (lf 17342305728570) (lf 64317077) (lf 64317077)) (node (lf 8600133718083732) (lf 12941557526566) (lf 8600133718083732) (lf 8600133718083732)) (lf 9023792384942256)) (node (node (lf 57768084) (lf 16520374444110) (lf 57768084) (lf 57768084)) (node (lf 34007775931) (lf 14522663851022) (lf 34007775931) (lf 34007775931)) (node (lf 6345578553394901072) (lf 8316592164207664) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 6849983638762731580)) (node (node (lf 5372024290913567754) (lf 13764316401688) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34410428592) (lf 8174887233413128) (lf 34410428592) (lf 34410428592)) (node (lf 60657319) (lf 9023170124238928) (lf 60657319) (lf 60657319)) (lf 198949))) (node (node (node (lf 84613) (lf 207209) (lf 84613) (lf 84613)) (node (lf 32128196263) (lf 8880641365023790) (lf 32128196263) (lf 32128196263)) (node (lf 16383207115918) (lf 6204153822991396) (lf 16383207115918) (lf 16383207115918)) (lf 15195757161)) (node (node (lf 39660179) (lf 15419380908078) (lf 39660179) (lf 39660179)) (node (lf 15986880039) (lf 14182015081536) (lf 15986880039) (lf 15986880039)) (node (lf 111193) (lf 8174891796815914) (lf 111193) (lf 111193)) (lf 66448115)) (node (node (lf 85667) (lf 6556133374842904) (lf 85667) (lf 85667)) (node (lf 8740697655) (lf 15971283161130) (lf 8740697655) (lf 8740697655)) (node (lf 120549) (lf 16241715605554) (lf 120549) (lf 120549)) (lf 17347436095)) (node (node (lf 8200149547) (lf 7895888303269912) (lf 8200149547) (lf 8200149547)) (node (lf 101959) (lf 9020136803563528) (lf 101959) (lf 101959)) (lf 63296201) (lf 207147))) (node (node (node (lf 43855495) (lf 203659) (lf 43855495) (lf 43855495)) (node (lf 17064493) (lf 7894517940256822) (lf 17064493) (lf 17064493)) (node (lf 25469517) (lf 9019315927932964) (lf 25469517) (lf 25469517)) (lf 17343763025)) (node (node (lf 40184453) (lf 13426116558906) (lf 40184453) (lf 40184453)) (node (lf 8471737907) (lf 8881881805275208) (lf 8471737907) (lf 8471737907)) (node (lf 111257) (lf 8175716430542890) (lf 111257) (lf 111257)) (lf 64868023)) (node (node (lf 10351222040579618) (lf 7471064494922776) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 50691759) (lf 17620560576592) (lf 50691759) (lf 50691759)) (node (lf 28627557) (lf 17623895038008) (lf 28627557) (lf 28627557)) (lf 17343758913)) (node (node (lf 62216875) (lf 6767929488075820) (lf 62216875) (lf 62216875)) (node (lf 5912387943877871624) (lf 8314800894396430) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 65918635) (lf 205113)))) (node (node (node (node (lf 34323) (lf 212301) (lf 34323) (lf 34323)) (node (lf 14911036943) (lf 15416273442860) (lf 14911036943) (lf 14911036943)) (node (lf 61710027) (lf 8177087061991438) (lf 61710027) (lf 61710027)) (lf 17349582640356)) (node (node (lf 53302923) (lf 12803740038168) (lf 53302923) (lf 53302923)) (node (lf 5516420955310408722) (lf 7894518477127738) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 109141) (lf 8319476771639332) (lf 109141) (lf 109141)) (lf 32408720049)) (node (node (lf 14955017) (lf 16518897262656) (lf 14955017) (lf 14955017)) (node (lf 96829) (lf 8882982927523924) (lf 96829) (lf 96829)) (node (lf 32815693) (lf 14317294481456) (lf 32815693) (lf 32815693)) (lf 129661)) (node (node (lf 61164169) (lf 7894101596861464) (lf 61164169) (lf 61164169)) (node (lf 33849913) (lf 6204150064894984) (lf 33849913) (lf 33849913)) (node (lf 8601235784829092) (lf 9023442317793340) (lf 8601235784829092) (lf 8601235784829092)) (lf 198921))) (node (node (node (lf 68101) (lf 215393) (lf 68101) (lf 68101)) (node (lf 23802498703) (lf 7050091930091566) (lf 23802498703) (lf 23802498703)) (node (lf 6020685853485732878) (lf 7330463907602452) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32409245359)) (node (node (lf 12852745) (lf 26212367384) (lf 12852745) (lf 12852745)) (node (lf 64309909) (lf 8880231464079424) (lf 64309909) (lf 64309909)) (node (lf 6165082517612825622) (lf 8175715893671974) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 65923827)) (node (node (lf 97422) (lf 17345813477460) (lf 97422) (lf 97422)) (node (lf 49641133) (lf 14525085546532) (lf 49641133) (lf 49641133)) (node (lf 34418833624) (lf 8317004481071152) (lf 34418833624) (lf 34418833624)) (lf 34023009005)) (node (node (lf 31587130027) (lf 13764329508888) (lf 31587130027) (lf 31587130027)) (node (lf 104131) (lf 8315762161771528) (lf 104131) (lf 104131)) (node (lf 12674084653025352) (lf 8390129521055848) (lf 12674084653025352) (lf 12674084653025352)) (lf 207141))) (node (node (node (lf 51726981) (lf 197999) (lf 51726981) (lf 51726981)) (node (lf 8386960926004390) (lf 8881878315614254) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 13040393805) (lf 7330053738222628) (lf 13040393805) (lf 13040393805)) (lf 17343766121)) (node (node (lf 76309) (lf 23396678702) (lf 76309) (lf 76309)) (node (lf 24608853655) (lf 14594331945024) (lf 24608853655) (lf 24608853655)) (node (lf 25473609) (lf 6697285597029418) (lf 25473609) (lf 25473609)) (lf 129781)) (node (node (lf 20072002503684) (lf 7259820821862424) (lf 20072002503684) (lf 20072002503684)) (node (lf 17062723127) (lf 17620550615082) (lf 17062723127) (lf 17062723127)) (node (lf 120551) (lf 9020279879662642) (lf 120551) (lf 120551)) (lf 6886012573489609790)) (node (node (lf 14645746219) (lf 8459662894612504) (lf 14645746219) (lf 14645746219)) (node (lf 52792967) (lf 9020686559381512) (lf 52792967) (lf 52792967)) (lf 120427) (lf 219437))) (node (node (node (lf 9293625257364484) (lf 211325) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 10703754299202604) (lf 8458017653690422) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 29663817) (lf 16789594468388) (lf 29663817) (lf 29663817)) (lf 6633810031209926736)) (node (node (lf 55913093) (lf 15419384053818) (lf 55913093) (lf 55913093)) (node (lf 16524801579) (lf 15420836846668) (lf 16524801579) (lf 16524801579)) (node (lf 38427) (lf 8175853869497386) (lf 38427) (lf 38427)) (lf 67490521)) (node (node (lf 48062119) (lf 11977623100440) (lf 48062119) (lf 48062119)) (node (lf 50163375) (lf 6905913366551560) (lf 50163375) (lf 50163375)) (node (lf 30726757) (lf 9020281221839932) (lf 30726757) (lf 30726757)) (lf 34560402145)) (node (node (lf 31859237549) (lf 7893829403307052) (lf 31859237549) (lf 31859237549)) (node (lf 31327621829) (lf 6626363338413070) (lf 31327621829) (lf 31327621829)) (lf 14657821229) (lf 203069)))) (node (node (node (node (lf 75397) (lf 215375) (lf 75397) (lf 75397)) (node (lf 14914706987) (lf 8881878047178796) (lf 14914706987) (lf 14914706987)) (node (lf 14649955909) (lf 8385170444404756) (lf 14649955909) (lf 14649955909)) (lf 17349179197612)) (node (node (lf 73231) (lf 21917374488) (lf 73231) (lf 73231)) (node (lf 49112723) (lf 16517668313146) (lf 49112723) (lf 49112723)) (node (lf 6128138514200037396) (lf 6204154091426854) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557252305)) (node (node (lf 14863981684872) (lf 26222853184) (lf 14863981684872) (lf 14863981684872)) (node (lf 16794286637) (lf 17347406002272) (lf 16794286637) (lf 16794286637)) (node (lf 66435797) (lf 6909079831214128) (lf 66435797) (lf 66435797)) (lf 17346910781)) (node (node (lf 15966584522888) (lf 7050088977301528) (lf 15966584522888) (lf 15966584522888)) (node (lf 34544647869) (lf 6907837511914504) (lf 34544647869) (lf 34544647869)) (node (lf 27577895) (lf 9021518440865854) (lf 27577895) (lf 27577895)) (lf 206095))) (node (node (node (lf 9710085) (lf 221537) (lf 9710085) (lf 9710085)) (node (lf 32124526223) (lf 7894516866514990) (lf 32124526223) (lf 32124526223)) (node (lf 28105870991) (lf 16237689073684) (lf 28105870991) (lf 28105870991)) (lf 32138698415)) (node (node (lf 21258767) (lf 15419380383788) (lf 21258767) (lf 21258767)) (node (lf 32795871380) (lf 15418957797440) (lf 32795871380) (lf 32795871380)) (node (lf 111255) (lf 9020690585913382) (lf 111255) (lf 111255)) (lf 8813030826419378)) (node (node (lf 49689) (lf 17347424090208) (lf 49689) (lf 49689)) (node (lf 99005) (lf 14522670142502) (lf 99005) (lf 99005)) (node (lf 54885) (lf 8388197859500080) (lf 54885) (lf 54885)) (lf 34021432029)) (node (node (lf 31590276779) (lf 16513104910360) (lf 31590276779) (lf 31590276779)) (node (lf 5840189336398889988) (lf 16236078460936) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 63296231) (lf 9023586199198828) (lf 63296231) (lf 63296231)) (lf 202023))) (node (node (node (lf 10231303) (lf 211313) (lf 10231303) (lf 10231303)) (node (lf 8386960790473870) (lf 17340695115822) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 21274185) (lf 9018903611069476) (lf 21274185) (lf 21274185)) (lf 17343766065)) (node (node (lf 18977856170500) (lf 13426115510326) (lf 18977856170500) (lf 18977856170500)) (node (lf 16929599868054) (lf 8882980243169344) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994505) (lf 13079533875242) (lf 56994505) (lf 56994505)) (lf 66448101)) (node (node (lf 10280714512909316) (lf 8878301950007320) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062196783) (lf 31999188024) (lf 17062196783) (lf 17062196783)) (node (lf 124651) (lf 16243057784888) (lf 124651) (lf 124651)) (lf 17347443297)) (node (node (lf 14645746213) (lf 16513108598808) (lf 14645746213) (lf 14645746213)) (node (lf 102985) (lf 8599298724896776) (lf 102985) (lf 102985)) (lf 28087851) (lf 203057))) (node (node (node (lf 40178309) (lf 219517) (lf 40178309) (lf 40178309)) (node (lf 63267503) (lf 8880642438765622) (lf 63267503) (lf 63267503)) (node (lf 32405562063) (lf 7331290688813092) (lf 32405562063) (lf 32405562063)) (lf 32409246441)) (node (node (lf 78487) (lf 13769707917376) (lf 78487) (lf 78487)) (node (lf 5660817894048289818) (lf 17347405463628) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113355) (lf 9020691122784298) (lf 113355) (lf 113355)) (lf 34424344792)) (node (node (lf 60640903) (lf 12527365811224) (lf 60640903) (lf 60640903)) (node (lf 17071677) (lf 7328538151626760) (lf 17071677) (lf 17071677)) (node (lf 30722597) (lf 8387374836385852) (lf 30722597) (lf 30722597)) (lf 67494593)) (node (node (lf 62225069) (lf 7260785578898476) (lf 62225069) (lf 62225069)) (node (lf 31329723081) (lf 8315625528123406) (lf 31329723081) (lf 31329723081)) (lf 16806894125) (lf 209815)))) (node (node (node (node (lf 75399) (lf 217429) (lf 75399) (lf 75399)) (node (lf 14910508559) (lf 7471617203530798) (lf 14910508559) (lf 14910508559)) (node (lf 11687544482993220) (lf 6626364143719444) (lf 11687544482993220) (lf 11687544482993220)) (lf 17075330639)) (node (node (lf 54337163) (lf 15419375140888) (lf 54337163) (lf 54337163)) (node (lf 49637013) (lf 8881879926227002) (lf 49637013) (lf 49637013)) (node (lf 8600134121530564) (lf 6626778876502054) (lf 8600134121530564) (lf 8600134121530564)) (lf 9023792654438608)) (node (node (lf 29031213192) (lf 30107549772) (lf 29031213192) (lf 29031213192)) (node (lf 21732014455340) (lf 14311926571016) (lf 21732014455340) (lf 21732014455340)) (node (lf 48719) (lf 8386823469955120) (lf 48719) (lf 48719)) (lf 6849983639570143292)) (node (node (lf 7931189803) (lf 7894513913724952) (lf 7931189803) (lf 7931189803)) (node (lf 17618139969712) (lf 12112896221192) (lf 17618139969712) (lf 17618139969712)) (node (lf 61197991) (lf 9021519246172228) (lf 61197991) (lf 61197991)) (lf 198933))) (node (node (node (lf 39129733) (lf 199017) (lf 39129733) (lf 39129733)) (node (lf 25681548943) (lf 7895066622332974) (lf 25681548943) (lf 25681548943)) (node (lf 32132402831) (lf 8386819711858708) (lf 32132402831) (lf 32132402831)) (lf 16524813900974)) (node (node (lf 41521) (lf 13770113454126) (lf 41521) (lf 41521)) (node (lf 8470687283) (lf 7473268886903872) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 12117459623978) (lf 126663) (lf 126663)) (lf 25580319073380)) (node (node (lf 20003) (lf 33865661564) (lf 20003) (lf 20003)) (node (lf 96941) (lf 14525087119402) (lf 96941) (lf 96941)) (node (lf 58987) (lf 9023165829271600) (lf 58987) (lf 58987)) (lf 9024618900863164)) (node (node (lf 8245948021818506) (lf 7895475986406424) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14595424355460) (lf 8175711867140104) (lf 14595424355460) (lf 14595424355460)) (lf 63296229) (lf 197931))) (node (node (node (lf 52236935) (lf 219505) (lf 52236935) (lf 52236935)) (node (lf 15179472429) (lf 12806283359286) (lf 15179472429) (lf 15179472429)) (node (lf 13040392777) (lf 7330466055086116) (lf 13040392777) (lf 13040392777)) (lf 15195230769)) (node (node (lf 55913107) (lf 16518894641206) (lf 55913107) (lf 55913107)) (node (lf 41892737590) (lf 15420031539272) (lf 41892737590) (lf 41892737590)) (node (lf 115417) (lf 17615036641322) (lf 115417) (lf 115417)) (lf 126707)) (node (node (lf 117413) (lf 6767377047903256) (lf 117413) (lf 117413)) (node (lf 25954186927) (lf 16246165788732) (lf 25954186927) (lf 25954186927)) (node (lf 124579) (lf 16383181627448) (lf 124579) (lf 124579)) (lf 17347428929)) (node (node (lf 46488235) (lf 6767379732257836) (lf 46488235) (lf 46488235)) (node (lf 14116229701) (lf 9023572777425928) (lf 14116229701) (lf 14116229701)) (lf 62248619) (lf 205107))) (node (node (node (lf 13764332424324) (lf 215423) (lf 13764332424324) (lf 13764332424324)) (node (lf 32397157037) (lf 15417623494710) (lf 32397157037) (lf 32397157037)) (node (lf 32271082190) (lf 9020140561659940) (lf 32271082190) (lf 32271082190)) (lf 34557255401)) (node (node (lf 48049811) (lf 14182435036224) (lf 48049811) (lf 48049811)) (node (lf 25684698795) (lf 8881057976854606) (lf 25684698795) (lf 25684698795)) (node (lf 128715) (lf 8319477576945706) (lf 128715) (lf 128715)) (lf 32831035)) (node (node (lf 46485157) (lf 8456776676568088) (lf 46485157) (lf 46485157)) (node (lf 17071665) (lf 6625950216243208) (lf 17071665) (lf 17071665)) (node (lf 61196997) (lf 8388199470112828) (lf 61196997) (lf 61196997)) (lf 199939)) (node (node (lf 8468586027) (lf 13217244938284) (lf 8468586027) (lf 8468586027)) (node (lf 7614145052117128) (lf 16374323245070) (lf 7614145052117128) (lf 7614145052117128)) (lf 6561189211801688108) (lf 200005))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea97a9709caae31d41ab04296e206a9c2305997494f8c10e0dc53c74f182de4f85c1f11d80c60de8a9e0be4cff2cd8cfe31d5c1b4338fdd702ca363a15bfb09f83f60b382d216480ae5e4847e5b85beb0fd827e16182ce0b28b3202b97aa12196e15cbcca62d6424b04386560929bee0df96472f38a0158fc6860928f1230b542705996e11dcc7522ba89261dc50c74358fb13a2c5d218c4e7b39e89f23a250c31d58789034c0d2262509b42990c9411d0da3ea502f5ea96e20458c813c3cf0e42650034358f653c1cf063db4ffb2e983453c6cc1e3c4cbb62ee8a013c2cbb231d4f035cc974a5e683fe1669791170c5fa1704efb3da8d574368f8106ac2fe06a458b112837506ac1aa5eb858a3554d83062850d2b7ce72308494f1088efa5cc458b253979206a97ae2b785ce1624adf3608ade5cc4efb0fd843a10d9be92b7d7160f4976a253979216181aa5eb827e2b796ee0a2810e0c6854a5e8975a2cb818a1438fb63c08f6a0b383f610e837a2f297a9360d76a25397925c5858606a97ae09f8ade5bb8422174831a15297a25d68b2e06282ce704850d253c1aa5eb894e155977a5e98d825cc839e2e9971609f8ade5bb976a152975a0628582175850e3ee8f063e19bfa0d34d8306a97ae5c58ade0f4976a0a2844e023831a15297a25d6858204396ee5d6818a2cb827e590837a0dc8ab22f285ca5ea850e3ed8f023da82ce203843e02896e20168252066494f06a97ae2538d571559779315db82068494f06a97ae2c5971609f8ade5bb83d25da828a5908d5625397320c6854a5e8975a2cb818a16085d61438fb63c08f6a5718c565b886e61ef4d5718781aa5eb8b160f4828a5908d261c28c565cc8bbe11383760de86060478a0239b8c2d315c1aa5eb971609f8ade5bb976a152975a0628582175850e16f8fb24358fc5253cbbe1138c220de8e6e3979be1162c54a5d641ab5c581aa162831a5e8458b0f49c0a5d6976a161979214e977a09f8b2e1628e1e38d8e2a5e997b22c387323498c222e78bb22ef97aa5cc842a1ef96e204195c63da8f023e0835218a83491efc466141458f1c19291162cb2e2b48ade5bb8ffa2d887ae4318d824308efa3d9976a2b48ade5bb8b2e3fe8b621eb90c636090ca3c290022d6858e162858602787be5e5409f1d5809e2c687811efcade5bb87ae43183d22b48d72591963e59087521d880721ef87b21dc895e411904a3c68f12415902e43f894e31597a620d8bf232d8a4e50997b23b59421315d09e41c8c8a2cb8ad209f96462c38c262e78bb22ef8a865ea97325cb8d5632795c63a58c562058859431c91e2499796422c7560278b1a1e14ffb2b48ade5bb90823c090c6360891e24997963d0c7560278b1a1e245c32ef837d06ad7162b796ee0c697a22b48b2e06a891e24997961d5809e2c687861eb8b624228f0a3f385c106ad7160c697a22cb8ad22b796ee3fe97961d5809e2c681aa2d887ae1e041ab09f907e4208efa3c08f663d0880e00081a93fec31a5e88b2e2b4827e2b796ee01c8ffa3228b5a41f90823be8f023d98f4220381ab00581a93fecade5bb80721d887520c697a22cb83d22b4827e3fe8efa3d982ce1708fca3c08ffe431876e7068d81170c5c25da5c1b0f49c0a5d68e1e70697a638d853a5de5c1b2c38c222ec8bbe5cb4ffb1d48ad23fe907e43087722d68d822fa8e1e30a97a5253ca322535c174358f7d702d76a160827e3568ade5bb818a1458fb23be8fc6170db821704adf0f4976a2b797a62c382fe0c68552151855e5c597a25de975a5eb827e2cb85822b48d5a7028e1e38a97b23498c222ec8bbe5ea973210a85d60b38512704cf6a703d0da3ed4adf1548546157977a5d697ae38d8ade702cd5a0a1976a0bf831a5c597a21608d7e4308efa3d98fb220380161455c0726b9c0328c89456ffc44e0dc5bfb0f481026fdc08e04a50974259bf34338f556fbcbd2047837d41ecf0641e8a856fad6e25ea81162f2837930cca2226a8a590fbc3ee30acc2a2a38c31571c28202b84260b455bb6fa95ba57088a657155bb23488ba56e470b5de97b21c297696fac8de23188ae5785be702a8b2e0b45be30478a016f7c66e1d35bdb0458bbe0e0579b5c5974a0fe97315cbd72e10a97aa1ed97995cbd7321ed972d6f5c4da13092d56f4c90e26a89896f3c9be3ba8a5d6f2c5fe14d8aae0e05bc72f383796f0cbc631c5bbf1868e163848ac5203cb2e0b5480320389662005bbb1d5893a2c487896edc7562c681da1e24bc72f18bc22805bb32078a022f088916ebc9ca08e5bab4168b6b43990392d9cb6a29a8b656e9d0e64165ba353d8bea53e5b9f205883d40dc8222244f173c59035198ce0e0d586621855b9b1e5888d320cbca0e04c7f3208a9e31f5b97273823908fc37a2f38bd2280422b08f896e08a5b932c98baa3145b8f12482f96e2cc0a3068ac56e1cca23259b056e0d6ee08597696dfd7aa5e98c9a5d25b7b0448a016ddc28210b85d20d15b7309e82a5) (ReplayFast.packedGroup 6 0x4358f6611093e6174973272b858a0dc9c5a045859e09944430a59c720a78f564338fde5da86ea06a86fa0cc870a11097a67338e8a5cc44430a59c720a78f564338fde11097321749cd5110c50213a81aa1be83325e8870a0a5858a0dc8bca71681165ea857a5b88c8e11093c524ec1aa5e486fa0cc93e26fa97a606a97065e88ada24e8f524368fca5da853e33f86e66e085c533fd7a215081aa5c18ada24e8f4e4358f7e33f8f52436908273d9cde3785cf71c2850533fc1aa5c1827a0fd844a11797325b88ba633f5cdf06a97062b68c8a3438b5a2c997a96fac70a6fa53e306a97921be83321c282964f897a66fadbea734cd2639a8c29733cbbe1625beb5e497b21be97a206a97062b6893a3d490da3f29cfa734493b06a970609e893a0aa46fb1c2976a0a581aa5c1830e5c585862539cce6fa977a73d97b21be9cdd73dc70a34c873673d81aa5c1827a0b382ca2cc80ae5ea96e2728c46e1415beb0a5870a253976a16181aa5c1827a71c829e3d390d63d99ca20b397322cc9bea5ea8bca0dd5cfb14f9b8173dcf664358f4e73cc1aa5c1827a150853e5eb96ee2bb806e0aa5cef4358f4e0a75ceb2d196e2739c0c60be5c7306a9c725c15cd35da86fa1715ccf09e8fc63f390d64298f663d682ce0b28a6a00082a94f8c1aa5c1839a5cc844a4f8470b0f68709731cbaa70d470b0e1977a5da829e3d490da3f2870a08387061715c975ea96e271dcbaa10c8cff0418349315cc560be470b0a5870a5c58cfe031845e0ef97320e1976a0f6977a0a78f564338fde31582fa16697921ba8e89315c0c60a78f5a4298f463d390d63df8aa22a982ea2d197aa2ea9cd20a581aa5c1827a14d85ca0d38102006805a0228c5533fc70a5c59c760ef97325b88cfe0fd84325ea8b4613e8c753caccb656b4cff0ef9732041870a5c59c760e1829606a970609e83da5de8cfe116859a0a78f4e4358f7e3ca834a2e98baa5e997aa33e8b4631e82fa21380a204d429f06a970609e829d33fc38606a970609e979217483423e190ce3d582a22b983e25e9470b0ef97320e1976a06a970633f870a721d6e2354c0ae109827a35482d229a8a760a89c967364d5309e8f663da90d64368f4e3e082a229b9cd933fc1aa5c1838609e979216183da5de9ca24358f4e0a7c2a2713829e2b997ae1e297a51c2c1aa35483be5cc9c865ea9c760b18cfe0f6838606a970609e870a0f897a62b982a23d490da3f29cdd33fc46633f5c8706a97060e1827a2ea842a2cc9c360b390d63da8f4e4368f820d280067314d5311984f60b19c7606a8d5272197aa33fccfe0cc5c875da81aa5c183be5cc838609e8baa10a9c364358f4e72192be1c1977a0a883de2b997a5721c1aa5c1827a6e082a21539c85354d7b213d857a5da81aa5c19c760ef97320e1871e7399b8235485ca17c977a7339c4e38a8f5a18d8fe34298fe1354c1920a581aa5c185363548d6214f97ae5de8aee7138e2a3d6909a35f5ce75da871e11981aa0b192be10a84fa0cc97aa738cb3631d5cdf16f9769733c54e5eb5c770e183e20f697a65de9c7615e9ccd736c1061098349733c1aa5c1827a2b9976a0a88f564338fde3d490da3f2870616e9b8215397ae38d863d71dc3860ef973273397165da81aa5c1827a0f897a62b983da5de82a23d390d63d98f7e71d97923d590ce3f784f61389cd617286e1735d76a1c1863170dc42a70d5cd306181923155c372cc9c35315c1aa5c196ee01b8c5571dc58671d5ccf06a97060f897a62b983be5cc838609e82a20f6977a2e7838606a970609e8f4e4358f7e733834e1729cc9733cf524368fca5da83da5de8a9e0a581065b880c611782fa15e859a5e486ea16f5ccb2e781aa5c1827a0d3834a17483f65e4859a7165cc70e181aa5c19cc309e829d72fca222515cbb3719cb72718b9a37a5cb309e843a0b35caf112844e5c59bea5e45c8f0459c8d72aca3639f5ca74358f4e0aa5ca33d98f7e71d5c9f06a97060e5827a6dd83425ea810611b96e1726ca760b65c977058f4d724c3e230a50074149005723c4520de5c8b3878c1e2a28c75721caee5eb5c834008f4d71fca360935c730e583ae5cc97a60438bbe71c5c7b02b82d971dc42217483460d08a7600482d971cc3be0df5c6f1e7805971ac752249876d719cbaa718c346717cf864338f560a85c5b0a58a9e2ab82fa00f85356ddcbaa6dd5c573d490461375c430a583f67109c5300e804a0be8aa214d5c430fd829671482fa00f80c614d96e22ab84027105c530fd8a9e2d183825ea84065cc45c30a581aa5c183860e283a65cc97a604385c124ec06e6fd478b2c181aa5c1805e01d806e5e596ee1d5893a1e25c4f09e8aee0a85c4b3df8f660d1834229d80120b45c473d590ce3f78631710c3825cc5c3f3228c1d70ec9ae2625bbb09e8ada0ab4df30269bb9378cde225a8df1421d0ce4215bf709096ed06ac2b206a9bf570dc2823d98f7e0b480120d25c335ea84965b85c2f3e18f065715c2b)) (q (ReplayFast.packedGroup 6 0x30880ae1648c8a349880e5ec8f6e3a390ce4288c4d162c00e5e4805e5d681aa5c1827a16283965cc845211296e25c580ae164893a203458f1e2800e5e483f6017975a06a970609e84165de858a0e59732114844a5b8971602b859224e82d9162c05e5d681aa5c1800e5e485ce0fd827a0ab8f4e4358f663df834616797325c584521649c7a5b844170f78d1e39c8c290d3c2da0048351003c1aa5c1827a00397161168472123848a5d297325ea96e20e2870271d400f06a9706105973200397a60e6834d003c58a0039779162c4165cc81aa5c183960d3400f003834f105834e5cc400f1059732017975a06a970609e83860e2974a119846a5b897aa2ea8b325718f663da90d64368f4e41d858a5eb8aee35682aa0038a85162d6422c1963d106ce725eb4417017975a06a97060a4844e120974a5ea8b326fe8f664358f4e0a783a20e9977a5e985f617e434f0a78f4e43581aa5c19cc63549c31017c34e06a805e0c943ff02280590d3c34e106829e3d690a64328f5243690823d390d63df805e5d2829606a970609e83fe5e4859a710858a7168e8a10583825b897320419c760d297aa29b8a7629f8ba62d197a60be858e00f833a14d8af635897ae3078e1e35f458b0ff9792106829e3d390d63df81aa5c1827a11c848e1229c965cc44171c283390ffc1aa017974a0ff857a1068296105833a1c29425106c05e5d281aa5c183a21709779105c05e5d2834e0ff857a710976a1bc829e3d38f5243590da3df8faa13784165cc858a5b88492106458b0179c21105c34e017829611e85fa6df43ff5da805e5d286f20d381aa5c1829609e83fe0fd858a5cc847a17e97a66df8ae60e984de10582a117ecbbe04383ce0df458b0ff83f65da805e5d286f206a97060e2829e3d38f5243590da3df8faa137841a1249425106cc8a5d281aa5c1838a5ea9b7e6dd8cae5de97b239a83ed0ffd76a06a9706017974a0ff97321bc838a0a78f524368fca16f43ff5da805e5d286f20ff810e0d3805e5d282960dc8c820e083862ef9b7e715829d105d0463d443ff0d3805e5d28296106841640b434f5da81aa5c1805e5d285ca0d397921bc83fe5cc85fa5de83a21624f031618b3272c470b2cf9ce50ffd76a017974a0d397921bc85ca06a970609e838a0ff870a0a78f4e3d490d64368f7e7128faa0d083465c584de0418b9e2d18c8a5b8849231d4c5739c8b0630b470b0d39792017974a0ff81aa5c1838a172827a5ea8baa0d187033e190ce3d5829d0d3c5ca06a9706017974a09e85fe17c97320e2829e3d390d63df834e5ea84062ea83450d3c1aa5c1805e5d297320e2829e3d390d609e834e0fd848e71297150d3d76a06a97065de805e5d297320e287020a78f564338fde18d8f5243690823d390d63df834e2e78a6e29d8ba65e99c8a163cc8a33b8b5a5e8434f017974a06a97065cc838a0a5827a0d38346041979a3c09ce914fcc9e2d6405f017870a0a581aa5c1858e33f97323159c720e6977a5e99cf214f8f524368fca73497b25da9b821c785c5315c2961c2805e1638cfe5cc81aa5c18c5611684667219715315cc564ef97a9315c05e0a5870a1638cfe5cc8c565de872a06a93c61418d060cc53c701782961c2858e33f9732315977a1ca93c54efc05e0a5870a1638cfe5cc8c565de872a1418baa06a970609e93be5e98ae60a88f4e4359c365c593c716686e14efcd2634785423784cff0439bfd315c29e3d390d63df805e315846a70a93bd315ccfe5e9829e3d390d601782964f193ce5ea8baa70d971616680c631553cf06a8bb233e8c762d18b360cc53c733f97a6163829e3d390d63df805e1c2829606a970609e96e20418d525c5859a7329c765ea8b4633e82fa00f85362a48c253a2c2967144cff0a78f4e4358f7e017829606a970609e8ba64ef8e8a00e81020428cfe0d253bf06a970609e83f6119834a04196e13a2c70a0a78f564338fde5da812a0229b8208a87064a6929218f8bea14092a9253c02604a458f01785fe5cc81aa5c185f25de8396172829e3d390d63df870a09e894e0d08102163494f01785fe5cc85f21c282960fd894e00e810a33fd6e210c84265ea97162d1859a0be494f06a97065de8396163d76a04a808a1b09b8208a858d110cb4633e8c7510bcb0639f405f110842e06a9706195977a0e59732110842e1c2976a0a581aa5c1827a17e810e5de812a0eb805e02497a65e58bbe2bc837a72b893b7298f65167c3f61129c9e5cc442f10b86e611085ca16746fb7068f55167c6425de858b711829d10bc44217297921c2829606a970609e858a5cc842e5c5894e73b9c4910bc58a5cc844217281aa5c1827a0c397a22b6842e0fd846271997a910bc1aa5c197a22b6858a5cc844214885ca5e4829606a970609e859e0be8b465ea8baa10b9c61167c0c60338265162c4425e4870a5da85fa5de86ea0a78f4e14890d64f38f6672b93be1ac9415110d7921c2976a0a581aa1be833224e977a1ba9c720a78f4e) (ReplayFast.packedGroup 6 0x405d0d240550f330390f13b7ca263b750f33008ac5433d0f629090f23a54fbb4338fb95ebcdc65e8cd9e379579b3808a421aa8dba3a550433718ded403d02a403492f242892d3f9c9b23f94ff741a90413cecff63ce502b43d90294f8ce0e1968d9e39f4eff383865a3bf4b4f0a48b4d3b7cede4f857972a090ad3f9c90e3f950b742e90b55e4c96e2618de53f9cd9a3f9576b23a9b993edd1023e8d0ba3e843ff06e83fd077c1de3ed53e70818265169c90e28c81da4f945a31688986169575b36c8945411c9c207d90455c5c66e09356ef2439c053f5d0e63f55643242876624a563f01e81293f0d0f63f04e7328a81ee270825a0958a5e1cb8e72093493b28c8939509c90e70053e726d89454f8c8f226e8a554f3c1c64f1ca361a1824d4efd10240cd0ba40c50e33b990cb2898a5d235c99e2358a4d428c13a01650672738de6261904707182312dfcb6e2df903b3818e7d39dc9be1e24b7f2df8ac63008e0a39d502f2618ff31b082593f9ca2e2514fdf2439cbd3d2d0d23d24fbf3708dbe2b14fb706f80593ecca36383866639f42db0b690f13eac90e2514f8b2bd8c2124fc90e24f4f8341a90653dfc79e2624f6f3628da62b14f67148860d3d5ca363a04eff14886113a3c9ce08c4e7308e810a02c880d39ac6ca1444e4327383c9360ca2a0934c572718b8e37b4b9f07a81f201645c326f85c12d3cbbe0de4adf4158a8343d90f129fc52216a4a6f2908dba1a78e9529ac1c6093493b072824d209cdba1a782ad203c1c206c80591e2ca2a29747031e588091bcd0e643845c328a8ef2297459f1f3859340e858f4399011162c9ce106451b1b5851308182590abca4237e8eb20ab8e9612bd0e243990f90d3c9be0d3441b07b8231105dba643843cb07d82310eecd863658ac50d3ca263b58a5d0b6d0f63fc42af3ac82ab37e8e410a9c826280429f26c8de5017c0760a940232d38b4a262400f2f28c75002c05e5d681aa5c1827a002974a008800e0e1838a0e983a25cc97a65de8bbe09096ee01b818a0a782aa3d390d63ec851a3568c565eb429f002974a06a970600383a65e9838a5cc83a25de83862ef8aca2bb841a30b400f008800a5d2800e5e483f6017975a5da857e1bc829e3d390d63f986b5092caf630940230039792017975a17897320a485ce5de83ca5908249002c00e5e483f6017975a06a970609e80225eb8aee35682ae1789732114844a11596e25c597aa02b85922cc82da3d98f6a43590da3d38fb6145800a0aa42af017975a00897ae35681aa5c1800e5e483f609e82ae5cc834e5c5845e16296e204183523e190ce3ee851215f97690d3c2ae5cc805e5d680225eb8d5a06a970600397920fd827a16485123ef90a63dc8f8a0ee96e211b97aa2ea8b320d343bb04180ae72683510abc05e5d680225eb8d5a06a970600397920fd827a114844a11596e25c597aa16480ae2cc851270482d9008c1aa5c180220ab8aca2b98ada5e997a234783ba0f083df2ef8c250eec0220ab800e5e4805e5d681aa5c1973217883ba5b8845e5c584161648f8643383dd105c00e5e4805e5d685e206a970600882ae2b697a22b997a60fd9c9e10597790f7ca7209e83dd0eec00e0ee81aa5c180220ab8ada5e8812e0c384ad0eec0220ab8a6a00397920fd805e5d681aa5c1827a115846211b97325c596e2178859202b81060b68efa0d4402300397920fd805e5d681aa5c1827a2e78a76162971616480225ea845611b83ba5cc96e25e985e202b81062c18cfa0b68f6a4368f820d09c9e0e18ade5de4023017975a003979216297161648a762a08b9e0fd81aa5c1827a2ea8ba25cc97a60a484520f0878a5b880ae0b68f6a4368efe16385ca173837e5de8102008818a15696ed163c3f606a970609e858a5c58a76017975a00397921648baa5cc84525b880ae0b68f6a4368fb629f8511162c44a1189c2a5cc42af0039792017975a0ab858a164971611897aa2c9830e5e8458b00397920fd805e5d681aa5c1827a16297aa115846211b97325c596e217880ae04183523e190ce3db82c9162ca7a00397920fd805e5d681aa5c1827a2cc9716112845e5cc96e217881060d48f8643383df3ee85110eec00e5e483f6017975a06a970609e8456118846e5cc97165b8858e16480ae3e18f060b642af0f797a600397920fd805e5d681aa5c1964216290da3d48f823ed858e5cc82920ab85ce5de83ba09242af017975a0039792112971616481aa5c1827a0ab83ae5de8d826fd42af017975a0039792112971616481aa5c1827a143800a0ab458f09e85e20e68ff9162cf6a0f797a65da800e5e483f6017975a06a970609e9cae5cc85e20e69c5e3fe43df00397920fd805e5d681aa5c1827a1e28b0616397a2162977a0f78e72167973217885c25c5845e5b881060d48f864338f5606a970617dc27a0aa45c30039792017975a1e283f606a970609e859224e82cd167c00e5e483f6017975a06a970609e845211284562ef96e25c597aa))) (q (q (ReplayFast.packedGroup 6 0xa0838a01746fb0e583a2666463f0a886fa18f5deb28288e24335de73058129433d0ce28e5de31d9892d777cf8228e4b4f0f38b4d776c0da0895dd71e588ea2025baf03e81f66eb5dd312b8e95433d0ce4155dcf2718b8e1fe5dcb00a80fd771c4ca3108ce5770c1160164ffb0458ff976fcd9e3785dbb2bd8e7976dcb5612c8ce976cc1165c15daf2fa884576ac10e0de541b23388da5065da71d78a01768cb7a6dd5d9f2e28de1766c7666b85d971ab9cdd764c2de0ca5d8f0b88325762cb9a37b5d876dc9d834028f6175fcea61e25d7b270878975dcb923785d732c2878175bc13e0955d6b04b8255759c07a743492b24a9c8e2125d634248845757d01a2115d5b36e895e43f5d5726d81ca28c89423ea8b1208a80ee1e05d5325f8809753c7962205d4b024877d751c9ce6fa9d4327394132e48ded298d4122985c87282899222f87667215d3f0999d3b04e8146016451f031851d298c58a298465b383865a3a15d3736e9c7574ccb8a2b15d2f07b825574ac9ea0935d2740c9061748c1ee08e5d1f2bf9d1b02490c108bc1ee08b5d0b0718229740c13e052880d72fc9da2115bf71e588fd505cbb230954130718a61503c0ba0ca540b0249cc9501d0324408e9d298ca626fd54031a18e81167c766285859e24b4a630d38a614a4c19e4f150130229cc9298d29209b940a28a90122259d0a2988eea50350134a490122669405404d29209b940a28a90124a4826e6f394094ffc1da25053fb0248781404d4064a4826e50289be50093fa503929209b940a28a8a5e3a99412286941637e901235c93fe1d98bea6e0c92a6e08e39404d4124a4826e5028a2a297941637e8ea60368a1a4ff87662fa9b9e40490fa1f38b5637a898636d9d016e7d01e2125403503929209b940a4ff8a2a26e8a5a23994022058a5e3a994122fa8a1a2e6941637e9b9e72f9d1a38e8d7237a5d1b43790ea40a90b621781663385cbf2618db60958e9204b9cbe4405d0b22588e2237940a74293f9745c8564ef8e91744c14a0955d0f0428129742ca2a741c9ba2965d03096868a3a55cff04b9cfb081825573dc8462768e3973cc2ea3738b5173bc08603f5ce71998e0e7395ceb02c80fd3dfc0c23df5ce73a08e7e2808b062ee8c25737cc423a65cdb37e8e91735c806734c97e37b4dcb372852a35b5ccf2768e91732db7a04a50ab26a90a9731c81e316888172fd032217459301f80fd149c7ce164892907fc1fe1494be32f88e3972cc07a04a803a03f487b2f1887a20a5caf1e58885608cc4604c9821729c7922165c9f2d6904a4205c9b021877d725cb0637a509f26f8eea299420b082909d295c9be3b58a556eadbaa24a5c8f408903d722c8624ef8e99721c92e2da905a28e4f173c590bd71ec1fa0165c7737e8e9571ccbea3385c6725b8255707dc1e20145271498199718cb121e05c5f26f9c5728a8a59501c9465015c5307e8199712cafe1e05c472058855710c5221685c1f25f8de96f2cdc60be5bb731086b23a75b8f0b785a143dcc3e21550e72e68801436cdc637a50d71e587f9434c07e021894142ec0be26250ab2888a55429cd722f58e39427c1fe016509340a90192dfced22df423f0a4823d41dc08e6ed50730a59bc9017caf20174ffb0a49c1d33fc3be33f4a4f09f9cd928fc2823fe42cb09f82c9147c28e6e342870a1851d145c286145450f0a1850d0b4c27e0b442cf09f82cd0d2c2820d243430a083410d1c2820d143530a083511dac7521da476f1d4876d0a8c27a0a8485b28f885924cc90a24c492b242892928eca3a2934e972908e953a6ca423a64e932908e913a8ca423a8486328f8861215ca3e215485f28f885d412d0da4124fff4368ffd3f6d0da3f64f534368f51408d0ba4084f9b42e8f993cdd0ba3cd495f434895d407d0e640749e743d89e53f4d0f63f44fef3fb90a9414cfee424500b3fb90093cbd0523cb4f234148f213fad0a63fa4fcf4298fcd3d1d0a63d14a874358a85413d0d64274a8741c8a85412d0762a149e741389e5257d04a2575c372cb82d709f82d5235ca3a2355c3307b82593a7ca423a7504327390411dcc0721dc470b0a3870970ac28271d5bdb0a49c8d6f1c2926f657070a49bc5320c292320477b1d587791e1c7561e14d6f2458d6d066c91a06642fb0a382f90dcc2920dc49432438941252c90e252482b1d788291dfc7561df47831d587810e0c2920e043770a483750dfc2920df437b0a4837906ac1aa5c145370a58535708c1f66e553e71b593e517ec29217e5bef0a49bed706ca2a26e8a5d704cea639d5c0728a89ba23c8a592dfca3636786862df8de1700c68a096494726c89452e1ca362718d9e1a18de63788e7e3708b866dd494728c890e0768daa2515bff1b6825d6fec68639f5bf74a4826e502575b28c890e07697596fac98608c5ba71e589896e7cc3630f94021e588e622089ee296506b43b902741a90256e0cff643b458f1e49b9e1f2858e4075b7f0b687256ddce0a3818ac5) (ReplayFast.packedGroup 6 0xac8129810ce0223390cd063c18e096603f09b93a9063c25e042818d6fdc8066fd880180ecdfa4335bab5d69f7a20048bf22f87666ea8a3980dc88a22487962415c430a285610dac36a023807a0ce575b26b975917bc33e17b4f173119c423c58ce172fc8d23119c423c59c71710cc4678b50b342b90b22a0901e3a589d72759cbd1b4c6d271060332fc8bf655150bf40990bd80bd8c677f99916a3daae66d85d66a36003071a0015f3d80e5f383965f85a9b80b99e26a685d66b6602f80b99d217399a180bc5e21749a9180ac75a2448989784c04a2469e11809cbf233860233d08339807c44e11285b16fac96a6fa601b0a5828e16b4e5b28d8e5a0935aa368b9a422499855686da1a1c186f61c69a29686e01a686870e6a8601b1bf86ee685601778b8f16339601330f93bf3a793be78b600f15d85623588535802c14240d60075e58ce129ac65629a436b0da835604a600303e82297ffc6da09643ff0ff93c57feca3219581da093472718884d21c95ff726e88e62965ff308186de0965de32859de1063c2020638059215ceb62155e1f2879e1d167c996167487b27b88797d5c28e7d55bb736e9bb57fbc1fa0955fdb2b682a177fc38a77f5f8319c9fd97aeca0a7e045eb37e85e93bfcbca7ae427b1b58efd017c27a0174cff0a48cfd7fac1ee3fc49e326a89e1295ca2629549db30f89da3a65e6b223888a1e99e697f9d0b633a5c3b2439c3921ec11a21e5fe338088557f7c6267875fdb3b69fd73678e797f4d9f669a838e6be5fcf3bb874d777ddde43b5fcb0718e417adca327ad46c71b184a97f1c9aa288893d4ffc9aa28893fd7f0c2b215d5fbf3868a016d2db466998c9a6d25fbb31d88917edceda367867a39e83e21d35fb31409faf2e483357eac8c624a5fa77b083f148dc5021d3523328d875e2448e0e28048ab22a889e22f923522ad23a22a92317adc9b67ad5fa34089061773c7561d69dcd7e6c68639e5f873a98ac67e18ec23b38eb64a09f9a48b5f9f1a19ca97e6cd9e37886723ec9e3a39a9ea61d39f970c685657e4c9b228c89417e2c9b225041f727389121d68dc607d89897e1cac67e192163ae92757e1cac67e19f921ca9f897e4cea649d8eaa49b84f63228d9e3098e797e3c31a3785f8b3a9866e1d05f872b18ea61d3867a49b8eaa49d482320888857e0c99228e5c732349c71435c8ea43549e3288894117aceb229b45e717a89e21795d332de9d31393c4d67df4e3f38f89d63935f7f2fb8ce17b5c1162f29ed52d3c10e2d386be17e4027009803a04a5f7b0249f772c290c1466cc663178ac5465d1964668ac57dcc10e2d35f6f0a582921865be709f9be57dadc8217d5e4f7938b597d8df6217d5f67043837150dd42e3af94357d8cf223d75f5f2a78c2558cd6323af96257d6c6c61ce5f572a982f20165f5302e80b21285f4f29c85157d2cba60d2548f30f948d7d1d4aa3ab8eaa5265f433b28eb25285f3f51b8eae51e5f3b7209f1135fcaee3568d7d7cdc2f616b5f3302a9f0d7cbc5860b35f2b3b38eba3b1962d7c9c0aa0b55f232ea83497c7cada3298b2679482a17c6cca67c5cb262d75f1302b843e7c3cb320b45f0b3229ecd7c1c0ae2cb82d17c0c7ae23d5eff0458c817becdee3798b6e3db5ef70b49ef32d79eef4148f797bac55e0935ee72738ded7b8c11611d83797b7c0666dc5edb1f8809d7b5c4860de57a33b697a17b4cc4a3a65ecf2ec8c1d7b2cc621e888817b1c7ea2bf80861e15c1f2719c1d24ac99624a5d973809d95215c8b230f9ec63a489562568a3a74988557b1d10244190323e088562548a3943dcc3e43d8dba5015ec304383812e2cb8a37a5ebf0218afe1fa87817aec4560de5eb707289417acd0b6418598f2c28b1239e58c363099ce63c838a68d58c3630838e0e898a1630d8c20e5998d7abcbca76a5eab15d9ea706485357a8c2120375e9f7a79ea264083aa6395ea30e883a66b65e9f62e9a4e0eb9a297a6c4562f28375147cb461475e9728889aa2975dd723388e24db4b972e59dd57a4ca0e28e5e8f28388ca28e5e8b052813e0165e8723d9e8335388723505e7f0a3828a0cb4c7b2a98ab231e5e7b26b9dd576ccb723198d49276c9da215461376c8611428de3e797825a09781d608090a179dc9f21855e730b98b5179bc0220be5e6b2088059799c9ae2025e632bd832d797ca320969e3e25b8202097894204280920165e5b042815576bc8d276b5e5717d9e532d79e4f4148f61792c6c21d15e4738090cd790c96e260880578fc1fa0965e3b28d867a0935e373c8908d78cc87223f5e2f205885d78ac3561835c7b0809c7943dc8c2205879243d5e271b38261788c58e406902a0568859787cdfe2fa8e45786c1520975e172ab8c25784c82a2805e0f192824d24aca161d98929782c6a60cf99e5781cbf6391599f1a9833e6675e030e283a60e899d177fc3960e69a3977ecc160fc5df723a8d492b7ce9e2b78a3977cca0a24c459f230859d76ecafa76e5def)) (q (ReplayFast.packedGroup 6 0x2d58de1638d8e20e583ae66fa1be6b358d763583960eb99b286f9ac51dadd861da58df1ca856663784f64f083960eb99ba6b2a1bf17fa075389c29e1cc8de2463918a3899f8f527947f7e78e0a74c4e2718a8de71b09451167ce7a6ab8e26527429f3588d661ca8732379829e378a1be27194922d592d251f9f8e15d819e140949a036859e5215f8f1cc9f8d149c8c61d9852589fcc5a753627b3b89235855c0622b487c2249876e8558b6189dc0667c99c826dc62731048c5189bcc3e22e8dfa71c90ae89ad02a2a09c462568e911aec6ba1908741899c6c21d062631909d0a0c8874d815c6ce815418f074818d897c6ce1ce625b1059e9117bcdfe18a85ed737cdfa737625728a9bcd894c2b274c8329198c6da1984a7f3718a7d2e7e24a04981222e75c572709c55893c1ee892c1c63a362477339055890c6d670c4b3b39f8de23798b3a6dd623f6c798fe0e699d9288ca2243489e188ecda62bd8de11afcdfa3aa8e910dec37a1af837d88dc46e88cc87231f5c2f70b8a4d88bc49631f618386095a256a8eaa569622b2bf8785889c8321ee8769888c3863095f3b7ce85f5886c39a886621f22488f9886cae66dc8f4e7058ba6293582b60a806e01d987160ad82a01c98e92bbcaee01b85f5885cada17d61db160a1d93e4cf7a3e480130b480120d262133aca191883ceaa71c5e1b1b39e19882c0b27966013228a011881c18a0685bf787d9bf624162035e387c26bc61ff1e6880587ec05200d812900cc04e00c812987dc9c626f890587cc0763d48ffe0178bf21da61ef207889187ac03e01281556dbcca632f9b6d501c8a250161b31afa1b1879cc3e73361e30458381877c33a0ca80ba0be61db40090c67c98a7a14543730458371875cace2cb87c632e8b5d874cad66f9a1cf1da8ffe3da61432bca141872c1ee7429d66095571728c81da5c561c72f3837d733d02a2a09ccd870c9be29961bf2738de586ec0ae10382d10ddcbce0dd61b728d8e0e1998e8186cc4e61918739733c862217895a73361af1f087690d0c1060d04c8317f8c81859e16655588de568504709a8a6129ac6e609a928670c8a6a41186e186acbd20de60cb54a8c3e54856238328ebe3b29621832d59a3ab959d576d5da3ab8eca5585fdf2848ec284d5df33b19fdd778c99277c5c5b2659de13a2cbd2832459b166847217f8e8a71683816e7ca166e75ce728d9ce5149c996149458f226858d7f8ceb67f85fdf2879fdd869c7a22245cd32599cd185de1764ec61a331b8891576d55e3af95d9867c7a2802619b3708ded865cb7637b619337e8e45863cb920ce618b3678fb1861ce9e25689d9860e18256d8ec256c61833ad8eae56b617f3ab934585ee1764eb8ec24ec61773ada1733ab93a985bceee1cf616b023a115769c912769616723688e255661635ad83965a25c430a59c41857c91a245853584dcdfe2fba135856dab66b3839e66f414f0b98329050c14205361573ff9081809c4d680941ff06e81fd7f0cbee1358ce9501cc3e5019c451a0c6827f06153019a14f2b985f5852cae60a861473fb8f79850cf5217d613f07796ed84ec2960a4860d1f2c79222687c9194c2b20d586520fc613718a8e4584cc0b2016612f10c8351073c06617d40ef03b81ce08a6103840905984acf3e0684a6b28a8a69849c3621865fc76de882920ec83a7f18e39848cfee3d849d72fd89d6781611f42d90e9846c0fa2e561170f1a06d844c386732610f195824d1c9c81222442db0b68725781ca1e18b9e053edcfb6111610b2f48829841d0ee409884571bc75a71b61031bc8e3d73dd01e1bc9cf50dbce0e18586620db8c253c5c8d21328f1583fc76221046d30b786d183ec8d22fc88457f1c76235c9fc583dc38a63f60f337e8dfe54a60ef6f8823d816ca1e81644c783b84c613493c183bd49a12d942983ac2e20cb503f40c903d839c2fa1e88b4622460b32a2a0b17efcaba2ac875e7ef60e30c9870a0ce5fbb2a9875a2ac875e7ee47ff2018d1a1ff60df0f08c29808c7e21f7a0211dec77e1de809e0218afe0ce4ee719e8ee61d360db13294a1835c10e0df5eab7aa8565834ca8e2a48e193f7ca9a2ad8c25278c9aa3f79c6227860cf2c493f9832c11e0e05e172a49e15274c3a264a484b2ef837d210c842274884961bd6f261b5fe77f990e982fe0be2c28a023858c1d712c7de71260c713a8739830c86a28060bf2c28bba30760bb4b09ff64b260b713d874d82cca9e30760af38d9b6182acd5e38660a71e780ea20160a30fa8c295bcc21608796f1827c21661e43d70f58c29826c3be81b60972c49d19824cdfe37e9549823c4ca510608b13292d1821ca922ab8c1d61bd86e084976d820c62a4c7607f19b923581ec79e20260772ef837581cc9ae2e5606f043812981ad9da66683a262b606728c8a01053c14e016540f5038339818c33e676605b37fa059817cc062b1540f50380fd816c62a781605713c8745814cbf6211604f13d8129812c26e4d06047) (ReplayFast.packedGroup 6 0x367a18a39a853615a81c646c48ab22a91da170924a7fa91b309b913522ac94649185c24928a0a2648dfe39a91b24958dba1aa8eae433923a22588aa2329dce4935ee3371820680a5deb3988c1d758c9fa26250972e88ae62fe90967b75acb2ef9ee1525c2de1415493528869255054575638c4651e544f304a05d3e2cf123e2543f2b487c201c485f2fa8a1e20588a250f9d62217543f2fa8a1e0599c7242f88450a7c6ca1b3829e50fa24e8ac543f1b3829e50fa24e8ab543f1a286ce50f829e5c5a07e3ab9d364418f82515a24e513545709b829d513d2d64b388e27ae429f50f85c21b3829e28694910a7c68a50f86ce17094a281f949a3aa86ca5108dba71d90fa1bc86c25148dfe387a13629a86765218bea38e8d720a7a0860fa9ea90a7c6760a782b215d85660fc812206e907150fd716170a07e1b3943e52694a609b93ce4b5543f17086ce50f94a252b826e4f392dd50fc6c21b286ce1a2a2ba3ad943e515944677a949550fceb61b086ca1b388e25139aca50f544f3ada2be5e6944e6b2deba367906242d9ac98afd10242d8d9e6b25deb3808dba2649de98aec5c21b3829e527a2b73b686721d3500f5d0894f05996d9216c10a2539e591f2c7921d988161f2900e216607f3bba07d8acc26e4ad62af09b92dd524d7165245e4b26490cd619de4a619821e5ba5e4b08582125d846431909e49540cc3e89a48b322c8c3e54057af3b589be5eb456f285856d8aac34e4ab62a72f18c8550bcdc68aa541337194114abd2ae8a9942d4abe1ca09b92ad26dc9c226d4b972718b958aac9be3ba94118a9c5c2298826a89392ad861ca8240a8c3e22ea1858a8c0fa6e5629b2288bea37ea21230fa26a4375d5f37e8a1e2fa88d2757629307b9ffd4a5e24e4a55d5f2058c3e89a9d5d4a5e2928a692958a7c1526ff6293170a2928a6929a298827228a9ff64a784da0d392ae89b92b18a6c5c2411629711b846a0975c837209be58a4c5c27018a6209a92a9704c28e0a2832909cdc1209c54371c79a15167c4520dc42871fd890509cc2864f382710a1c286298866e50d8ea609c8286298a2923a38e4208a831e07a859e8036293071827150dc2723a99ee60719be92dfc1f208e4b6f3708b6e37b427309c8b7e09b92b23ab92ad2dfc27250c82862988ea650b8eaa81f94291d2c4f21b3874909cc27250d8a6250c8eba50a916e45a8b7d09cd4362988ebe09c628f1ac86aa4ee54373a986721d3850250d8ea619c874e15e8d9e7e08de27859f963ec99eb7a9831a15d543767a94368a2c26e4a259eb3a986ca19c874150dce6a4f750a301a99e941ed93e5f984266604fbb1b390a1163c08a093456f1d9858d149ca16149428750d8eca3ac943109cc2724ac428382a8e1a35a856d007c2820d48f863ee907a00782858a1cbb233e8c2552ad4725268ebe52a62832bf93f9898cb2e02b84266066247086806203761db2c98b5e41f900210a9be57bbcb2e2d79eee57161bf4138c517bcc5ca14d5c6b2cb87c201a8ae28749be62fc9ef101cc07271a61af062a1d97bdcb2e02b9ef55bbc7e266e80fd1e0c0921e096ee430424b3478249850dd7a24160af8509081814cb2e60660030219d7178dcb6278d80dd789c7ae03f5da330a8c2628d8e0a6de5cd72719cd5722c9c63719d891dbcaf21db9d820175ba771e8989210cbf621057a33129c89541c81681455038919eb94f8ca264f854f72e69f8d53ccc4a3a84a2f28b8a01539c1ee78954df26197a1534c76669552ff367868639e9f9e88e9da237851bf39c94d209aa24e4bf4e7339c92fe170826e53d51bb2719ba539cd1ba46f94de39c94f5537c1ca53c94e680094de1629506067950272149b70718419072c1ca26d8419540ceae4f395017f1d9821cc99d97e3c9c62025dff0a5828e16859eb2b5a1ad004cb322ea842a0044a4f4009c165718a76293581f673995e1099809606c2d27bb8b595b8d81e5b887c2606573367a87c25cc5dd31f0990976dcaf63075d576c999da10a996906dc1ea06d8e8d6e1dd3a11f9e3d6dac1f27445acf3679d756b2c6723b69f82378874e2f59db56b1c766210411b04681556acca1e81459bf7f18a0166edd561df59b30a3829212858e32f1886620a53c334e850529ad3c229a98df1708a6138fce3e6e19af63239af938fdafe6c28cba6c54de73799e0277f9981379d8b663d83926254b3b26c8a2e2ce429f0a78de5167c9ce071a2626fa8ded0a7c59e0a798de5288e0236e829e35c868a13d85024f0949a18a8bee3aa9dd238f58df367949d635e24a07a853551fc1c674283161584e2782b9b690a7c732378831a1ca85660a78e2613d93c1167c6ca510429f1cc8de2167872a15d87320a783225e3821e07192d10a7c72a159829e1cc918e462850252698de7e3459f635872a1cc9ab6159829e16799b26aa8d1e51f949a52798df3aa94a1167c59e6ac58d71ca85660a7873263784f64f098e238a99b252798d61cc947f463918a51f59b3)))) (q (q (q (ReplayFast.packedGroup 6 0x29e84661c1821e05d80de5a287ae1f0968e34d86320e197a61418c2a1cc90ca2414a7b143858259d829616f9b4e58d817259c45bf25e8255143dc463d390c640091220a685be59f850e7378a7a58d80aa7c982ca2cc9696749964e1039b9d749dd266e7d6721ca83da6e75d2774988723408c7d749d63605e968929edcde0c8967274982ce0b28a7a00580ae145964e59d82966d35d271038412593969602c9e5a21c817e5a25cdf0fd82ce0b28b3202b9696125964d143c2c625d897a5a38b2e70d9f260b3801602b96360fd964e6d382968069676143832a172872a1b845bf7118f5a3f3870616f5ccf3d890523d78f222438092737968a733968e7b1a22a58d87ae01980aa08780dd737c0922439c4a5a3877e2cb87ae2d85ccf2439f7a5a48b2e32e8b59711c90e711890e72fcaf22b996867de9691711c5f60a8807601b96865949f7a5e9824259f5b9f34185056dbd6366d3c07a244891a042a131608d7a6599839e59557a70eb83965a456432588a01541cb327c48c538518c51476e1ae3c751a32c980661f191d9465cd3a24151932a28a8e31d518f23688e25705187243a065460c996590517f23488e256f487725c8876280517b2cca275445c7ae75c43472ea842a0d14efb2ea842a7cc8efa0d2509f1818a013a5cef63768e85396c4c2136949937dcdf669e8cb66a04df73248c9e69d4a9746380522a58db723b909d2a5d18e2a585c245e4a97014918e1d6875e2ac8aa631d8882239917e460889646891921d58aba2a58eba09a911628a9d7a7ad8db6769918643e876628589962da892e6e7819e2fa8e5a4654db707b89c280a8db628a9c32769868a37d8e95537c7c25e9518f46394de09b9116539c29e70c54df463827645e463716f863615e9ef148ec10a21c80c648e53e33449e314a0c06a87452532bca1f147ac4ca47a476b01d876922aca1e22a476f01d876d288c9aa288524b192a265490cae288952373349b6d22fca0e22f51a70e491a52baced64f8481f207a27d01ccaea01c4c831208c81481dfba014487b27d8879047c11e84251ff047a1a947ac13272f51e7228a0153c5c8d2809477b04c8f15034e0221de40cf0be80ce03451e33708b3e7b951df2b6806e476de5273051d708680dd474ca32430476b2bc8769473c0927de9e6675c51a710081067d25173280912325e82592b0ddd64e788d24da49db0dc825d250cae67b7493f084985d22ac8a6541489f1219efd217cec61a89cdd194c4e2194474b6d39b563239b5915acc1686d436f24f855e25040573bb9235014c05647f836e4778052884913d014c26a014436f01491fe0db91ea8849dcd0dbd1da0d3856a884836e1d2826a453474b3ae84da89b826a44c436f28a9bce09a9145014c052170836d193ceaa757436f89589be15a921e0d392261e28ea648b8c3e21791f5014c056485805647f91de49d86c215a8052011825e055836e30f864d0dbc6c2097812e49da1b245b836e193d2661928e910dbcab22ae8ac22a98a9622e9f8673390ae809924107dc89e28389562568a3a7499c45015c052011912201581f67fa86c222a92520db8156099896e537436f1b0864e2a5836e7e041f7015912209d9232489405747fa2ae47f91ea44891e62768ed22ae805607d8536469917207d924a1d249db29191fe1d5875a23f89da47489c62e687f9448d1fe15a912247391d6478885647a51cf448856a884826e4519132215915d448d1fe014804622a917209b8276817912540ac9c620148ab40a91fe22aa2ad40ac05201186c2192825e3a48155215ca0e2058dfa2154e933bba05531ecc3e36e8e91276caba2b08a962918ab22a991fe4789f8615a88b61eb890209b912231e89da415827622a9205276c7922ae8ac22a58a462ac8aa67e188b640a89da4a0886145cc27647349db2a0902a273812e7b894e647a91a627691cd31ed1fe478856a014804645c815631e98218abc26e448528330f91e9276c69e27652474918ebe3b29281491d24648962130148046817dd2e8a48155756cab22ae9d59804ce021aa90cd7efd9ca66283a262751373ae9135773c26a4575d5b3869da55ffc4ae88457f36769a460e49b1d5f5c68a70c52071d59eba7ad9205495c26e485524f2719d8948ec49205551ff893925647f826e44c51ff49591fe893923a09b912548ed25615a923a893924e28388167f8a07e09b914539cce6a39c48bf26488bd19cc67289e525748e8aba17291fe485a24e15a924e015866e39a853646d924236e86aa492825e1d0812e3a98eee8049265492c56a2ac80522a980460a786ce04c8c4a32181560be9249494c26e453524f457826e49d524b5fc97fe16097d522ac1ee014804622a474b014804607b874a0558261491ceae48b523b17291d947fc27609a85ca893913e476c91228a834e7ef51371a5913546cc1e6756979944dce0230f8e9915ac56a47fa24e09a913522adc3209586ce055456b2ae8056170866e49288aa4948eda) (ReplayFast.packedGroup 6 0x893936555ad56a09b95e555ad60e7118ef255a5c4709a89b64d9560f170956a09a9d7a4d9548f22a906a781501b047909d19ac66a7e9436f027836d20ecc3e37e8a1e2fa881689a901a437883921dc8765838c4652b4877310948d08bc9c208b411b032897228088760465c270ee8e795fdd9aa10997f5700d34a85f933d629d622564588f7ef98a60e5988d629d8a663b5b9f383854a1865b6f5d083965c75ac7259896a2d458c7466849d629dfbe0e398bd623d9ca0e29a311bee06a1bea0f669146fb1be838e633583b1d6875e2208051379cde660e988e0e383aa629588f631839e623583b3799e020eba02d606c10e17ea1c63a051832859181466cc6a01491995e9c9fe7b29b755cbc40e64c57232a28a8e3214a2f2438a2d5b9dd3a09756432309ac5438ca2659090e15a7d69e08482165c8569f5b9821e60e43730dc82555a6cbb233b9ce15a5ceb646f569313d87395a3c23207aa00d5a2c8e233a56873b0a1755a0c13e40d567f2a89c2559ed0ae33856772389ddd59ccc426ed966f5e59c7135bcd2277a453314c8d6d595c1325e8565326f8a59593c5ea12b9e0558dc2061b79d3d584dc7a74483fd4a0c3ba6dd9f9d476c9762f18fbd475dd3237851730458155448c87223e50cb2a29f5d431d5ca1d99611428c0924744f2b3b08f29426c3f23798271422d7725c985e25d550072cb9c2d3f1dade3f19a953f3c28e0a4849d3f1c5e26764f2b232a25a78744171058e393c7c0ae2cb840e606451f147996935fc42610c99652fecb0e7984ad32fa9fe677c4a7b11f83710b3c4120b343e710483e5258cfce3dc440b1029f2d17cc872342a22d154ccf67b3453b2c98ad25cb448f2d1848e0be43e716082cf2cc82cd08dc4067c841cf073965608d8bfa59c828a17c423759e8236073965629e896225d855637a4237073965658d8bfa59c8a7a25d897a25883e6154830614e965208d966e16b9676086a1ae1608fc64a284ce16e4a7b2fe967229e81ce5959d2a0c78d7d3c2cc8a8284d7f073965625d89621578de92fecbfa58d81ce5958d7e157965201882fe0c6966e59e968e02a8b2e3c296861f091d63c790020b5858215296753c2c0aa07396561579652018890e42287ae15291d6476967535fcbfa0739656243969a35f82fe0c6966e59e968e2b48f425a38b2e58d80aa07396565a187c22d8907e40082d6160854659d4d7f59e8bfa58d965201881ce595890e08682fe0c6966e5a380aa2cb8ad2855968642287ae78d4bfb073831659541cf073967929dcd2230749132cba1b91cac0867dd46eb2b68b2e2d746373409e3118cc4127cc45ab3da8f52885453f72085f5143c276298423b1f09281073c50e59b81ce08e96720a3853e59381726db453f057831258d423b0739672143966e0a3823a17c96350f6cb463c2423b073829a0358339073c50e59b828e245891207396962d1830a58d806608e86e60f68bb22b18aca17d8f5a3f3821e17143db0f6850e59b830a58d806608e967e5e99cc23d6909a3f88fce5a486e6245891a14f968616a969a38d8d7e18d967516ac90e825453f143966e07396960c2963601983da59f97a67308f5e401969249085a908ec3da59f8706143966e07396962d1828e245891225d896208e8bb22b18af6725423b143966e07396960c296360f6967e5e996920c3968e08e853e32e85ab5a2923a431453f143966e0c296360199cc23d88f0e2b990ca29d8bf908ec9720f6967e5e98a62143966e07396960c2963608e8d0e0c3968e0199cc23d790065a4890e2588e365a6853e825968620187c2556453f2438bea428a0965a1423b5a4967e27e89ea5a78e8238b830e13e8f2a5a341cf143966e25d89620c38dee143966e30d81ce0c3968e2c9830a4328c8e5a485aa25c89f6220823a0f893c108ec9fa27d89ea18c41cf143966e0c2830e58d968e0198ada2c9a2163d89052073853e5a741cf143966e0c3968e0c29636019a2163d890522b681ce16a83da59f89fa27d89ea1c1823a18cc73245c423b2c9947a5638c4656c8b5e34e87c65a241cf18c8c3616a83da59f850e59b89f625c897a25886ea5a781ce2208d3a1c1830a58d823a08792be3109341073c632143966e1ca968e2c981ce4488c3e0c290cb2b690c9448c5aa0f6967e1c19465073c72a5a38b262b6850e59b8c4207350cb58d8066793a2151cac50e0c3966d1bacea6143966e25d89620c38ded18cc50e59b86325a087325a7830e5a38ada2c98c9e073cb5a420830a3d481ce58d463325e9c0116ac4ea0f6967e143966e11689fa185891624685aa0b7853516ad6821ba897625e967616a85ce15f94b10f6c50e59b86320c29636432872a0f68976258830e05d968a4f08ded1cac97a1ca8259432c45e431c15a593463359c863229ec17258d463359c850e59b828e17cdb4e059964d143c90e72f9c463d78f223d68fe244889162468962733968601d850e15e858259d829614d85ca17c967e16f9b4e58d80aa)) (q (ReplayFast.packedGroup 6 0xd0c51e81380a666e97a28629ab6396960a0d08f8f09a92f90d0e05e16d93a64da96724e840a7213838617283f6054835660599da0d081063e18f8e6fc8f2e04d800202980ae5e3996a0c49b120ac9bba63f59bb5e895a255b94ce51ba0ca13295aa3109bb644090b671c8ce25698bd686d57a314784f619055bf2449969431c6fe6b74b8724199ba6c09af256f90c657a451f5b19ce681940ef2e180ee1e2a1c228a9d7a701896e26a88ee093825a0959d4a0229cea5e3851e1198145147c24e0229cea5e39e5a031996a051978e6bc8c8a34d8d1233f9b126c999da8808ad6876414705c9a4503bc0ee7fc80ee0fd8b8613b9a460519e626b797a2054849611f848a6c999da14799695e8d81613b870b0599a45051c4ee691a05656a956e483921654794ce1aa979a0599ade43e910260586f240c813a054814612583fe560817e05c95a62269b025e38a1e86495562f587f6350451f2ea8b32133817e05c8f926c0978e41488f61eb87e21fd9af26c48ad67c6441f0e1812903bcb8603b9a461c2841e720817e05c9b025e380b201e9e5a23a9ce903bcb866f197a2147841e09a80ee4c784fa167a06103bdbae03ba06a23d9b0103bc13e13e80ee04a57a3147841e39a95aa55b951e1ab8e02720933e5e89fbe55580da13ea0f55e8c12e560a06a4ef895a5e85fbf547813e207838267684fa8425bc72e1870b73e841d147c41e39a9c82582441f7efa11a69187460a7851e676841e6f1889e3509b261c2a02d107d8161078255846c5027ef441f080841e1039b26123996981ac176882978d818e0624a9602f10499692f3e2026c44b875b18b861e2a1c228a9d7a25b89ba093825a095808a0429cea80b912204a978e054814a8309b260e18bce676a0b61b8857a05c9a460f483e276298fe6c78ae6425917a387996a756828e07f80592f3cbce8785d8b0e183d20f898fe6c789423238f4e6c49002705830e81a4b878138b8676295ea846a11e6c088c672295c9847cb86762a11a7228905846d5a27ef815274ba0db09a939d762dd8a6c095be8468b868329bae09a8ac156fe0da56f611b2e19d8a6c09fbe054816a60560db230917d832c8d255b5d8b241a0ca054a1f67625e63798a0da5505d8b095898676260db1a394fd832cb867ef820683282565829e326c98c4256a826a4e960cb2e19fbe6eb89057efc6e26b794928479fbe51b605f16da24e4e7560b51b826a4b4548b5828c42522560b5828c465284b872e1a04f23f9b0281395ea2299601813c8fe6c088d28174b872e19b0205f816a05d9a46605978e04f807a8134b87241a0ca49892662e1a1321d360cb7868e6a832a0da6b79fbe84960db846829d832e0da691a0ca84cc4f6819612751486aa510611f55094fe1a994a1846cc426c988726058256080848e65a842610399da69184f67a6610b51b833e29860f772c978d832d27249d92fd82bc30a65a451f0fe8402101851d828c07a732606b0049969819cc2a7449b1d817c8fe57788ba6c055bf24195be2379b0180bd5ba23e9b01808ca1e864564705998153a2ce8a5915d13808962674495ed80acace8146023808942a2fa941d809cbce386540f01e940d808cbee2fd95e9522cc3e52260171ac9d35803e00e4ea8bf64db600f2fb8bf24dc5fe77f98bee2fc95757f9d5ae2fd957120ed33220e9335108c42266054677f98c4230f94657f9d58631294717f3e0ca5455fbf1ab86b252d483b22888394efcc4a22981324ef5fbb8478e4513fc4fe7f3477b1de93157e9c7326855f9f2fa93317ddc2b213e832d147db2614798157d7cd6614c5f372bc85f5794ca1e7945f2f2cca271638c9f66385e6b60e9e692e2cda62e2562b58aa1817cac0666ee45333848531490c06a4905c4b0249c49207c8ea2075da30489da17c8cd1288d4b3b3668b397bfe13a0635efb01ba0ad794ceb28a6547f19b947d638c9ee638549379494917bdcada7bd5ef37858e796e1c2926e15ee771b8809631c0226315ecb214843e5415eb70369779226c81622655e71d6875e5795ca70b78331226c89a729494b36a89b24fe8949588cf6e75d561b58696223ac96156b3ced26b35cb72619cb543dc69e43d561b5889619799dec24265d6f221805152fcbea75b449b0a382921264dcf3c48c211f2c99622687c90d9c3660d88ac60168dce7cd544b272a1191a6cfbe7be46931a694be1a49449516c6a21a794411a6c69a1a39459798c69e1a594b5749c4fa74950d72e390d5794c6a21a5945178dde363ac8ebe53e5e375428eca53f5e1f4ec8eca4e9567b22e8c3e8619679780cfbe37a5deb1a8869e4ad563384982090bac2ea0ca562b7ca96323b28eb258a5ddf43a8f9a0ec5dcf2c2880175cc0f60cb5d6f2328ce1757dd6e052805942fcf1642fa0f9749cb920aca1dd744cbf24ab5ce342c9c71737c07a2015ccf80d88fd72fdaae0e998d1720cb924105c472c08b1637a560f7dc86f9579c892014556b261896e2e48de94d9d56a) (ReplayFast.packedGroup 6 0x768812908dc2366c081765e342375e398fe03b83e212c8bd629196c62258d2a24188fe72490ca1eb87962128a3667682366c48ada1068c364f88bb28a198166639af2201898e31d83f6118996a7bb823a338856b7ac9e8d106d78e7248a3608d9b120f8841a2c1998e6ca8e7e6bc89fe80d810a04a808a620851f2bb9d8250f441b7248a360f896c63c48c2508dc3e25b18f1209240ef08d80ed0d0ccf6505423702383ea0d09a4503bd78e691856a5e39a4663f806629180ee6c48ada08d87ae17d8ada3d890520579f1a6058a4e6c9423763f8ada5e39a462418cf66c9860e6bca2027c6907e42090023d4805e05783861be98166b2863265a40ef63f9a462bd8d1a03b838614740ef7129af22bc8a4634689061eb88962f59ede1db876a3d38a0a7ae9002705905a057901e6058846293881a6c9823618c99da65a84767dc406b029806a18d831663f9b1e01ea09a676839a29180ee24e80ee6c0807a82699da0e687ae2f49af22b9841a4208f520a8493b6c0941a13e894103bc07a82699da0e68ae62e9870a6c480ee1eb87e26bc89aa0179b263d890523e340ef1c29b122418d126c98b2601ea09a676830a13e996a04a9c2e03b470b34d828518dc06a02986366c79a46291870a6c08cca01ea11667697f22e9893a1eb831e6c48ace2d68b8524eca461c29b02250831e353470b691807a84597f21c287ae1fd8b96591470b01ea1166769a466c7890623d893a605831e4699b123e18f060c095bd18ddb1e69198fe01a80a618d870a2ff4e5b05b98152ffda4605f9b012f4c8321da470b1eb83a61f887f66bc9b120178cbe3d890522d946376c79a4663f83a618d9b021c28d4e250c8ce463470b7af9af220c88da1da4637291890623d9b1e69198fe21386360da870a605463732283a67af8d026bc9b260178ba23d3904e7cb81470c4996901ac14601a978e6c7831a6c483d2023a09a04a99da0428ba660586360bf996a1099c6a6bc8b1a02391d241d824d18dc2fe401996901ac146029808e01a838681b97f101ada465e38a4601a856a691978e18d87ae2508b976c79b122b39a4632f808e042812a0f199da2e98b5a65a923a6c98d427c68b2610188fe41f884e86f4b5b0fe8b2e2d790523e446376918b5a5e3436b7a1890501ada465e39b1e15a9a465e38942291978e0da87ae7129af201a86366c98b9602a86323dd8f222ff436b250890623d8636322884e6c98ba20da8b970c199690dac6328519f2d051d78e029836a0514b5b24188f67a08943057981515ac17a6c0436b6c798fe0da839a676810e0e18efe6c98ae65e38a4615a87ae2509b02826808a02498826bc8b5a6c49efa3e34b5b82680926bc87ae0438efe6c98d3623f884e2d69f6649285052d6cba20fd8452112981665a95067c492523da49430e699da0e18896250816260549430438efe6f684522f49d4e216456b6c78ae6291856a6c0a09a241808a02498826bc9efa2e546433d4a15115ac10e3bf856a6bc8092826456b15a9b266c78c96225883249095c24028d3e3c9a09a3c3808a620436b63f8ae65e38a461909b022508e5a3d89c4a4149b122d687ae0da4b5b6c08a462418c8a3449b262c98b59396daf26c08ae65e38a460178f5e3d88f224148b9624187ae396808a6208f0e6c4836b3e39b264f883693e3cc8e7c54f0f0c3996a6ad80aa8914e5b6bc9b02291978e2b9805e3d890522e589061eb88fe1e58e5a6c488062729b02291815a605810a4f8827609b812a6c984f63239341396c05e3d78f220198e5a0c39969396c0aa2ffc26e0374b973228d363449b126c987c27c5464363f8b966bc80922b9978e2508f623c388ce238a09a1908bfd2e5d8fe2b9978e0199d864904b870c09969293ccf678c49ab4f8830a605996a2938f4e017484b0f0a0de7399e9a81da00a212493b0c79e81190cba6676460f2c293f915ac7c61ee9b128a09af1147cc262ef86f9106c7ae0c8830a1f89b1265a9b0232e86e90dac15a60543476e78fb10d0d78e04a815e03bc10a60540a703b80a675e8a2a5b1878a870896e26a89ba146824e752825a0959ffe042808a73a812a0d088ee13e815640680c67dd82b234683f10d0c3865e39af217296c623ea232052886a6c9909e676817269183d276298fe2bc805e3d38f6270590520d1996a0c382fa6c48b228808b5d029c0ee146834203b841a1b6a05632284ee6918b926c4851e0298a622e484ee75d836a183854a1be40a755b83f60e180a613795823eb88a64219b027c08b65147c4ee69186da431441b0d080ee1068502190441b0d080ee106946e5339216483956e56a86b236e93be560851e74b9d02751451f55b94ce1ac8dba4ef9582485920e4cf851e15a9cb275d8c562078dc23db456b5e380da2e59555147d4ce1ac8b9215a95a62879d3643e86f20aa8d72378441b0d080ee8939ab675d8d7286286f63e385b64e9936a4e88dba28782ad0d0c0ee14680ee0d081ee24e89ce106a2a20708b85))) (q (q (ReplayFast.packedGroup 6 0x2f78bf631489ee0479f8a5da8b9623d884e0288c5e6009aee5419955317cb421d99619314cc5223d9e420984c532248982098459f2e48d3e02983be009a09a01e80921678332220ca9e0be9cd650488f6259a1ed167c3be7d9a09a01e83321468ff9030d1fe16788820308ff1220d17222089823fc49ab26a996664c84325f44ad713e803126ac9aa35f842a60449ab675843e5f7494f52088b6521487b63a839a6714637672839a63b44876bf843e6014403622839a64c436f1f09ef50dace7600342b73c98eaa3ae9345003c74e011800e0008c5231a8052317836e406400f1d3800e011cf0e000400f1d3800231480462e49fd600340a357695cd003c5aa003836e4019a3a68d8ace3538c8a5a8836a27188ea0288402796887a421885a3df89f20ad91d9028cc8a68d87ae2d9908e3c89c8a2d183020be97426859d7673580a237ca246615436b68e9a362b38d4e322836a5f984020c0894d100d7e664f907a02ba051003da3a0db909a62d8bca2b9800e0fd847a120848664f97e602b840218d9a362cd924639e8d963619c261cf889d18dccb68144403426800e11e993e12197e602b84820fd9a3a62d8ae62f2836e3228c6631a8052709a05268d87463408b8e68c8b968a08635003c00e2e48401253c15a5d044031009c8a3fb436f0a2829242640473148002011836d227df863bf40472b580451c2c39266a404728d8e822f0a1b64269e66120874628da1b6426981a0498e822f09e6611e8482043889e0a4894e38189fe01192420d38efe09940472cd9d322e68c72011875a0c9870a221494f28d8e823818e7a25389aa01ac28a01a49ab2538c6a0148c6628d8e822f08e7a42682920ee494f39e8a363a08bc286d89aa799436f000836e2534b030a28de22c08ded253ce76253400f59f909a0a48bca7ab800e2a98b4689452471d19629490ccc63349b05406cc665884b432f48766629436f1d3836d2c0cb16476436f31480022d0901a3538b8e000a1c22e58b024fe836e1c891a76298bd22319d99406cc524068c6a0148c5e31980022d0828a588501b31480022d0901a23a82b22168c56463c98609550c73718c55421de5a82991863d0501b89580023148d020da901a09c872212e8849406c5aa2d0808e0a28122402dc7a09545ab491927649b8eb216a50070f19ead2d0d0062d08c6a014909a121848211e810e0a48d024029d72099500b2d08c6a89588f52d0cb42401cb92353426771e82652d0d09a2f2900631588ea2d08c85401cd0210045ab4919215100cf924108fed0fec4025f783fa5f44403100972d05bc5aa05b4fef0ca8b468774faf01e9cea03f80b60954f9350383393c3dfd658a4c530008c5239d8f0d3d5c7664d54f274d08eb24ea4f0f7f5894d3bfd21e49e8ebe4994e5b3aba03d2ebc20a16b4b972eb8b95314cb923504bff7d194a52f4d5da5554baf2eb95f23ac95ed2ebceca3af95f92e5d57655e8eae55b436f26c8a320db4b870ee8fbe37b89662d44b5b157986d2b5ce7a26ac55e4f1498f2e89ec9253c74e58a493b042a045214dc16004484b7cf9475206c172253416f5b6816e5de476f1eb88f91dacb262cc995d059c166603470b85080fd1bacb4a0be463318c9a3105ec17a6be463720c9a2d18cc1625f945ab05e815e601441b06181a1101cb323149f310d2c15a5f94287086a20508eddba6dd8f5508dc4562f280a5051caf201d80aa1eea1ce7c3410301d9f3903bc7c687640a70ef9da901acb164664003029806a03b8002040831663f41035b180020f880ee01e812a0519b12044810a82699da0409b0208d8cfa72489424328a3672b9bc108ddb026059b2632888522ea8432541a0ad051cd1e2bd9da1040c0020f880ee01e812a042981682699da29196c634a870a08e9c926c4998e6bc830a01d996a2cb85aa571400303b80020fa831e6c4830265a8b0e691807a29196c6845812a676810a76883fa6058c8a2448f7a3fb810205b9b01040c31e6c48b0e7b683426bc9b262b59b927bb884e7c0400303b81026c09a4601e800204a810a396400303b81026c098fe691807a0e183ce04899da0519b1233582861eb82366bc87567de8b0a47480020d29969000c3fa000434b0a380ba077824d000cada2cb86ea41f90824008f520b480026dc42878009af21ed8235051c3ce67683867af9af20519b2633b89421eb9ebe6bc82372338769051ddee3d390027058012051410363f9a4601e8bd629188960d2a06e04a99da1be810204282366059b261008cf6505890630a998e1eb82850d2ca462258bd60e183ce67682366c98cf678c890660587ae1f8840204182876bc9dee1db876a3d38a0a7ae9c16416834a4078bae211423708d9b122b682861eb87e27c69af24208f5277b428710182366c48ca623da0022139af26e4a12277b4237346828503bd6c603b83e208d808e0c68b0e0bf9b128a19b2608e9b023289b2665a808e845812a6769d560428baa6058852541423b0f88d2a) (ReplayFast.packedGroup 6 0x38af60f78119327c10e58f459f6dd9ca9121c4ea7dc43d732a8c9d046c11a0f583161d384850f5ccc20cd8d96167811a0f5800d365ddbe330c486046831a1d3459f7ec84870468e5a16784860038d960208cc1396c59e58a84867eb4d970fe84a2212459f76f84862e4859e003811a336c08e3304487046800e0c58cda58a8d2a13b84862124cdb046831a76f4cc30fa9d0d327da3e3279a3532accae3349b09324ca36732484f02f8891046c84e046874d2c0cb0232a8cda68f4b0368c8cae6bf484f213811a0c9832a2c0807a2e6a24e03f484f0468b920ca411b046884e32484f60038cc23df9c91330c11a2138c9200395e613d811a3f792fe7244c930038bd30f8850526acb9a0249cdd213cbd204684ea119962a26a825910bdcce21389ee27f842d2f4c11a13a8bd258a4bff3619ef12f4c25626acd9e5e4484f3098bba733411b26a810a0038d2a34784ee13e85020468b6e3a08b9604a8f26024807a28c90e621380a231787c66b9411b60e884a3c38c023038fbe2168a365e98e7e0468b520ee4b6f779808a71f49ab13b850226a9ace2124b4b59796a20e281cd121c4863a0436b0da826e0b4436b3968369167c3fa128859d2c0c0b27d483fa167d4aa1678ece3ae94a1253c3c67d946332cf8b4a478924e3e4416f05b86325d048837e380a1206d04247882f90dec37a1d1434b403881a0d2487b1eb89051c7c1766be46eb02d90b90fec3fa41e46bb02f9ba5167d47a3ad946d121c176213436b09b93ad0b4d6864e88eaa4e9411f85c93ad011db063249b09003c00e01182fe00380460c583d2023831a047a16a87e812a04281120b49cce87d9bf62c08b1a47442d3003811e0008cc22f49cd2027888621e95ba6569afa6b89af667298062b3871d08ecc9e32d9b15011c36a00382d20478906011823a13d802672286ea493436b00382d204788fe2418796011823a13984621179cce8028b6d0b4c00e000811e08e80460b484f60c3830a2d08272009909a0299f662a786ba0be42d3139844a117859e09c423b011800e13d8f2e0478002003827208e807a826812a0c88402042811221f88822538b2e0daa1f624187e27338dee1eb89763708b6231d907e4208bc64008f5209182d260a85f6421436b21f894e734840233088868148c7e26a423b0008272047800e0cc8b9a241a28208e8d9608d863610d836a1ee917d08ee1fa00c800e3cb811e01183322de823a2e689060008272426823647f80c22228bfe56e8485426c906426518b66a9aae0e698d1426c63605d84353cbc00e13a80453a0d95a672842a6bf4ccf237917d011c11e011488302a80ae10d9d662204cc33309afa32d9af5330ccc23339b05365cd966bf8c926be4d9732a8cc26c54c6b0319171167c59e18d4bd30c58b4373494f5028c0a22f4484f5c9884e5e1494b63e839a6754487121995921ed7125e0977e5dd96da5c98ae2898471f1f09eed163c0c6796436b21e9ae9047c36a140811d04dc1366b987c65dd41371ed87ba5df411f163836a0bf8002163836a0f4808e047823604d8d06344831613b812a0429d767348b1615794f6252809e2e5884a469871e5fd994d163c36a140858d167c16a220458f000836a0478136341823613e84ee09c8026163830a2d182fa5049c8a26c859d253cace2b698f521fcc6a6c1458f13e827208d8402344863600ca1fa13b81363418b96212858e01e812a378810a2208426674883221ea0ce2c48c5647491d9163c84a09c8636163810a216812a21f808a02494f62d0458f100888210981625c9413739e8a367ba850204d44375bf97820e6972504dca363a08bc239e84fa87e803204d8b460ee413713e84ee08d8a363a08bc23418d121638272100863600ca1fa28d8e8286d8e7a322888202b84363658d9a70997a68258b2225382d23dd8f2e04d810667488326714137229813510dc40222080ae607908610984362cb8ada6748d4e1b8857a74b9c363de90522d7a1d61eb9cb25c95087625988a10997c93dfc10a04a808a78e463718d9af9047dfd60474f2726a858f042858d3c3d19e4628ebe45d4da36c299ce10c980935fc15a05a8009353d9c2639839a6b64c5358698a5047c36a140811e023836a0f4812a042a09a00082fe13b8c51047c36a13b811d100c4026584c6b63c839a673459f752859d047c36a140811d2dbc9ee163c58e04a4883340980d047c0020da8b9231a802600ca1fa09c811e353884a26a88822719c8a2db82f9220c84a26a9d760c28d3e833888216789b23688fbe37b4d4f2e48d3e09c810a216812a23a808a01e80922d0df92167cb961679b065e09aea1f08b42028d5da0288eb2574459f21e8bf61674d035f2839a5f74c6b13e8369314c9aa2124bdf5c9978610c96d9212c84a7d0949e3af94ad213c42a5c4459f31780a10dbc26e4d2411f000836a1408b9234fa09a024807a02283be322859e0fd8452113844a0479b0663d97826ba980e0db9961047cb9609c8c8a)) (q (ReplayFast.packedGroup 6 0x8bc6860ed866e3ba881a09083ee19f822e4d0986e7f98a61227dc7a09648835199455206c6863ba83b619b881a19f8881223df9e4d1488326f9d2228a8a622208506119825625e89862239fe6227475b30a9fe61d6489f5db815a5fe481b19586860108a5270c866e0ed8eea20695b64d2867e2988bee09083ee61b481b19f8a62096898625e851270c8a2a2e28dce090881a2279fe661b489f4c286aa4b9481b5d982420fb822a206488f3e29c96373481b61a881a6ae4883135973e09083ee6149a22206c2122fb93451d7de3e5b9475b090986d078ca4237e875a1a5881a4a592a24a789961e4890a30f913659590fe440875e40c8dba21881e2257481b1a58dfa1368bee59e937a286a1364378a822178a6e4b29ff24bc475b37e928e4c69316124cbee1244747286a135124ca1a7ee87210edc4923a9874619f865628a861e594889609a8946742875a2fa8a2a0ed92b24ca939a37f9df252390ee4e290267fd96424d743b71368bea742894628a8dfa18c9e5243790ee43a8a824098f9a42d885e29b8cea1d783b682e9ff24bc9ff64ba43b72d583b51d7d28a7fc92850edcbea59083b64bd92ce0a69ca51d6d3764a693124d98dfa2fb8a1a39190de2a09d9629b92c67fc92ed1d5c2425bc47471248eea3a98656824894619f8a2a7429652225826a4e4936e4aa9e0652390ee4e090267fd8f56210473f17a869e16d9b7d1c8cc3e22e8e4d18ccbea80845ab2a78aa2386459f3129381124dd0a110448722ea1e5078c1e275a444309a86863ba8ea619584334ec93aa4c9843243e901e4dc869628a84da19f89468aa9396803967a59093867fd935910cd79a76593027fc92d90f6e05a41a88a90f5c67e298437b2879365010ca2a096896e296402328a9c662964003000800f00883da13e804200383d60de830e88e9cd234a845e1639cc630b43d700383da0f583790f6c04200883da0de800e1178bd10f6c02214083da1b287410f6c02213d80420de800e11780c643282f90f5c10a2db41373569c9d008c432010837a03180222e481360c083d9028c0a22e541370088b920de800e336833900dc13612140231d3962a010837a10c84920c0874e03183122068de20a3800e00d83d63bf807a0429b4e3e49c7a11089c6008449310c837a124a0e2722833a003874e5a6890670887222c0a1665569eb64d04493010830616744330de80420a3800e124848a0b984320c483020f5873e01e810a6d38de2110889e7798dbe16a944e04a444358a8efe3618e5e39b9b8a7324433010837a1228432110833a2e68b922419a1a859977a05c9a31110c37a336800d10cc0420de848a1d143db18c9bca227437b01083da0c280420f680ba0de8312206830218c8f9272282f900dc0ba0c4881a37883020a38bb22d18fee0ee9c8a00d80fd10bca8a2e143db0d28442140800e34a80420c39cd210b83da0de884a2209f724738bde36887c210c44430d283da003962a13d8c2910bc0420d2837a0038bb211043db6b383da0de800e2f4816e30980420a3800e6fd87562c28b3a7de43db0de8042003875e31d8de2734833a36684f67de842e43983da22395ba5de815a601442f4818aa610b437b1d684ee2d28caa0de4b4b13a875b32a80420d283021d6918e227dd423158f911d6ccaa010834a378800e88e83020b9828e1d3889e579962a1d69b7639b8d866e28bbe09c8b4a828489f88e828e2ec889e58a40a331780a132ac042003830e0c48c26346816d309c0420c4830e2e68c2531dc0420c3874d309c90605b4c232439f792e1ca9e30b489f378875a361889d10cdaee60084326714aa70a38bb22d1919259f8ac51d7c30676f475b0ee8de112ac8a623395810f7c3ce327411b7108f6d010c11a0f7800e010969a12a859f1d3837b76f9629010c4aa1d380420f7962a0469dbe0038bb22cd815231c40430f7962a12a800e0468bb288e9dbe2cd8b9a1d683ea24183260de9d2e01e80fe010859d1d6c11a00383de88e941512ac11a0f7800e2ec84aa11b8c762aa8aa659f91921d684f64758d9e30844ab1d683de003811a12a91922ec84f63088c762aa920659f8d9e475475b0f7800e2f484ab046800e138a23a8a144876bd977a1f09ae10f7c3de003811a33e874d0f7c00e12183ea0f744871219d66046800e33b8cfa0cd4487003811a33e84aa1d68486212475b046800e0f7828a2ec8cf60de901912ac00e0468cee76f44877dc83f90f7c00e0468cee33e83290f0ceae488437b1d6875e75b411b003811a0f383c20f7800e0468bbe12181160de44872d384aa7dc43df0f783c20f58caa003811a2ef829258a8efe2e143c3003811a12183c12e1e23a2e143c332a800e04683c258a8bbe17e8c262c18fb132accaa85a811900ec03a7724cab046800e0f3800e0468bbe32a8c2e2c19d7532accaa0f7800e0468c16327832d32ac00e32a81192e1cb863784cab2ef84ee029459f0ee859d0f7c00e0f783ce04647231c894350f7cb92) (ReplayFast.packedGroup 4 0x28a96522258a8283c8fae7fd83b62209ff22d288aa563979a5324b4b55e979a531444328a95723eb88aa7fd958510cc686090820e19b81e256d957656b8a2a08b8ea619f8946298959a28584325629ff672c44332058c3e42f42430838b49078ceea08b868619581e2715843209041e3110865619f81e208b8ea628a8fae1eb9ff64a5826a4ca93764e28dfe523444389384412d2c22e7018fad16fce9a3a78dfa3808dba52e41e31a181e104ac12a732810a16f443308b8a2a270828319fa24a071897a260898601e812a732810a40d8bc282a82820c78de9090c0fa23e41e3893843228a822e3eb89ba29688967019ff61eb86563a9861e19f89464a5826a803824243b9026078936e22a938110cc22e3eb9c061958ea609a843102fcc6e79c40b702d80be6f44b3b3ba93412c0ca8274d4aa75ff85e91d6c7e230c47573b59345090cdfa78182410edd52a5449fce89a951508bc67e08b42438648a1a4d9422f0ed866e0908eea08b93421a1875a298422f0ed866e298822e0908a2a3ba8ea618786861959fe630a89461d584934d293461249ff64cb93324ce863241a9641206ca4246c44934d293464c293364ce8e0212443ef4c2979a4b942432709d21))))) (q (q (ReplayFast.packedGroup 2 0x10c8f15110c66e09081e22ce8ed62238a2a3a9861e19f86561248a6110cdff62048c3603f9cea213424308b824207693fe1d68a21090c65610c866e078a0f21878ea6387824219f8a627f9837a391820e110822d0deca1a0de44432988a2a43790ee43a902642d844213596522259f7e) (ReplayFast.packedGroup 1 0x4d289be2ce875618c90de43b90ea2a0902642d844220e8a1e434843219783ee37180b67fd80fd10cc66e09081e24cc8a2a08b8ea6298a0fa)) (ReplayFast.packedGroup 0 0x78c22e03e80b709081e228a866e08b8ea61879332)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34418554940),(2,14317174956040),(3,17622300164668),(4,10505161318356519),(7,276136600306751655651071498),(8,59089038),(9,88199),(12,88227),(13,4186672297880359484),(14,26883462793),(16,59089086),(17,2199422118530604388412),(20,105667),(21,63275708),(23,39209687077),(26,8636833684348581),(28,22280832846357),(39,52529829),(40,4547524319160369733),(41,31453437099),(45,34553035416),(47,8671329511115951),(48,2198916342431968482959),(51,4439649310553496743),(52,28509047472),(59,1035020967604187319817),(64,3912346520799759),(70,8636282440349844),(71,4548083136394740248),(74,33612191876),(77,553551809391500125038114),(80,3735818307338051204),(81,1025256141130255059465),(83,15973969125028),(89,8316450161850417),(91,7331292315717692),(94,4258729331405120009),(99,26088129685),(102,23930153107),(106,14311925762056),(109,78483),(114,109209),(115,55399466),(119,7507624615810182),(120,34553041597),(125,4511792034520653),(127,93843),(130,6838365632402564),(138,40183944),(139,34553035400),(141,62743211),(142,4295743293675065916),(143,7755016348718730),(146,16317984105132),(153,6838846666380420),(156,45154860),(158,66418359),(160,2328260535034208400009),(161,9714810557305348),(167,50691630),(168,39217813541),(169,17211468129419),(170,6849983777411741756),(171,1173624208233972661308),(173,4548085888265289240),(178,20210785996294),(179,20218438509095),(180,4548088087288537624),(181,20217230544390),(182,3534861313433741848621),(186,15973970960548),(190,15829952974470),(208,16455824417452),(209,9024610564396197),(210,12942921240636),(211,129761),(212,10492234943714826),(217,153668442904564456800869825455236),(218,8882984545485409),(219,13214573707840),(220,12805221734038),(221,17273598859435),(222,55638621),(223,16105367230090),(224,16105367754378),(237,999707998437529624760057914),(238,8918513877615778),(240,4546395042452652608),(242,29039080084),(245,25819381804),(246,4512200185378349),(247,62215817),(249,10351840919839271),(251,1805718240979421646061592),(254,3392911073898690607),(255,17412108391558),(256,2180108500390225402406),(257,2021525393109437961),(258,10351223251427879),(261,6363594879814129756),(262,18986311887364),(263,36243501),(264,1737170462747014487591),(267,33885114028),(269,2180108500249028352520),(289,14539958841024014),(291,16449638321798),(294,13080368858766),(298,7895481351182912),(299,196477),(305,4331348921923174961),(319,32397162669),(323,25814942252),(324,97463),(325,21043474884114),(326,95927),(327,4123796350183945),(329,4088545416614408),(332,33081648827),(333,16655125669522),(334,24754744250929),(335,1895033447044616708),(340,17349448419537),(346,12991844585877581),(347,3102076522762760),(354,78484),(355,27694550671),(356,13764335571590),(358,25682597543),(359,2217325611705092038168),(360,25549431974),(361,64072345),(362,33888784058),(367,3527874303320280325182),(368,115393),(377,11052161512006698),(378,26267918565943),(379,5660923447027194394),(380,17693038444175),(381,39217809924),(382,62223531),(387,62230725),(388,1755833985655236548239),(397,2180469421953995798573),(399,4369742692636709),(400,52776159753),(403,8744180424269),(404,31724494509),(406,17418838718651),(408,34006195885),(410,2180937973338249714340),(412,66446017),(416,34021137044),(420,6556823540236863),(422,4620181563116717218),(430,1163698193006499643854468),(431,13449174319686254),(433,4294230028402379918),(436,49114799),(442,16934037426823),(444,213885),(446,4618312797868064813),(448,8177645703238280),(450,3392695761528447533),(455,8317830725400585),(456,6633810995297164845),(457,16383070510155),(458,31865277065),(463,1182883851849460113433),(465,6849983638354032173),(466,2365478987762761785936),(471,13357125813380),(474,8175715895529020),(475,32267148361),(476,22280833894933),(478,498957202109416851227827736),(479,28506688132),(480,32808995476),(481,15696547383940),(482,67224280),(495,8457469122926735),(498,2996110820121608),(511,4349823607406954632),(512,15970888681608),(515,6836921314907270),(518,1182882551197267160601),(519,32408182473),(520,14321486208139),(521,2292234641039718455),(522,31461054090),(528,11689812225722413),(530,8881880744657454),(532,13706939178440231),(533,4477020381945421),(534,27694553231),(535,13449174318350895),(536,11759150178274318),(541,8880641365041775),(542,32271082057),(543,2180901767518229657645),(550,22962928652814),(551,13357122393220),(554,22831664241197),(556,2310319202811289102),(559,4511584128113225),(565,12393710260369481),(580,20217631886863),(586,4088820295309897),(587,11969020535539732),(588,11970670340647444),(590,43327108),(591,3753197520692457993),(592,32264733265),(593,213),(594,2198555244319261095981),(595,25010198181),(599,7588219999861902358),(600,160551),(611,3948292186852879),(618,29043821701),(621,115353),(628,2365440418530687476269),(629,3510866666510282424877),(630,13081710778539),(632,15490523146372),(633,7444245549811274778),(651,34022730442),(654,12393708111573072),(655,10492441102145579),(659,16455823368847),(661,66437840),(664,25814925356),(666,11980299590700),(667,13449243308622391),(669,9059732806027473),(670,13150429730447),(671,25550483094),(672,211839),(673,7011619336587609122),(677,51207214),(681,2292234091283904567),(688,16522779075096),(692,605617870603635613005360),(693,63267491),(695,605636407631978352910398),(698,66437819),(699,39222266389),(704,14539958844161079),(720,17623379186312),(723,31860293291),(726,8636411139905561),(729,48347796040),(730,213845),(735,29031207047),(741,17347423306316),(743,26083673241),(747,2272450765371596149892),(753,32139753682),(755,2365369490963500667452),(760,3507191623459914697308),(766,16317298068616),(767,9024617960274092),(776,62236357),(778,33885903532),(788,8881883433730644),(789,34424349385),(794,14179611004559),(798,6886012574027259447),(799,32275012782),(800,16449637537418),(804,17419637184644),(807,45176457),(819,30117257809),(831,25684435627),(832,1737062170685143538190),(851,2180145162780820404269),(852,3029438581263),(853,201515),(859,9059251769690321),(863,27963232271),(864,59078804),(877,63292111),(882,33618519735),(888,67234024),(889,8316454741559341),(892,64326293),(893,4295746323644473904),(905,2365587074143080468541),(911,4295746327954907708),(912,48050836),(915,6633810856246812717),(922,98999),(924,32262905910),(925,131297),(926,17626207213756),(930,8283473960328363),(931,40184980),(932,32397162671),(933,1215958360881908363133116),(934,13449243308645438),(936,13449173917031486),(951,34020377289),(953,34016166576),(958,3908494740427785),(960,10351841726713381),(961,203559),(962,33885080177),(964,31871318226),(966,8882986310285522),(967,3947878653644303),(968,207625),(970,2255782325351905339),(973,217873),(974,221969),(976,55675557),(977,204565),(978,215833),(980,201509),(985,13081982627498),(987,16867739141282),(991,34007767183),(992,220001),(995,12674016471205960),(996,15969808369816),(1000,217903),(1002,16797136956052),(1003,52506761),(1004,34426185915),(1005,6903389177123722254),(1006,14663337467554),(1007,17005177570466),(1008,211767),(1009,2364612604068494342203),(1011,16380783058595),(1012,211771),(1013,213819),(1014,201533),(1015,32274471075),(1016,204605),(1017,66431636),(1018,204607),(1019,8425032321686692),(1020,50689686),(1021,219989),(1022,12530075127439),(1023,201541),(1024,199463),(1025,32123737765),(1026,13353359053956),(1028,17209452222613),(1029,215881),(1031,213837),(1032,217933),(1033,219981),(1034,15969948371080),(1035,64848571),(1036,217935),(1037,16383070510219),(1038,9024618095294652),(1039,174927),(1041,25814915097),(1042,7083676930625537058),(1043,199535),(1044,208745),(1049,67233945),(1052,3447165995216348298),(1053,51726997),(1058,1755833668441002243592),(1060,171853),(1061,2237733707352918537),(1063,7755020111804075),(1064,59882181),(1065,6854107908493603932),(1066,34418830032),(1068,3405734601147296029246),(1069,217969),(1072,30657317508),(1073,34423018167),(1074,32274501292),(1075,605636479971047367548990),(1077,16590439289540),(1078,32810053815),(1080,17419641132225),(1081,27970078856),(1084,4566174034208326818),(1085,1182883430601354150455),(1093,31861311561),(1096,16524807344271),(1116,14179610992262),(1118,2003120388528949769),(1120,23380213668425),(1121,65645258),(1122,4258024414528958509),(1124,32275024558),(1125,17691025182897),(1126,8531211577286306),(1128,1035020967604187580937),(1134,16933231366806),(1135,32260022326),(1139,8354667072948872),(1140,30659676804),(1143,2021314011193166357),(1145,1182631125187361529870),(1146,4512204749314607),(1151,27291900075),(1164,66422459),(1165,9023586195264049),(1166,32132910735),(1170,67207867),(1171,67235017),(1173,15419385610265),(1184,4620603775853364386),(1188,129557),(1189,30244114476),(1195,33868019756),(1215,34426160290),(1241,55617612),(1263,2310319543990647855),(1264,9056771813760172),(1265,129684),(1267,129689),(1273,49114766),(1280,17626208786652),(1281,1182883608859946290238),(1282,17209452235436),(1284,34423025847),(1285,16524814698668),(1289,32805857940),(1291,63292087),(1298,32400839321),(1299,4367980190405057186),(1302,4041640796103934527),(1305,4330716840452742720),(1311,25950773913),(1314,7895478943669856),(1316,7894104549655103),(1317,8457468049184935),(1327,3396511158398372583984),(1332,1921998404075052634672),(1335,2180467588098120782405),(1337,50672174),(1340,6885977045511994415),(1344,3811562971044455161421),(1370,64086679),(1393,20217227660815),(1410,7894516881211438),(1411,2365459280661547384877),(1412,8915897150936196),(1416,9023792115975330),(1418,17349579210881),(1420,605380786274077743916854916),(1421,6838367380120708),(1424,11688991352199753),(1427,1182883855768754613805),(1428,59095248),(1429,1182883747329690074159),(1435,6904026833889040944),(1436,1182883855150276698159),(1437,13414057050945624),(1438,2310319204286102576),(1439,32677945006),(1440,31998184587),(1442,6633810030940439088),(1443,3897737546294178452),(1444,25953925293),(1445,8456773593514550),(1447,11702210941977),(1464,2143576213353649967630),(1467,14388847512708),(1473,17271987721866),(1477,109249),(1480,32138173614),(1484,1921998196476869644842),(1494,66431689),(1508,67233943),(1509,196465),(1510,26268053304887),(1515,66437815),(1523,2180108500249846241806),(1525,78399),(1532,2365441266262491559981),(1542,4620602808132524203),(1544,8318034482592301),(1561,12939161532441),(1563,16237696440345),(1571,3753621669412905005),(1584,4185967233640484909),(1585,153684625779507792361106080089238),(1589,16655125669529),(1591,30244110380),(1592,32132929162),(1639,1755653235342194531885),(1644,16378903742094),(1647,17211333911758),(1658,2254870472334830560945),(1699,4258024965102663224),(1702,4258096022131628091),(1704,2254040225876890908720),(1708,11689812225725485),(1713,16386434642598),(1715,129777),(1746,2199422119911302156368),(1754,54342279),(1755,1737170467761924885000),(1757,8918925657080994),(1758,33612211339),(1760,605618033157360828066372),(1761,13355111489156),(1762,4566173758381447842),(1763,25549431983),(1765,40184968),(1766,16383207117454),(1768,2328621102750626781750),(1769,2272848033494998783108),(1770,8917963847602824),(1772,8283473965845646),(1773,13449243306257967),(1775,2125489690049352651938),(1776,8460704184116430),(1779,63292124),(1780,16935246204054),(1781,8456226908430872),(1782,16104159270543),(1783,67207856),(1784,17209452222091),(1785,20217631100425),(1786,64828052),(1787,27295045803),(1789,8460222339582088),(1790,17626208790748),(1791,49110670),(1792,4547522938311835672),(1794,17419646130364),(1795,201523),(1796,60907683),(1797,199467),(1798,67224265),(1799,16798743627912),(1800,48050824),(1802,20493313791503),(1803,3736558744915471),(1804,97433),(1806,16933632445590),(1807,17349179197553),(1808,49366676),(1809,33077702821),(1810,61186757),(1811,39222269989),(1812,46737555),(1813,59089049),(1814,23376050819604),(1815,115408),(1816,32935873156),(1818,1967268544432590345),(1819,7085755747341444),(1820,6633810856246811184),(1821,13449243309435966),(1822,13353361413252),(1825,4510276845343252),(1826,67211959),(1827,174925),(1828,33885903537),(1830,28506688137),(1831,1053485761607209354274),(1832,8460699072551055),(1833,15967526406280),(1836,26888712329),(1837,64066199),(1838,64066231),(1839,4258023988252402221),(1840,39203129860),(1841,16592989691590),(1843,8460634656445582),(1844,67227847),(1846,13449243309436014),(1848,158763983572918554796940885040),(1850,13764333998724),(1851,13770376155782),(1852,16386434632887),(1853,3848456388410145284173),(1854,93838),(1855,93711),(1857,30256767177),(1858,78472),(1859,45162116),(1860,8882984550718048),(1861,605636479971939107771462),(1862,59877573),(1863,61188293),(1864,56701576),(1865,16592311770285),(1866,55408788),(1867,78478),(1868,16661581497506),(1869,13449243309407287),(1870,6837815875280516),(1871,3501490389227480196),(1876,8706511870202504),(1878,33880639162),(1879,3735817412374240900),(1880,17281662946454),(1885,67234033),(1886,67224217),(1887,59093121),(1888,166693),(1891,12118159069319),(1892,15967526674084),(1893,13449243306260015),(1895,67234021),(1896,16524543894667),(1897,65648835),(1899,11689816658844234),(1900,9023791707545775),(1901,17349582640361),(1903,67238632),(1904,3500820990655270020),(1905,6633810993684193327),(1907,8354669894144648),(1908,1921997983236976035849),(1909,16513100980760),(1910,5047132831443332116),(1911,13412675535002154),(1912,23380216818196),(1914,3284753071892364824),(1916,13378666515169851),(1917,4620181838529139376),(1918,4566135199501735076),(1919,49901219),(1920,4403762352959358114),(1921,6849983639559897645),(1922,2364611967298905595437),(1923,29578589844),(1924,17211333909651),(1925,32677943980),(1926,54362799),(1927,4547520186444972568),(1928,805579866680443028438813764),(1929,10463783487561),(1930,6697975103970989),(1931,11759150178277902),(1932,16524811281039),(1933,8881879390650934),(1934,66421396),(1935,97427),(1936,15969947823752),(1937,605636407174237379394619),(1938,605636479971047366762558),(1939,20149866646628),(1941,2021314014958602756),(1942,27694538374),(1943,14663336674452),(1946,4294759441364491396),(1947,3898511326529268870),(1948,8671741968485551),(1949,15212555105962),(1950,8495405234754184),(1951,31184733832),(1954,7296518382493316),(1955,12393710260367437),(1956,12393708110520397),(1957,67224277),(1959,4258096021861596205),(1960,9293624854711300),(1961,16655125669525),(1962,8601642184830116),(1963,32123738283),(1964,189281),(1966,24206461151824),(1967,61180553),(1968,31455796395),(1969,31328406153),(1971,17349583166180),(1972,6886012574018337839),(1973,32123213455),(1976,56723127),(1977,1097585026463819270525060),(1983,13357129234069),(1984,30119664713),(1985,20217631100431),(1986,17349448419441),(1988,39489129999),(1991,3912690523461669),(1992,32132915855),(1993,20217230544393),(1994,20080191621641),(1996,20218436406793),(1997,39209683460),(1998,3912342493732356),(2002,10492439491008010),(2003,21041730053650),(2004,8385998717784711),(2005,8139638313653380),(2006,13288140005551),(2007,32812922547),(2008,35593931268),(2009,25010198699),(2010,39620463108),(2011,33603810979),(2012,62217387),(2014,62236869),(2015,3396511158398368112685),(2016,66443457),(2020,55937172),(2021,16798874428593),(2022,34426185964),(2024,181069),(2025,4636504151418761264),(2026,7985977137737),(2029,66421421),(2032,6633810856245239853),(2033,1783558179589742157866),(2034,93849),(2035,4330716842059137082),(2036,2180469422367125315629),(2038,39219124261),(2039,13378666520409645),(2040,2291811122908271675),(2041,8882980239212589),(2042,50689689),(2043,75406),(2044,93871),(2046,109243),(2047,49110678),(2048,31862131337),(2049,6904026008852144176),(2052,605636407174237379393079),(2053,13449243309403695),(2054,33065617046),(2055,8667955000596118),(2057,17351060321451),(2058,3948154201853446),(2060,4548085470163399725),(2061,8460634655921294),(2062,605636534014242895994942),(2064,605636407174237378608187),(2066,8457463871357504),(2068,3947878652857862),(2070,13378874284209709),(2075,45176452),(2076,16590036636296),(2077,16311526185131),(2078,8177645701632135),(2079,123585),(2080,2069391371005626440216),(2081,33886691565),(2082,4041357807419679256),(2083,4041640794224880689),(2085,64334021),(2086,46487172),(2087,4258022895184278041),(2090,17351061132474),(2092,33885903591),(2093,34410428589),(2095,4548088989789817531),(2096,8811239547707023),(2097,25953925295),(2100,33888783034),(2101,31455795371),(2102,8459662894612545),(2105,3736100264967216262),(2106,8174892483678343),(2107,8811239538514091),(2108,13219136861760),(2111,22841335521357),(2112,12428896248059964),(2113,13412679838374474),(2115,57767572),(2116,17209452202029),(2122,26666383713284),(2123,5372203513187933706),(2126,25550747299),(2127,4403021346264126598),(2130,39220172837),(2131,39220169220),(2132,39220169225),(2134,4620002472352575533),(2135,28368792755),(2136,3808369376994810405),(2138,87717),(2139,16587347818672),(2141,4548083136397885976),(2142,8882974875763224),(2145,14539958841024062),(2147,32392693896),(2148,6849983777409644604),(2149,17625264271561),(2150,34420674264),(2151,16386294111883),(2152,8141842048179854),(2153,16386294125710),(2155,13690644608068105),(2158,20217229233679),(2160,67224272),(2161,17273598334602),(2162,88217),(2166,1035020967602979360265),(2167,8178604278111396),(2170,27694540431),(2171,16386830994574),(2173,63025873),(2174,100012),(2175,8178677567555720),(2177,18973426985476),(2178,27694538377),(2179,6633775671874722352),(2181,39219120644),(2182,3838056739380740),(2183,4331843912367967374),(2184,16524545476653),(2188,16524807330959),(2190,67230437),(2191,2365441265849369393197),(2192,49114777),(2193,9293629689696774),(2194,78486),(2195,153),(2196,4367730937609669794),(2197,123617),(2199,25953394863),(2200,3947878652071439),(2206,34020360892),(2209,16455824401068),(2210,6415395896716332),(2211,3356812040319299116),(2212,49110681),(2213,62743215),(2215,54359727),(2217,8424899991936174),(2218,30244141100),(2221,66421424)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27790,get4 s27790 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27790 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1919e922fa84ca4ca905a4188dfe1bc90b62708e3a1119c7235d8b2630e904a2a18fca3d384f689392de13283861719c4e0ac98b11d5cdba4ae931a1d59e491aeceae2388c421329eba8839365139c676139a25d105cbea1059e8d0e0ce8a0e045932dea1990c9c0ea81e40e30388b7d033cb9a2de8dde3768dd62138576159867e8578aba033832600e859228886b92f8e08e46f4bdf2369e452f6c57606485652f4cdc2271a1950b4c2d24e74b4b2d28eaa5504bc346f8eaa53f4b8b2838a0a4d94b8709b93012dbcb8e77d4b4b26895392d0c2ae6c44b3b6a785d66794b2b0ab9a9524cc99a24c46470498ff2260897a25b902e19186c284e81226e9411f3b0811d2c0d6965424ad30aa857642983f129bc2aa8314a23020807e15d49df3128add276c5562ff99e9270cd7a2f848b33108add223ce06466484f0a5828a159475f1b3875d206cc8e69b475b36e86b253c47571ac86a64ca473f3ab94d90f0c3c248a46131b586111cbcd9e3818e0a19f9d320af9e01184c2aa16b93e614886111c8c8a254046973aa87210b4cc8a0b440ef32880ed1a1c0865bb467f0aa9ea919bceb622c465f2b38f8d195c72e7e9461f0aaa16d179c47631a458f117858d16fceda76f45af0aa8f65165c0b636045730aa857115dc2aa15d45670aa8565158c2aa158456f0aa9c41156c50229843670a483650f2c3ca5a345570aa9f95150cec62b4450b1959efd133c53274c8de912dc1520149d39111c4ca5a244433b094bd0f5cc4216f43732e68b410b6d54e3ad9545003c00e69142af3a9800d0aac6860aa80b60ab82da89393a10b6c0b60ab82aa19b826a56942af89389c20aae24e0aa80b611093a609a82aa11080b619b95a90aae24e110866e133837219b84420aa826a19f80b61cf42ab0b6844219b82aa0f580b64cf8372533894656482ae3a9899a28686aa0798dba4838dfa1878b9213b9d762208d723628556466832a35082c62f58e4a43790ee3f08ff6165821624c42af02d979a43e86f2816956d0aac37219b84420aa84b627742ab110866e0dc82aa0b685ca1b8826a25180b6516861e4be938e36e8a1a0ab8d7255a82590aac37219b84420b680b60f5884e4cf946e533867e195869612e86e20aa8ea675d855a27684450aac0b625195922668a1a242946e0cf865619f920a4848dfa322861e5e6881a43e8fd61bc85e60aa8e461428d7a2f69f662e4875a67743737fc866e1108372133c84e09a89dd0dcc44219b867e0b6837213380b61d544cf09a8eb202d861e4b484ce0cf856e4da4373195867e37180b60f5933e51b833e0818b921978ea64319d76156854215585ae3e4830a0dc969d197c0b651b833e12e861e15b956d12dc84e3ac865e02d861e19594b612d94511cfcdfa4a9933e4be936a3ac964d12dc4b61cf469717286aa52494cd110c276110450f09b928d110c442195866e893888d110c67e110866e14344d322d9565110e24e11044932d18d49111c6a60cf98426619d7615099ae667821a160972a0c29935110c26e19b844209d9349110c26e110866e3ab844643e86f281682764cc444717282760fb444309b9ff219b861e09d8eae4af833e12e856e4cc42db02d849211082da195953d0b6e24e11080b6124866e569867e4ab962e1a5962a38096264e8844653e85b60b68a6d111c44202d849219b962a569962619f92ae58b80b61119ff2527444713486963109d960cf91023e89cfe111444389380b612484424e9866e09a95a9213c0b621349df02d86564c74443893849202d866e110874783695a1110c0b619b8656124844254784c709a931d110c94602d866e58a867e12489de1109ff209a874653390de1aa8b01110c49219f866e02d962a25189de3bd86561878a221b889da2ca84c61a5873e67984424f74b2b298946e78294cd288c49219f866e02d962a25189de081825a095868a04b8a227658c4243e91021bc8fa21d184c6111833e411474729887465644a2319b80b658249df02d861e4a9938e4cf8bee286a1924378a8217a9d964be9ff24b444938938492270c66e09b82764d144931249fca270827619ba049270c9c21249fca19b8656277827622349df19b867e09d8eae2989fde4378a827659ff209b92bd270c9c219b827656c49c312480b619f865619b8ef609d8ec22848a6254a9fde43b8f822359c8a558449309d866e12449a33b08eae5524493124a24e195888f09b9309124c66e02d962a19fa24e298836e81285ca7f790de2a083ee2688491197c0b619748833699d9d20ecec220e484f195951d20edeba7ac9f7d204cd8a372475b2ca9c9d1d5d0464a9465f19f86564fc45ef09a93a10ecc33e2fd83b23e58f9e3f4902617b89de6ac46337e888a915bcbf6777a059124ca1259d9fdd110c33e510443322988aa4249e2d0a1ceba43d406301882850a0c99615b40b702d8e75090d5623aa955d08bcec64ec41e30ad934902dc0b671589c228a822e1958eea3b581e20a088f9) (ReplayFast.packedGroup 6 0x770456b0ab9add110c56a110461f0aa86f9156c2aa15645bf16f870e1c69aad16fda3a1c19a21014c5be19b8672192861e36d805119cc26e19be24e16f9126014861e36d8671187c5be893861e449866e0d3867119bc61e89385be44991464538ec619b867309d913d19bd14e0148ab22ae89be28a9ee27699132446915e386a29e07d8a95187c66e1878a2a26f85be014878a0d39ee27568ea68a78a9609a922e48991ae07d91f519bc5be09a921d192c26a485461f16f826a49546130eb98cd16fc0ce87e455b27097f2666839e6a1450f1c582ad09cc0ce12e8057015826e87282724ac44f33d0a09615d444778680523ee42731118a6216f8272298844709d8055105c992282841509cce6a11182724ab92321b442731119fea14390562a084f236e864a09ca01673686124a19e1a4a78c3e3a492a9143c05609b82720159eba11180562339fea4a644f311186127fa9289111c446156805613c861e4fd93ea19b93ee512850d19bcdba0158992282827222d866e1ac89dd19bc056539850d187c4f20158a0a2648dba09c86aa79188ce09ba1ca4a644f3111805609c91be4f284f27ae88ce4f544f3380855a4f4891e09c90562a084f24ed86ae7b48e9a4f68c3623a8eee2718b8e4358d3e1ca870113cc4f21b3861d111c0562648a0a09c84464f288e228e90562a09d964ed829e19b444719c92ae37e844636e80562648a0a09c88e228e8a86415a28e2a09e1a31e93ed19cc4464589166015899228282722388a3a4158a826ed9e3a0a7818d111cdba01589922828272111455b0aa867239a8056282827215688d64158a821a89bb65e6867a4ee46a309c93ca76593b619ec29e831467339a8056282827215688d64158a8219286c219ea0c619c466f0979e1a04b866e4f6467b01582726ed9fea8a246730159fea09b9285156e1ca19c86e60158992282827239a86124a288da28e90562a0979a4a3855a19286c21ce46730158992282827239c8dba18492aa7fa94e64fd86ae2f7461309b805701598de015a2aa1848a2a02d827219c867a189824e6f3826a443928e4aa850a14686da4a28a6a07d929919ec05628a80b60938672184867a29a86a201580b64a587ae3eb875e281826a1b98a2a02d89be6f39bd62978a5a14192aa0d28c4217c9a3d281c18e5dc80da44349db78f84b6097475f09a910919ec05628a808a06e89be6f38a5a02d92961eb8fae09a910e4429d3a095900a0d28982044a296887467326d8055184c26a89392b1015c0564118ac116fd716288405716f92ae87292a618493f245a916e09c94320aa8a06074875e29a805650a84e650745bf39a867a1848d9e16fa2b619c8eda27646131848ac389392a5281d43218493f24f192ae37f82aa0938a0639a93de09c979a43e86f22b08d7238e80567444ac350793c64ab916a45b827215d808e1d79d0e29a825613997923bb9429184cac218493dd2b0d04615e82aa45b86c2142825e7839e7685a8c9e3fe924a15d8dda0cc46d31b0850a78e46131b486112a1ca1280e4a232a18a225088a2a02d824e071826a4a84a8728898de5084a23872826e4a8475712c875622c49c35fc838e0ea9a09250e23e250992a0e798ad250c3960eb9a09206c81a6999a763259a79206c81a32e8ca26a0481b2069a6922cdb4a32c8cca6d747573298cd66d4472332b8cc66d746770e797c512fc4be310833e76586ae3ed466b5a7986e0e79865191df66379463f045823d171dcbe685459f228872230f90ae337458b16792d513fd03a19f40cf7ed80cd13dc94213d40cf39a80cd13dccce57288c657a44e77658c42132966d033c5c203341f72fa88d21ac84ca3108dba738411f1ac93bd033c67603384e613f91be04794fe46d94fa53894422f09ba22f888d23108ce242b8a82765864652d411f033867613f811e5428b022e1867613f91be139944631094ea47091c60499fea74b81ee16288b206c81f675794ed0f5c4ca3108441047c0ce09b867613f91be2388ec2139811e13d85c62fa83d64ad92e21328c428019d950f5dc32539868a1328c4280183d5171e24e4bb44f77fa911a191411f8939305033c6760e186e6047866a58b8dba13984fe57b949e58988d21ac84ca310a24e171953e3808ea244090b613da0b60ac8ea60339dc63388fee2b398ca18f9a3d19ac6761d5820e13984fe17184f682d82b2033a1de2a7a0b219a4757047867613984fe1d5a24e4e782d24da92d282296711d5d3a649d92722e7411f09b811e19d84e613fa24e25192da45393b285d8b8a4e586b21918dba264875522cc67613f812670c94e674b81ca162868a2e281b21d58952264925e496961e4d99e8a50195fd1d5c6ba551a04257d46bb23888b1047c676251811e89384fe09b84e637e8dba3ab8a122b085c61d586aa5e69e46440910626490b63e092ce1ae9391171c6761b09691111c8e2804411f09b867613fa24e139894628486e64e6915a454915e2b093764b7811e4eb8992)) (q (ReplayFast.packedGroup 6 0x2894fc30a58d622984fbf023841e0fa4c9332486d1030c0c203343cb0aa83c9046c2aa046428305c828127cce062e1461b27c86193eec26a4d74c272d28c5e06e8c253edc10a3e8c14a3e24f9f6db96f93d5cf565d14b3f5b6839e5b544932cf84913e6d18a3e698920eb99b53e6c3960e798d9182c60a8094f973e5965a59983aa5974f973e583a20eb96a93e5d6be0e996a13e3d82207396be0e6965d38dd66a5998e36597407376080713e2c1d206e8059278c1de2784f7f3e28f8e3df96f93e3c3a60ea96fd3e2d7525c383a25e04f7f0eb97413dbcc9e0cb4f670e8990d3d5c3a25c04f2f0e899093c9c1ba07486493c5cbaa041a12d2cdc10a031805916ccb3616c405714880553bfcdc62684eaf35a8e191cfd4d61cf94cd39cc0c679b4cbb2148f4d226ca6e6318b9d1f2c4b631742132668a161f28766226821240f892d075c1d624381de2accc5e0328c6922cc9861b98259199ce0e19986150dfcbca0df481b20688b2693838e67848b30ea8cb9206dada670839268a4757206875632f88b1284cb9235147472d48a6118cc55e1529c5116bc2ae5b1458b09d866d12bc126227444711193ad0d8dc463698565082c5ae0d88209111c4ae19b863212b84464d0858a4c8914219b859606386da4b5851a46f869e36e819e28a8eb2805965243e8b6a7fe93924db93be71693822399355162c4ae19b9142165818e17284461d186e20818256042808a28a80b64d0834e37189be4ea9652297862617c8a120168c26032858a5b08989284c91a87a886e31a474719b859602291427fc91be1d1812231789d706e84b51d1c66e165808a28a936e11193423a88256008896e2258a5e3a9979a43e901e1bc89d618cc34e4ea44af3bf844711193aa4508eda2df444739c936e1d18eae033844612b9321111c746775936e3ab8a1237e8dba45086c211192d61ac90ce264818e2ac9391111c0ce450844678693924e086327ae4f0f165820609581be075810a6f480ca0164eff09d93413bac2aa00043870e1901132bc386835405732b805504ac38604a463f0e1863d3b3de2a0154ad32b48055033c0ce015442f0e1842d3a8c38674347bf0e187bd009c3860094c930e18c91327c3863274e9f0e18f7d030c38603043430e183413a6dd2601543670d9805530ccc320154e930e198193a2c3864324e830e1a0ed1a0c6820154e5b0e19f6529ec38629e4b9f2e78055392c386525485b0e18859092c3860924e470e19415379c3868a14ddf0e19409375c3867284ac32b08055373c3864f046631988055372c38687143770e1837536fc38647f40330e18031194c6520154db70e1a075368c3867854d970e18fdd361c38681b4d830e19ead35ec3867b54d770e19cb133bc3863fe4ceb0e19bd9337c3866fb4c2f0e1970529aca6a0154c0b30280550fac3ea01543c70f180550f4c3d201543e30f880550f3c3ce015412704980550efc3be015435f0d780550d6c35a01542b30ac8055141c3861414c07301805513ec4fa0154c2b0e18c29306c38630b437f0e1837d304cc1a0154a6f30480550b0c2c2015423f0e1823d138c4e201543570d580550d8c3620154747170866d0ecc62a12e83b119bc74619b8e711a9c2ae6ad466f1d1866e1b3866e29b874519bc2aa33796261d180ce015949a12e8cea4e78cee54e9f6618a86a619b4cef03386c2097850a7438c2a744807a61b4ceb2568745337d2622df8eda1d1e24e1d14cdb0aa82ad335c2aa0934ccf3749d61256c0ce872466f0cf866e67048a722993be2569655332cbe237a4cc70738cc60e3838a5974cc75a883965964a272898e85330d9525dc9ad26b59c6a6b64cbb0e7998532cc39e5c74853400885132bc2b21584cab0ab9b1d325c246280421b0868c7b7d880dd16ccbca2984143371820a16c4053014814131dc0527a2472f014872d133c052133411b01481192ebc0522eb4c6b0149ba5317c052402426701482651a6c0521a64c3b01496210d9c0520d94c330149631309c0527574c1701496112ffc0524a04be30148fbd2f7c05258d4bc30149d3d2e7c0525134b8701490f12dfc0524bf43bb01483b92d2c05271e4b030149b852b1c05284f4ac3014a251142c052142418f014818d077c05207743ff01483fd082c0520824abb0149d312acc0527974a970149b752a1c0523db480f014880d29dc0526ef4a6b0149b89298c0522b1405b0148059288d01e590458b16293ad12bd79a12ba059282ca0a647839667f4a0b0eb839e6284a070e396f5191c0ce1918055270c5fe1ce49a32738de9227c05222742db27089a20b649df82093a1270cb4a54f48bb46f8bf22fb94e90b4e17a0b448b780c952e2fb95311d7d662280471b1d7871a22988b657a475f22e88d223895dd1c6d60223395e11c3dc5212d46e737186e11b4cc1601546a377e805519cc66619c467b2ad8a9a2968a7629743f30fc8de601546733839f6d19bc2ae7f141230488055047cdba047464b0148292) (ReplayFast.packedGroup 6 0x1d1810e7d59f71124cd82124855e2dc8329360c2aa1578b063988d823318c1a37dcbb62ee8c95360cbbe302cb0630648f733da1a623d43ff0aaa16100acc0a2ed8ab628d802604a802a0ff4d7b0aa991a6c0839667e4a4b0aa8a4a18d406386b8f3e0184d4f0aa82723a54c2f0aa9c090dfcb920aa8d4e0fc810e30b8d4635e8d826ff837d353cc2e15d8bda0228d4e82682aa18d8df621388ba3eb9cb60954c2f30b82aa0fc810e15d808a107450f0aa850d37dc17610d4d2f0aa8a967024cd304c8c4a10c4cb301e8129329c26e19b49ab13e833922ec07a04289a91c8cdf633487211b3c6ce6d99b623269a7d1cfdc027878eb23af93a11ced19a2f89e7229846ef78d873d1b3d2366a18c8e32f9a8914aca8614a85651b2ca9a2ad8c1e1e946576cb86ee6c045bb25a9d5114cc092361448f60b984a0e5987d103cd2a34990a90fec532298430777481a909cc2720338d6a0c185ba158430703382720238d8509cc2aa03084fe1e980ce0fc808e3bc873a1b386ca0a783fa1958c5e0958026044840e123830683997163d09e4223d8272351900e7f4440f030840e0cd8d2e2e68905195c2aa03380c213f8eae0fc440f03080ce0aa827212e8ca509cc0c203382aa09c8ee605d8cb10fec4fe03082aa0fc80ce0fe8eae74b43fb03082aa13f83f20c08fae03384fe03082aa0fc831e1ce86c20a786ca1b38eae7fb82560fe896e260840e0ea839e19597da64b843e66588ba34287fa3b6c9463d048bb03080ce59f853665e85823b688b9103c0c20aa873a0a783fa13f80ce3ec838e5f8840e64e4fb303082aa13f873a0a783f2033999265184263ab97ed3b9d98a0e79a3132cccb25d0465703080ce195839e65f470b0ea839e60d465703382aa6ab870a1954d5b0e39735329dfd205d9751320c33e6a399a21609939270d8460e398611b1c17e68e464768e9b063299b1516ec2aa03085ba1ce80c20aa80ce04389c235885fe1668a7a32086461b18d59270c4fe2704d5b00b8535270c0c20aa83f227080c20aa83f2033864632b8aae7d69ea9007cd5a00746933b99dea1a4474725c89161d144ab12a956d3c4c4da1114eef31d8c5d167cdfa2fa859d2f0cb4a2f04ee74af930a1ab93492c0cb027fb4e7b13b8e79164c9ce1644ee32ed8e193b0c1c615b47a70a282920fc403f00f87a671b88f93abc08e3a843af3f5894a0e783ae62a4dcb3838dc910dc4363fc83ae0e597352ffcbfe3064e8737189be37b4e7f65899d2603a2626c14b3f60297d22cf9c6a6004e670ab9b1e2d09af265a9c6a5e34de77de87f936fc2ae63b8d3a63f494b2528fd530bcd3634e8de11a6c9ce1a64c1770c846674b4bcb0aa83752dfc2aa5bf4b7b0308dcd2d3cbca2ec83f1003c2aa003424f28d818e0934a07048812630549eb0488c5d26ac0b20164963367884e2df47330aa8e85025c2b21cc809627e89ea04a488b04880591ccc2aa74a46032ad8c1916bcf9e0e88a065be44ff21f860216b80ce81f8c2a2138e8a2c38a963688a622ee8e4602384fe3b98b4e28d82aa2808bba3a89cce403888a5ad460313f887e2d385ae0aa86021d344ff21f82aa033a07e30a8a3616b87322138e8a39f8a962c38fb21b284fd21fc2aa1d0c87e030874121fc2aa1ce45af0aa887e39885ae1d3488b3c481ce0e396a516bc2aa21f8a3609382aa21f8e621d08b4e2c180ce3798e5e28d808a157888a2ee8c023c490e216b81ce0e58ea24039cce598488b03382aa21f8b0689ea22121fc0ce81f8c2916eceee03385ba1808e6230a460303080ce0aa85ba21f8736331873a15d8386395888a8348602159488b1cd8f12888487f3b880c203382aa33185ba1ce80ce15d856609183863c486023ab47373998c2916ec0c213ac2aa0fc40c326a80c23f2901213a873603385022588ec272485ba3958a3621f8889258c50226a80c225890121cd80ce2de8ea2724807a02490e613d863526acfca2588732033825e096886e25b919626a8ea121fc9f621f44f3042a035030c96240484ea1cc80ce0a48dbe043823630b9186097818e0308c9e13c857634e8dda6fd4fd323f8ff93b0cec218d4fcb13a87323f480cd258c7323f280cd038c80e27380e116ed19239142cb02a821e16185ba25882c9404c732033808e3a8825d403c8961c69b9a13d500b09b84453b0c16a19d4d4f0718575340cec235346775f38d020eb86753fec71a18dc6363fe839e0eb989d3fed9f60e599153fcd6f60e7970d19dc6765f34fdf165808a3a84fd76819b160e599253f4c026796825d3f2c032282c18e165487f0e1824d012cdbe42780490ddca0a21f404b36f8376280402f012802e10744231089a293b0cec20e783966404ec362683ae67846470338db61914e7b4668d4127cce7e27c8e793a7dc5a723964135ac08a361414377f8141332c84e33244173b08415110cec211044e73aa84e52dece9e0334b377b083f10bacb7a0ba460b35a8609289c28e2cd45b30a485b102dc0b6))) (q (q (ReplayFast.packedGroup 6 0x1558de10f9c7221b3427309c9bdd0e0d4fa18a94b50d1c3aa18443130aa83450b8d7ee0e797d90b3c2aa6bd99f20e599110b1c2aa1b686150a3c2aa18540bf1e880bd08cde3e289825d07adfee1199e3d064cd86062c08a4f1417b0aa86fa2ef8292043960e05e82e60b88bfe2c18f8a15d417b05e9db22ef82920f78bfa2ff417b3468f6d05ac16a05e87b669f838e680417b698838e67b416b69c838e67e41670aa842264f41030aa840101bc2aa0409a3a05982aa01b9b1605a817a32a8d0a78c417b0aa810268e81660aa816a0409a3a1e9806e6c58872165818e05c8496882978105ac2aa05e81030aa806e6c5810203380c20628caa8709c1a7c8980e0568d765e0411726d8445040c2aa01b9b1608d99d204099620458192603816a05684266be9782344832201e85066c19aae11a8b2e6b695c61bd85863dc8fea1ad9a9a0a589d9064c2aa045806e6c59f223758d0e24541170aa810265881165e081926be816a60383226c18b2e0f498f62b6807a7f68f6241481ea1eba24e73a41eb0aa8b626c141930aa83d201b9b1608d99d2064980e0aa8d5263d419302c846e21c9e59045c2aa01b9b1605d815a6be9f2260341030aa806e6c5830a5e0810248e8115040c2aa0c2871e5e0406f0aa806e5e0810205c9a39062c2aa09c9d7a32a406f01b82b201b8eae0aa8102064806e0628302658418b0aa980e68e806e30d82c62cca1ba3da8f7a0c79c0e4149b061919aae14e9b1a157854a61e9a92160818a1458a7239f419301b83c60aa806e0409a3a30d831e6c186462c983026ab9962064980e07a9b1a14e907e400840a0f99ada6a485fe29e41eb0aa806e020831e6c19aae0c09962064980e02c863219241930aa806e2448f6a3de9c0e414853a6c6855e61e854a6a48582062851629c8f1d045c15a60341030aa806e02381025e082aa056980e042841e0f441030c5806f0aa81920fc806e04096be07a82320a3996204581262894117179886a78f859a0458246714428f0aa819207a823204087a668e828e6b685be0aa9a3a10480ce04083f201b88965af81725e080b2882886a04586865188a2a28d8a320919aea0ab946e51d946a61e8926248a1027a4428f0aa868a05c978278f88b908cc2aa07a81920fc9a3a01b810263d8c360fd847611f99626b686fe08c8f6a4008f523e9805e1379aea712864508cc2aa68e8b321029aad07ac1920aa83f268e8c9e05c9781045c1164278381064c2aa07a81925e0806e04098f608c8c0a0ef8f4e3d899d24148852658828e031830e6c18ada2c984fa2d882aa04287ae1f09aea024877e278890508cc2aa08c80c21708ca908cc2aa1418dce34d8caa0cc88ee16341eb0aa98f60649782019806e04083f611799627cc8f6a3d48c0a35781a70248ea1064c2aa3608102064810a01e841d064c2aa63d8ada0a88f4e0c29962214863d05ec6c66be406f0aa810205e97826ab80b263d819261e856e01b82ce06983122bb85f66c68af26ba87ea7b1808673b893619281ea08c43130aa817a5e0810263d987a01b8f5a3d1a09e22e82aa1069879069c2aa0b398f6064987a01b810205e978202c9afa30d9b0638f8ada2c9a2163d68f6215d8f464148b5e1eb87b66ba80862c4878673b864a247820e06181a50b3c2aa63d819261e806e15b810205e97826be8c3601e88ba0618ca26c18e3e2b68b268858f5a3d885763d190522d787ae1ed9cea6ba820e2c4878624781a5064c2aa6ab817a5e0842a6c18cea3d38c7a0aa817a5e0807e04080b20c4864a65881860649a92160832268e82ce3da84067039f4d33ac2aa10a9b0605e9782400831265882aa6ab810222b854e6a483e60c89a39328c2aa31ec3220fc48af2138bda22e442b0aa810205e97826be98f62b68b263289e4e101c2aa01f98f63a882a105ec2aa63d840605e82aa6be8c366c18e3e2b691a105ec2aa101817a68e98f60c3996210a863f0ef99d110ac0662148f4e73044070aa9afa05e9a3a37d840604084525af863e33a8a8e0c3996202a98f601990a26ba8af21ee9aae0878c79101c2aa63d830e658806667484060879aad101c42a7cc8f763c88baa02a80de22b88de1014df70aa98f60199afa30d9b0638f8ada2c987c6795417b0aa8179357df366ba4c0b0aa9f2a0179b067129ae9040c2aa040816668e41030aa980e357978204083be6749c2a3e18f060aa830a3024d830c89b05040c2aa30d8d5e5e0980e63d81020c2832238f99626c180ae10f8ada81441030aa8d5e5e0980e63d83226c1830a2b6996200986860409ae9357c0d60aa980e0569781302df12658474f09c874d245e1c232a45bb0278f4216e9c39124cb06124891600aa22125dc2aa3318385245cc2a124cb0615784921d1808a2458e5e32449172458ab630249172c1855e124874637d855e2c184921d18a62357808a3248c191d1c2aa2458cc60a48bbe298449310b8e6e397808a1578b061248cf634683860aa8aaa2a789762468cc6) (ReplayFast.packedGroup 6 0x5464fb300093393ebc0025644fa700092013e7c0025624f9b00095ad3e5c0025694f8f00095993e1c00255d4f7f00093313dec0024d14f73000933d3dbc0024b94f3f00093493c7c00252c4f1300095113c1c0024c24ef7000951d3bcc0024724ee70008ef53b3c00248a4ebb00095b51b8c0021b84e9700094753a4c0025184e7f000946939ac00251b4ce3000947132ac00250e4c3700092bd30cc0025654bfb00094792f3c00256c4bc300095a92ebc00254a4b03000952529fc00254845af00094cd0e2ce6a16b8b7e0e283a5258cdb27e648471578cd5204ccda2f3472718b806d0d9c9620d8c80200f40fb03e803d0bdc3ba27c424330a862e2c0420b048889d00fc03e0908bc22fe89b63ee40532fa806d00fc03e2f0834e2fe403f090826a29f82422048e6e26d8caa30c836628a965226f8a5e39f934e2fa8a1e3c488fa048912a2258cd602281ba3e2803e08292ea36e869e17a81f642c90fa4b08ce2407805230d8726211420b37185220d88cd606e808a0488522371888a0828bae0bd8a7539fcbee18b89d201b4cab0908eb21438eba89595d530cca7e090826a204836628a965226d824239b930e44a86264d388fa1398bea4b0806e30a86c129fc81226d824209a9359204cbc22fe41c306c81c212d4367090a25632a420b0828522181881230c8365082c20a29f4e6f89581150e1ce0e28d83863354bc309d824300082422fe826e893932d090c002895955a0d38242558955e71791ee282955223e8bc22fa945e1b686c25438c2a370c62a01b4bc300084e607d950e14694c126acb920ac89a914bc6da31e86da33f852e04981222f0480f74b9b6a335813e2034cab09d8bfb8938002555826a4d4488b04988892c0cbf601b49d33488c29258ccaa2fe87c616b803521fccae13a47ab2c087c90bcc7aa0bc8b51134d9761f0996d11ec47a13a44ab00084aa23384d11d0c2b215d46c304881520498c5d180ca9a18044cf25b8986133461b0228c5d0dbc0020db45871618ea625845c309a8445161c00258a442b89390090d1c61a84342af161857e10a417b05e80c30ab834603087410d1c34627442af00383466a142ab3788dee3708a8508ec23a01b4003170887e1b0800108ec2ae3238785011c23a01140370aa8035195c2aa195448f0aa848d1b2c2aa1b24b3f0aa8b3d011c2aa011423b0aa8239252c2aa25246a70aa86a52d0c2aa2d04e670aa8e651e9c2aa1e94e6b0aa8f9d16bc2aa16b4e5f0aa8f9536fc2aa36f424f0aa824d2d3c2aa2d34e3f0aa8f8d10dc2aa10d4e370aa8e350ebc2aa0eb4df70aa8f9905bc2aa05b4dcf0aa8f7d18dc2aa18d4d830aa8fd1186c2aa1864d030aa8d0127cc2aa27c4cc70aa8cc5357c2aa3a44cc30aa8cc12f3c2aa2f3481b0aa8819356c2aa42246a30aa86a12cac2aa2ca456b0aa8569250c2aa25045c70aa85c533fc2aa3b3434b0aa834933ac2aa6a8476b0aa876930cc2aa30c4cb70aa8fc532ac2aa6234ca30aa9865320c2aa8564c7b0aaa139302c2aa7db4bff0aa9a9919dc2aa19d4bfb0aa98c12d7c2aa7a74b370aa8b352b6c2aa79d4a770aa8a7529ec2aa6224a730aa96b9292c2aa60049e30aa9aa5277c2aa5dd49db0aa99c5270c2aa68b495b0aa9ae124dc2aa5ac49230aa9805245c2aa6bb49130aa9afd23bc2aa68f48af0aa978521cc2aa6c8483b0aa9b091e1c2aa6c9474f0aa98111d0c2aa63f47230aa98f91c7c2aa625470b0aa98e91bfc2aa61c46fb0aa98551b3c2aa5a846c70aa9a291adc2aa5f0466b0aa9881192c2aa5ba46470aa975518fc2aa58e46170aa9a11184c2aa5dc45e70aa9af516fc2aa5df456f0aa9a35155c2aa6c3454f0aa9aa914ec2aa69045170aa9789140c2aa64f44ff0aa98b5137c2aa68c44bf0aa9959125c2aa5de447f0aa9875119c2aa5f4442b0aa9949109c2aa65344230aa9711106c2aa60c44130aa9741102c2aa60244070aa97c9100c2aa67243f30aa97dd0f2c2aa67643ab0aa99810e9c2aa5c943830aa96d90ddc2aa685436b0aa97610b6c2aa5f942d30aa9b010abc2aa6c4429f0aa996909cc2aa5e340cf0aa9815030c3a601b400313f827214082aa1d082720da831a0b680c212c9f820ab80ce25697160a782d285683160008376087844605681760e0862a4c6932a31088390e0d3b212f93250ddc2aa03380025ce839e5ee42d30aa82d20c58de215786690dac2aa0b682720309f820ab80ce250a07e0da82aa81f82720ab82da03380c22508a4a07183ca27289050b6c2da09c43230aa832201b983e0e498550cfc33e35697510cfc39e0ea971d0c8c70a27042af0aa874e0ab82db0aa8cfe1d042af03382720309f820fc840236282ae51f9fca63542af0aa80ce09c80c27e0a07e19b83f210089420ab8f9a1d089de085821e10d830a39a829e0e082da0c8833e0dd8cb6611854e32044030aa89420ab8f9a4199792277821e10d88ae09543f30aa80ce7e0827203083160009d0a277866a1578546)) (q (ReplayFast.packedGroup 6 0x6883f62c185160dd8e4a116845e0da8612199838214d81061918d5a15f801d0ddc17605182ca09c83310c9df3a0e0427300589de01d8af2086800e0c3836a1089f3a17d83823d387be4008f02184417705180160c980360b2821a00383762bc85060c383f605d806609c84bd0ddc1762564327051821a00581a22c183260dd86fe0228ea20568a490ddc19e15d43270b2814606b821a0688b062b280660c9819e0dd80721558b268858f624148b610ddc21a1eb8596241432706b832600f87c211f808a3a890d50c9c00e06b801608682d611f81a22b285060fd806605686b6117853e10642d700b802636581ae022805a3a8811273389ba706880625c82d901cc0722bb41470b2800e01b8436252839a0b583ca0518b7a03383f6019806e2b9845e09c8101051c06e0e6800e00584360b583ca27680361008d3220c830e14181020fd81450b5ccda3f780cd0b2cb7e1c882d603382d60c9800e2df830e040837614183f637d87be34086f60b2437734c89428958cd90c9c0161c282d601b8ae21c78b7e00380362f288961f08b26323803e8768a7a197907e705904e0c988f236f43272ea850639283f6117845a46f8c4e19d8d021aa8f150b5cb7e003821a30a8d9605684061ef824d09cdf6a7cc421b005800e34a8d1e00d417f0bf831a05b817d066c1760568921005ceda005417f03b86a5005c0923a88d86005815f10d80cf0568675005cb0a00380160688d2a34791cd005df7a1838b0a003879e1e587d206884ee349840e7968cda03382d20588271003c0160578b0a068817e005815e003860d061c80600f415f05f801606181ae057819a270803e003801606b856e13f841230a802a8888b0614e821a107808a14786f9086c10a0d241af2bd8d1a068e22200a8c29061c0160238b0e107818634680967684187005808e1078b0e057819a1b3803e768800f34888f200340170df8dce05c8e5e13a818606886fa37384fe01981ae3d68f46086861688180da005421b166834a1448ced068c10e091834a11d823d005c4fe01986fa06b8f5a3d1806e13f8ae601985c60dd821a00581a106bc06e85384fd061c4ea14c832600f819a37385020438d6a00f80da1be80aa13f806613a806e8548f4e3d690023d181ae88181a233a86160618afa35885b223b8b327cc82d60fd843a15e90722d74327373850202a806e13f806613a810e1eb841e02286fa8548f5e3c89ea10a7c63e24d87c229c415f0a7817218f815e30a802a0e1a22217e8b0e0e2429f8958cda00d817209c8d22057c06e37383920238d860e9400f336800e09c817a0578eae03341670fd850689583f62de85060098d2a3448cda204829e1e1894200f843e04388ea05580cd001c00605b81660f4808e02582da01b8506435a29643942db2748736395a111059c0063ab83d1001c16e0fc832e0f183ea01b8326102841215b85020ea80aa2cb8ba670b82da17c81661b19be63da8f763558f227d28a3e00185e218585461be91221eb9ea1102c3f20cb83ea01b8cbe05c85bd0fcc32e0dfceae0d2432732688ee32f883905bc16e34e832e05b8d3a023893a0d2419b10490d215b416f0c9803605b8092042837e3ef828a2c68d460278f4279e89ae2029ee6260879e06fa1ea0668ac635891990dfc32e0c9c03613e89463d09f7a825837d03bc4ee3228de689583f200d840a3438d2601b84fa0cc8f42027a07226b87ae0c98496216898e03b81621d3449712584be24485e61978ace41fa1da40084027c49172248440b336896a09c43f38958cda3798d3a34a8d122d082720a7806e1e180aa2cb83320fc865e41f908e4008f227c9a246160866a1518b290fcc7ae027881103bc162119840a2b380ee024a09a0fc498f10888ae125898e0e04de78958d32336827234c8cda34d896b05d82d11ffc96a25f87fd243c9722438de5432c10a095417f05f90c943dd0f609a844644b8bea45250f741e90f34048bea42150e732388ae438c15a1d350d716f815a10250d31f089c1432c4de05d841105fc17e05c8495326cc9a323856d431c8ae24587c220e4037200803600f50bf24487066af40b719f8e0602d50bb1f0803d070dc3274b8cd607086e103ac0ea00f4377087837507ce24a06d81f222250b31b68a0942ac79600f50a746e803d1c9cbee1c950a326e803d1bbc5ca2cd400300086ed1a4c0021a441e300081e122cc00222c46e700086e50f0c0020f047bf00087bd0fbc0020fb43b700083b5028c002028484b00088490adc0020ad4b970008b95427c0027f9509b0009fcd424c0025194c530008c511cfc0021cf4e4b0008e49375c002375508b000a0f1421c002488507b000921941ac00247e50670009175418c00248345070008505412c002535504700091a9410c00255e503f000956540ec002531502f0009571406c00255b501300091f1402c00255f4ffb00095853fcc0025634feb00093353f5c0025454fd300094c93f2c0025604fc7000959d3eec002) (ReplayFast.packedGroup 6 0x2e484ee704835619482b205d8c060538135028d3a2189931d000c0026b38585020c4fa0ac8b3501ac9ca00f40031438ea6161806a0008dc63158ea6161806a000941226c8c5200f8cda0208f9638a8e2e051406b020806a212850e03f8fca04c80a103fc08233685861438f9603f8ea62518c5238a8e2e2e59faa00f88ea0dc40a31618cda02884fa020850e3e5806a05f884a31284322e540ff3a9858602884fa020850e059806a21283160c281ae06680fe3f2a20a04c823619d419b028830a06b80d61618cda13e80821438f963a98b9273489463148e2a3888e2e05f84b2059806a2128d3e06688962e5821a04b813287b8fc9086c92a060803e3cc881e2a0875a3f241af3a985862e48cda02884fa020850e3e59cd205f816601a884a33e8d2a0669cc62e58cd23f2419b2e482aa6b18c3905fcbc218b962d028c57a01a884a1618ea602884ba2e48e9a0ac85922f48f91028c082028850e2f040a3028806a2128946314857a0208cda1618ea61c58f9638c8e222e49d76066817e3f28c4a1d69a2643e8b6a893873e0858931066cf963fb82b2152855e18a8ef6401834505fc5863a98cda0208f9638b89463148b6e00f81477ea8b9503fcc5a3188c39028c0820518cd9020c26e893873d01acea6161806a02080a2066817e03f873d05fc9ce378817e0aa419b0f08ebe3b2927d05fcda605f40ff09b80a3020806a1618ea613b80a203f83ce35040ff028806a0d781661618ea63198c39028c166020806a1618ea613b817605f8c3a16184ee01a8176161806a3a980823198b9613b8d4a22581662a88e7a2f5817e2f882f21a6873e336894631481267de924e00f80a203f892a0368e2a5d187123e5417f2ab8c0639e41770b08a6e13a416749a90623ac9271051ce2a1438f9501ac5860598ea601a81462ef829230e416710b8147051806b1618ea613b806a1e984ea0af8b9275d8d8a39e406b1618ea60599d7616184ee1248069059c58613b8ea6006860210b8c39020cb92161406b1618b921618ea6362806a2f5816636a8c5235c84ee35288962e58f42020892a00f40837348d8a01a854a0a284ee40a80820c0870e128416736981462ef8c19051c58613b80ae16182be2e4828a1618ea675d9cd2362873a2ef8e7904dca862f883f9006c1462ad81360498122006848a227401b05981462a78ab62ab84ea04d8b9e2d3801a2ed9f52222891a2ee8a0228a85860498a8e47481521c688fe67e9b5a6cf991a65c8cba01741672ad8b4e00684ea2ed81367d4888a2468bba00a8a9e2ab8b9e2808a2a3b9401b13a8bba2ed801a2ad81360498122325891a1f241472ad813604989e9006c1362ad8a9e2ab84ea2e78bba2d38cd628a801a733900e0028d7e05c97e9006ccd62a78ab62ab84ea04d8b9e28a81260488b4a054825a1c688fe122801904dc4ea2ed8a8e2a787462ee8c9604d9ff22ab802e14d856104dc4ea2ed82c5006c4ea2ed8bba2d3800a05c96a669b998a62f994232580663be885224f985e006a129041c4ea0d780af13a819203b810286380ad040cc9e13a40ef00984ea04387a63e2859502bc5863b980c1029d7320e794de6ce4047200803e5b887c61ed96dd00dc2061b8401f40a803d005c4d25c6400f69587c26994007001800e00780160c680360bf817e03b88f20da89e242e854d001c0067428446328801e15780a5001c10202b800e00780160c680360bf800601140a70078546029810201b80ae003801e005831a0bf89de22b842216f851619187522b8876a2e88c8e09f8135029c01e151800e005831a14183f6040806e0bf80a608781061ef8cc216881c60ab86f63db41070038016007831a056810201b82fe05190d671a8a49040c01e2c3821a06840af005800e007831a00d8d1202b8b0e39140af0038016007831a00d8d12141846a0fd9f2208d82fe01b8b3e04089de0e9842216f8ba604180ae7c18f6a3558ffe0d48d5a1528546145864a1dc8bf280a4103003801e005831a00d82fe7c88d1214183f608d806e0568b3d033c11263840a715389e271a8425007c016003801e02984620c380363448505029c0a6003801e08d8d06040843637580cd040caf639140a7003801e0058036344850611a80a63658a0a6fd8035029c01600d800e059801e08d806e10d8bca0409c6a1c2839a276401f05d800e007844a0298e5a2a78d86009808a0be85221584177003801605d8036007816600580360669bf6066800e141844e0a48a09011c04608e419b003801600d810e13b821a05b8e6628a88f208f829e00f41770078016003830e05d89de2df88ae0da842201d8af203b8506114832505dc00e0078de6141845243885061148176056840505dc30e14183f6114819a06b806e0519f321908f69051c15a119401f051821a00780732bd81a1007c0160078916051821a0b28036431803e06882d62c1848e01c8871007c14608682ca005800e05d89de0e98af22ea827216f8c2a1418b2600b8da2)))) (q (q (q (ReplayFast.packedGroup 6 0x6e87ca31d8ce23fe827e3a9878a870876e428427f09f8a7e37f88a62f3429f10a866d0a6c27e29f800e06a81f63708f9909fc51a46f827e2f38dba39d8bce000866e09b844670c81ca4f3868a30c8f9a286899237e90ce233902d09fd07a3a9a24e111826e19b8a0a42c868a3388bce0d39c5e3e69d3643e8b6a40b8dba165819e41e8a0a1a293be3fe8176716894630c42732879cf5098c00e28140a30288f71092ce160a940070cf800508fceaa167423b00388b508dc00e1a0421b00386a107dc00e42741cf0038a6906dcdc680641af003866106ac00e30a41a70038121068c00e1b441930038c11062c7ae1df403f202803d05ec7fa00f417323a803d05ac7de00f41631f8803d057c7d600f415b1f4803d04acb8e00f41131dd803d041cb7600f41031fb803d03dc7ea00f40f31fd803d039c7da00f40c31fc803d02fc0e600f40b703c803d029c9ae00f409f1e7803d025c79a00f4073271803d018ceb61ae40473aa81f500ec57621082b1006c01a2ef810500dc7a2868402f2e6803d009c00e2a58a6a1cc401702f80860059c6272681da15d401728d80867af80be00587e65d690c236b8a9219690da19f40171ca975a800400f0038016009810228d802600587a6003831e367865a00b8efe070402f00580263678a361cc865a00387a635d89c672e872d009c00e0f78032003807a3a8801628d80262c380620c0803604a888e1284027003807a28d8cd6107801625d8e56187800226d9c1a00e400f28d800e0578096027400f025801628d800e50084ea0438dc9003c046003802600b8d96165878a022896e4328059011c096003801628d8002011861e35780c23839bfa2c181a1011c096003801601c81a22bd8b0a02980467dc40a70688b0a2bd80a501cc09600584ea397807228d8e0e0038e823538dde011dbf60114073025801601c8e0a395887d01cc096003801602b8072025800e0058a3617e8cc68448092029dbf60d940970038006005a16a3ab80620cf817202540632c381a1003c01628d800e3b494023828e0e32b8062156409f00580ad025c15a0b8400f005800e89580963458d220059baa18380467dc8365003c0a63488e560278006005808e85a8c9202f81ce0e3800d029c09e0a28c0e001801628d80a62e1802600b808e85a8eae02f805a0c4811289580b600f879a6ea87fe790834279c9cf21b8826102dc0021eb88f605a409f0a28a3602740a72a88d8e27c409f3008d162dc82f5025c00205e400f200803e025809e0039749027c7b61f19745025c802025803d011c80200f8006027804602987ba5d383a25c240a73d99a59027c80200f800602780a61f18f2e00340a73d58005027c7b61f08009025da665d387ba696404764483a26994017064804626d801628d809600a824a02780a601e8d7610789ba2439b7a3958a65029c02a092801603d80a61838ede05840a700182ce200803e5cc83960c1409f3ab8021025c01603d863606d821a0c581ae00f809e0298005011c0960628ea21078112000801603d81a602d863606d821a0a6831606b81aa027815a01141a735e98260a6831605681a902dc02a00580f628d8d2639581a22c3875e0ff99bd025c00200580f628d809602d8d7a18d815f395812b04a808a33540b700c802e0238eae79a409700c801603d8a3602d80960238eae107a11204488861e882be2a540b70008d7a18d8cf28a58505005c01634a85064f1808a107811202d88fe8a584f102dd3c628d801634a81a22c28e8a00a80b623e8c720b59c1a3958cb102dca360058d2a4f1808a02d841e3a885068a5903502dc96625c82da297401700580b602fd0762c68f4236c878102dc0160098686069815d005c236005850628d80be38f803208e838608f8676056843601ea1123949ff202d423f1ef8a0908ec0be00c802e38f82360058a364658d821e58b9a87d9bf601e88ba8449bb23948b1e33240bf28d823a1cc8e0a00582360c5831a0a285060af8a9608f9c1e2f880be240423f02383160c6828a1418a52335a1fe06ea2961f2a19e23e423b023809608d8a36394a11108dca367e6834e0008846250401734e8d1234d8016018e256000401728d94023829f9a250828a0c582fe023854a1578b1625883ba3209ac6430800687f803e00580620e782366d84063613973a01899a508dd7ba1f09b41086d9f26d1839e17941b70c6863503dc0f606d84f613b803506dc0f600f88c623789b689585c240b41af0c688025d68f41058e2220929dcd03dc0f600dca363358032022818e107812a4328e0e00d40f72258a3613b80f6741871903dc89603d889606d81ae1e58a36054816103dc4ee365879600b81a22bd8b0a20080f622e8822107416338f8896221867627f8162844807a10d41b711484566e641af1e581ae0c5831a16e896e1c041af0c5831a200419b07b81b66e58e8e01f8c7505fc2de13882b20518ac20ba852905dc8e600f41672dc8b821b48d2d051c35e00640ff) (ReplayFast.packedGroup 6 0x3b6821a058816a00d81960399d1a2c481120738aca2a68a8e2a28172322812220a815603181de13a8b36172820a056860615c8c96321821605b8b664208f523f682a238d8639077c4fa03941cf2a689e9056c4ea17f8b35039c8fe7468882086819600d816a05681620398eda7468a9a2c4811207381de0488b4a4648ee608f889239c8331077ca9a24689f631d919222441cf37182067588c2e3b941972c2894674640cf2eca1ed00dceda138821a05a8036033816211d832d033c09200d8eda138821a058816a0cb84720d682920994037086816a0588eda00d80ce23f886631b84e279f84ea0658b0a0738231033c4ee03341977de84e9033ccf613a4037138803666c84a23b684ea7de8b0a051821a05a8162039812283a82e60778a62364942500dceda13a9f7a2c28036086816a05880e6033848a0cb40cf04284ea05180021278fce03181de5098d6e6949b326cd9f1e64140373b6821a039868a00d80ce138814613a84a61278fce0488b0a7de80c6077942635b8ee9033c0363b6821a05884e213a8a4e0d240371a28eda06584e213a8b0a33d8a4e7de823203388fe1268036073ca9628b4197065868a00084e23b6821a05a80e605184ea129849e3f381222c29f7a02480c647481de3ea8d6e66698ae6839f1e6804197073868a174800a31e8ada33f8eda08680e6199828e27e8e1213884ea129849e82f8092289819622641cf174800a1a281cd08ccb0a15441cf31e8cfe3b6821a05a8162138832e05184ea2d18b0a33d9ece0738fc27d7421b251818b0248189076c172045418f6fa89a102fc4ee045404f34e8115010ca7600240330aa8032096897a25b850a002804e895878a0108a0a097886a2a68ab632580be3958c1d02fca0a0a5800a70c8bfe0d390f5013dc3206382960a2804e1e98bfe2b590f63678565013c18e2ad8a9a07481da000804e00c825a080896e70c9f7a02f8c1e3498d1679f9e260b340bf06380020138e62213404f02f818d00cc04e0968202063825e00c84e2796404f0aa825a080897a022818e091825e08c804e0a28ab62af8c7a05599be12782fe0868e190bfcaaa6f042ab09682023c9825d04ac12a05c82a902fc2960a48c7a0028cb602f85d217399a502fc2960a48c7a0028b3a32d40b702d80bd046c4e20ac81461d08d8a0468aba05342fb2ba800904dcc0a04d42df31d88850b5cff25e68fd10b1c07e78940bf02f80590abe10638e4243146800908fc9ee27f873106bc1ae002423b0038d3a3b94097025803d085c3e6350811505ec96e2608179050ca2a4288a59041c756351811503bc1060ab400b00282fa3c4400b0c4823e003800a3c794ba09d824289582c5002c2d60bf82160b7823e0b5942e08e81aa00280d6036802e09f8b5a0cc400b08f942e08e81aa04584d623482160b580ee337800a3279751002d42e06a8a2a0b78dc6003844e114a01e11583066e3897a260860a6f88892050807a729800a1db802d03bd42e04588d208f81aa08e89be28a82160b78dc600382d608380ee0c18e3e18d843601e841e1ba9e266de817616a9bc209a909a0eb430726f83160c68b5a43640ef07f84d623489be28a803200380ee5aa9a6a00188ba0c784a243680ce2f1a0aa280421708f800e25182163ee953609d824250b82c5085c94608f83423d083460c1811608e85061359a22697876609f855e085894e0c8421708582d50c1c3060b543470b5834608f43430b5823e0d083470c181a90d0c34208f80ae141942e00082c625088ce34e86350d0c23e0b58db602b85060c1d42e0bf423f0b5826a0c48ef23c783462d58b9204583062c083420b18bae08f8fd60489cfa3e885950c1c3120c18f1d0d1c3123c783462c083075eb83050d1c30628783460c48f1e3718ef250b89be3a181164228dea3a98bea35c8e3a43b8ff64608f0e3ee43470c48f1e371807237b8dea3a98d720d18b0228783420b1942e045908a2348bea38e90de43b83b6409817642aa0fe05e43473b583050c4c3120be811615e82d63bc83420b18e76282834e1658ea61a286e22eb8b02717819e0229d3622590fa4408b6a42d894606e8fba1f2899a286892e3c481221d98e4e05d909900ec19e35c892600e434309b82d50cfc17a005803d0c9e256045431389583070b582ff09b82c50bec26a0b542f72869b810b5e24e0b542f32678a4600088be1d98d721f38b563bf416705981150bac11604a82cd0b5cf060b58e6e4478f0632293120ba834e4c98ec62fa8242165812606e812222287ca31792ba052877905fc17e13882b215d8566048867e3e2a15e35986ea76342eb0b58f050b8c9aa04542db03e9b950b5c2760b142cf05c90aa05e42cb2d5852604a42c73bda24e13142bf13e81150abc09605e427f01c802e436411709f811616242ab01c90aa00f4117045826a09f42a742c86da31e429f2ac80590a6cea6428878909fc27e4f38446329834e09fc29a40b907a3e6829e28285961a281260488c5e)) (q (ReplayFast.packedGroup 6 0x99801508bd1ea005422b4798015086dfe2005421771c8015084ddf200541fb7c28015078ddc600541df7658015076c8d600541cf085801506fc4d600541a31368015065cc42005418b30f801505ecbe600541732fc8015059cbea005416370f801504ac8a20054117230801503fc8ca00540d32348015030c8e200540bf3aa801502ecec600540873118015020cce6005404f132801500ec172005402700581aa1c9401700e826e01383260208016247a09600980be02e80d601383264068d7200e820e04580860ba40a303a8889010c1be3bb402701383260df8f9602f812602e90622f08dfa01081fe2f788ba39a80261ab8219010c3260138bc203480ba3f280fe03c80c205780be04980a22f5906240680160e585ae0478da63628e6a0d78dd203a804103fc016251a09602f80d20288bd601383264188da6362807203b8a620af82b22d38355034c01636a80be0af83267c0804e3f284aa4068fae0628281028c04e0c9901a3f2881612a801635c8396028837e3e58a1e37f82ad028c04e0c98fca02f901a0e5837639a80a23e5822e2f0811e16b40a301383263f2901a20584aa0058d720e58a1e02840bf01383260038f962518fae0e4804e0c9901a0038f962fd801635c9faa00e899a287839638e82f643b876240982ea22a8fc902ec04e0c9901a0058d720e5837e3e58a1e0b88bf62518fae7ea812a12a8fca20580a30e482ad020c9463eb4017013832602e89463eb906240680163e5803a0e583162f0825a0958dfa1a2812e0208fca009821208f80720f6817d020c316095804e0c980ba418814a04f8f8a1d08576023841d009c04e0c9839602f4017020800e06882be1e981660288c2e3818a3603480260b085722c78122005a0ea3e240d3003808206882be1e9812603489d6068800e0af81261e989e9034c08206582e6068800e0af87a604980a215c870e0f184a1020c1a20038c2e3828a3602082a102fce6a4068bc22298fc902ec26e00e40a302882960688c2e3828a360a8800e0af816602e9d921bb40bb00382b1028c1a230b8e0628d82a208c93c5013c26a00e40430488c6a246888900ec03a01c81ce893894602880ea01e80ba369a09602f898226181fa081817a37b81e2077804e1e988ba016888a04380ae0c0854a1288b52010836a05b881902fc03a25180ba82582ea028807a073825a095810a882841e02f848a0ac832902ec03a02880720c580ba0ba8316213807a09590ca882841e05f80fd02ec84e2518f422f688ba09540a3251803a01c81ce0c982e2028832237a897e00f818608e80d1028c03a02882e2073894601ca0960d8818673481e2013833602b86320ae8a2609540a3251807207389820c5a096061403b0dfa24e25180a200e40870af81260ac80b900ec08626783962368b8a28e905a2da901e3df8f7a3ec918200e9c85028c276021c32689393a60c9a24e02192fa4da837e4e88a1e3dc913a0e585ea37e90fa1bc9e0605880a22098d7204981ce02f837605f82b202e8071058c39689383260df93a237e8f724da80864be85ea43e86f27818b6a1a78a1e44e92d2130811e4df89464e381ce0c682b20af832a3fb8b221e882ee5a08f8a1d085622b48d72166918262e9a4a4779859021c5120c9a24e0df93a24e98dfa0818dc64da913a0e5868a1b792d2229937e05890aa01c812a0ba81da262808624689f60b74163058868a08188c60ec81fe095812631d40570718055063cd720718576063831e08a40a30c9837e02880fd0a0c28253440bb0ce832a02e9e250e5c326000439337e8bc10bac0720ba438f00b82cb0278185056cc8a05641170b2811505fc5ca05f438b322887904dcc8a1db400b04d800904ac12a045438732288fd0e0cc8a141424b09280090dfdace0454083172808204540ff00280fe04541c317281c10a9c2a600240a317280a10ddc52e002437313380090dac5ca1a4436732286c90d7ce7a045435b1728ee1015c056002435728481150d4c5ca22c41ab32281a9068c1a2045434b8a780090d1c5ca1b9434319c80090ccc5ca0fb41f732281f50cbcc8a424432375d81150c6ce9a045431755a81150c4cc8a3c643078a480090bfcc8a88c42cf3229db50ade24200242ab30280090a8c65a002428f31e800909ecc8a82142673229c91097c5ca83442476ff800908fdffe00242331729ea508bc27a002421b4f98009085cc8a31f420b3838009078cd2204541df3428115073cb920454197319811505ccc8a3b9416f17286e105ac6da00241631b58009056c11607882b608b41132fb8dc1041c6ea78940e7138894600d9d1a2c28afe04140c711a848213a409b118847900dc036048821a05d816a0588eda0268339014c626014409b165809a37c884e317858e0cc4037251819600d821a05a81623b680e67468a8e2a68aca2c481120318566000816e32282a23d68fe20568b423899b625ed863a42585ca6d98d122cd416f648815b34e84ea056810e22740c7) (ReplayFast.packedGroup 6 0xd78159005c06a03e803d001c01e005800608880d201889463ec80923dc9eba4158a8207783327fc8c35024c01e01880062518fb20888016165819e0248c367fc833243e8b6a716834e0324093007859600c868a067806200189463ec82220058e0207788a643e8fea2da9c5a0784063072801e034822200580da0188a3606980927ae905e4058ec2070801e7088e4203581b20bc80b5024c06202489b641881a60388e41024c9b6418806228d81c2005406300780da28589b6088801638080623e581667f285ae5e690fa1bc818e38e406300780d208880160249eba4158a8201882220059d2e7fc81520b5406300789b60349fca01840db00789b60058fae3e980924029d2e203815228d8e7e0c68f8d024c01e28388160864017005830600581ae02440cb0018f7a07881f23fa4093005834a0a9810d015c35e4298355005c0164f3801e00180563dc80fe2838c3606580160d0800200381a64f18126090824e3db868a36e811e2b78fea26480423ec40570d38017001805626d8f7a30d8016065804e0428dba0908f6d015c01e032811603680620d7809201540cb00780d203281e203682b6018410f00780063de8f720b38fe9032c01e00180ca26d8f7a30d801608b8fe9032c00200e8169018c0da00080620918f95018c01e28380ca3a5904a36e86b201881ca2648f8d032c01e283816637e80ca32a810e43e91061bc8f8238e9eba35c85a639f410f36e97d671d410b00782165e58259032c0ca00740db00780063de8c363dc80cb065804e0c5832242b89562a08259024c00200381aa07d807b00e9b5500fc03e00d8185011dcd20614007032813a28a9652165808a04282a60908092011800607882f6073807a0488036317a20a0e3815501ec1aa07d81be012c33a6a04007032813a04282a60908046024859600c8a2a08380da04382567fb897a261820201e888a06a833a0128005011c01e42190660119045043ca2a59481361e2859600c825221b810e2138cce0aa410f3ed8135024c13a04282a628a965225b8a520248255042c13a032820e04281120788152036825625b81520958202261898225e9fee07885960228a2a01e81fe1f2888a5a0810e06aa29600141ff0a5829219e83365d7806e1759735044c10a04e859600c868a02280ca08881ba04481221f2908607c9069044c1aa07d81be04482ee3e7410b04e8596022803228a965205b820673e827a0428092294835206d81fe3bb829e22e82f65ab821e5924093007813a28a9652042809209e8596088820e1e29e964288136036814a0b197be5e781961d98e7d04ec01e089813a0909ff20c6826e39a413b007822637e8a1e05980ca088803a0a3813a09b906216b979a43e89461bc8fae38ea05a0c782af35c807205f428f089822209b824700785ae39a804e80581960df416b00780d20d582f60739b5904ec01e034834a05a82460d5828e04e9b5606a84ad089c0ca09b8f95088cea60e041f30ab801d079c13659441e305d8141032c01e28d8cd60038126034834e06981ba0328c5e09887ca22e83560bd81ce5ea821e6af40cb09b9061007c01e0328f860d38396032c01e032827609a95ee4f39369032c01e26d826a0d39371007c0ca09a801d032c01e00981f2079936a7178036225937626f812244b80ba1658126317812e06e8f8a31d84b622e80ca4d881364b1831206190ae2d581e107cc1e626d923e007802607c41e709d801d02fc1aa044401f0e589b628a8f7e41080be594889600782427fc9cfa3a4812e042804e07780924408f3642d818207880d60368b564288176028c2ca055401f0e58a2a5948896165808a0679012282868a41080be26d8f7e40e81e674d90fe4408f4a40c90b6028822205d903e06283020488036317812e218878e2548226035802e00742232699dd9028d04202f83964048a0a1a2903a74d910242d90fa2da90fe36e89b63df81e628a965222585960678a42088894606e93660de890a24b895e1d8878e02887b204d81e20ae86c23a440a30e58a2a5949042404817600b903e00783020284397406a24e09b8f7d0e4c0ce0e2e23a05841070ac84e2763888901ec07a0414387609991a67e8d5265c438339d8001024c036024841d0afc0ba06881960af437f5e582150afc2165e582bd0b6da7264697b20c3917a65c41ef07b82d9056d0aa0d540170568015044c112005436b1d28015014c052005436776b80150d7c38a005413704d80150d5c386005433b0e080150cdd0f2005432f0d980150cace9e00541ab06a80150c9c416005432311080150c7ca22005431b1398015018c06200543170f58015011c046005431312180150c0c69600542ff522801507dc1f600542f70cb80150a1c28600542ef59e80150bad64200542e721d80150b8c54200542df3ca80150b3c85600542c30c480150afc85e00542bb7f080150abc64e0054283861801509ec2fe00542670b38015096c6be005423f09e801508ecf0a0054233))) (q (q (ReplayFast.packedGroup 6 0x1c002073834e0d580ae00282fe001400f0038003000801628a81e6004804e03b8016165808a251806200a80ba0488c25005c042004c00207289b60d78022002809201a8079000c012009800226d8032005803a00d4013009800200c85960a9803e048807e0cb8c5e02c8012006403716581228828619009c00226d802600d804e01440370138026011800203890a226d8032005805a03b8132021859603f8142048861a2d5803602840470a68001009c02600fc03200089b607a812204987ca00ec04e03b4027004800242880320cb8146048802600f826613a81261ea4027004809e00082a6006c0160008a2a00c81460cb888a7848126048825e05887aa13a40130a2800200c808e04887ca06e8595000c03a006801200c800200980160d583d2011804a017806603980c6041406765c9b5602f991a12ca14a3d78f220739b5a0da80f60b697b26b080ea01980aa037405f00480a628c801a00c800200980160d583d201196ce017830e0c2836a025a2a5017c09a039404b0d58002012812674790c20da84625c8404b0d580020ef812674790c20da972211b8385006c0120058356000804600c8b0a07e80e60069b59004c03200983e20058356000804600c80260f4991a6cf80760b496d25b284b26d580fa03283be67e805e3d38f5a4009c163f880ce17785da2798f3242b8012035830a060a21a65c401312c83622d5830e020801265c4027005804603883561378026687404703080b6024403306a80ba01b80da06f801600c82a6073801a012403302b81aa06f80ba0d59a6a0118031001d0be00141071958005007c11e00741030078286001401b00682e503fc22a00740fb20b801d03cc81600740ef006914903ac5b600140e30688005036c62200140d31a38005033c01a18e40cb20d801d02fc17a00740bb05c801d02dc12a00740af034801d024c01a581407b0069615018c01a4e5405b0069385014c01a4b6404f09a8005005c0160cb802205d80420669d2d005c02205d80160ce80473058041005c0460088176005802205d8041011c02205d80f20409d2201040238938021010c006006827617b4033001801e03481a206a81720ce9a69008c02e2958006006802e165802209a81d206e814a04f914a016402f001801a09d826a44e82624e840271c18005005c0620d78015006c01e0018026002826a00b801a0dda24e4e982be4b4401b007800600b8e1e00e801a0d780720d5806203481a218980520b886a60e48b561bd815237b834615a402f00780060098126048859626d826a059802e0af803200a80460a9911201092cd011c01e001802e00c8e1e28a9652009812604881a2189805208f82320d6832e1b3a0c2317403300780060af81a202e816616580321a282ee26d826a28792ca7fc82a64bc86262a9402f0078006009812604889b609a80ba287816600b938a205822e0d992de40882a643a821100bc9b6455859600a80424e6401b001801e02e80d200981a269c81660f89b55002c276001e24e01189be75f801e0018046006802e0d38eba0598bfa3b389be0ce800a08b8ff2165835200a81220758fc5011c0062f080060db402f0018f3e00b800609b8bc100bc00a001802e00380be3ae402f00680063b3812207a859607487c9006c01a0d380062f0801a28d8ece00b800a09b9ff20708f3d006c01e0018ece088802e0028eba0598dfe02f801a2f0803a03f80466d580366d089463f183261d982ad011c006006803a0028eba02f802e88e8046058401b00280063ae80be39d800626f8ece00b800a05f82b23698d8a376814e0068a61011c23a051402f088802e00180460d38bc1011c02e007800600289463678fc608d819e721827e05b803100bc01e00280063ae8dfe0118bc200e80fe2518fc626483267ae82de35c905a18a87423788b6a0679c5a00b4047001809200780063ae81662fe822e3fc802b0118595002c00a0018bc20a98029011c01e067832a078402b007804600280062f0802a3ae81be06a816628a8ece0ce80ae5aa808e165841e15790ca0928371011c01e00280062f089463f1802a3ae816628a8ece3358122088819e06e8f8a0ca81e23fc822e2fe80ea041402b00280060be8bc1002c01e01e8a4600080fe00180b603280da7e48fc67ae906e3ce800a00a80e200b800600e80723b381aa01180d60578356033812e060804e0468bf9038ca4600e838900ac0b64f1400b03680ca01c807a03b80e2082819200a8009038c01e291800203f800602d80da7e48fc67ae905a01e8bd600e8eba6219b3e2498271036c0b601e9f7a2c28c2228c8fe60b040cb01e81aa032812644540cb0078a0e2918002076905a40780b601e8bd60019f920ba8fc502dc006071836d01ec07a001826e07b8f3d024c9463f1407b0078a46000809203f835e01e801e00181663ae40930078a4600080fe0018a360a88d723668fc67ae905a2da9292778406b0078792205811628589961d99e2220f4063) (ReplayFast.packedGroup 2 0x138222000834e001a24e003800a4b492fa4e9801e00b937d003c00e893802d003c00a0d5a24e4df800206b800689392fa03480f203880ae4e98102380818a0a08dba01c9d1642b878e0208b560cf40077fc8002003834e37182060018022015891a06d81260488eed)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z551:=zu 10 1 [8,14,42] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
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
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  intro h8 h16 h70 h78 h79 h84 h90 h102 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u15 := (R u79 (m.sepC 14 (by decide)) 79)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u92 := (R u124 (R u90 (R u84 (zu 27 1 [25,19,59] (by decide)) 84) 90) 124)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u109 (R u107 (R u79 (zu 46 1 [44,42,14] (by decide)) 79) 107) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u77 := (R u109 (R u79 (R u78 (zu 12 1 [13,14,44] (by decide)) 78) 79) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27790 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1151,(zp true [21,31,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1886,(zp false [6,29,33] [] 0 0 (by decide)),Z1886,Z1886⟩,(zu 53 1 [52,55,61] (by decide))⟩,⟨⟨Z194,(zb 62 3 (by decide)),Z194,Z194⟩,⟨(R u84 Z1245 84),(zp true [26,55,61] [] 0 0 (by decide)),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2100 u72 72),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(zp true [31,41] [16] 1 0 (by decide)),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1505,(zp true [38,47,55] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(zp false [20,51,63] [] 0 0 (by decide)),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u84 Z1018 84),(zp true [11,26,61] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1636,(zp false [3,17,33] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.2.2.1,(zp false [29,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1168,(zp true [22,26,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z1966 u6 6),(zp false [9,20,30] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z342,(zp true [11,55] [16] 1 0 (by decide)),Z342,Z342⟩,⟨(R u90 Z1340 90),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2203,(zp false [18,23,39] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 Z1546 90),(zp false [3,39] [40] 1 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z1063,(zp true [11,31,55] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [3,23,29] [] 0 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.2.1.1.2.2.1,(zp false [33,53,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1189,(R (zp true [22,37,38] [] 0 0 (by decide)) u102 102),Z1189,Z1189⟩,⟨(R Z2043 u111 111),(zp false [9,29,63] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u127 127)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1362,(zp true [31,38,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u60 60)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u90 Z1563 90),(zp false [20,30] [40] 1 0 (by decide)),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨bk49.1.1.2.2.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z1094,(zp true [11,38,55] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R Z1780 u102 102),(zp false [3,29,53] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u84 (zu 51 1 [49,55,19] (by decide)) 84),(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u8 Z1209 8),(zp true [26,31,35] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2061,(zp false [17,23,51] [] 0 0 (by decide)),Z2061,Z2061⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨(R u78 Z496 78),(zp true [26,61] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,29,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨(R u90 Z927 90),(zp true [11,22,35] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u79 Z1601 79),(zp false [29,54] [40] 1 0 (by decide)),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨bk113.1.1.1.1.1,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z1125,(zp true [21,22,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1853,(zp false [6,9,29] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.2.2.1.1,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1155,(zp true [21,31,61] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1890,(zp false [6,29,54] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [11,22] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1276 u26 26),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [31,47] [32] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1515 u77 77),(zp true [41,47,55] [] 0 0 (by decide)),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨bk45.2.2.1.1.2.2,(zp false [23,24,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u84 Z1025 84),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1640,(zp false [3,18,29] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨bk113.2.1.1.1.1,(zp false [29,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1177,(zp true [22,28,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2006,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2006,Z2006⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨(R u79 Z346 79),(R (zp true [11,62] [16] 0 0 (by decide)) u127 127),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1350 90),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u79 Z767 79),(zp true [38,61] [32] 0 1 (by decide)),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u90 Z1550 90),(zp false [9,20] [40] 1 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨Z2478,(zp false [23,30,63] [] 0 0 (by decide)),Z2478,Z2478⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z1068,(zp true [11,35,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,23,53] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(zp false [39,53,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 51 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1193,(zp true [22,41,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z2048 u111 111),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [22,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1371,(zp true [31,41,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1574,(zp false [20,53] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.2.2.2,(zp false [24,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1099,(zp true [11,41,55] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u124 (R u84 (zu 51 1 [55,59,19] (by decide)) 84) 124),(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 8 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1216,(zp true [26,31,55] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨(R u8 Z2065 8),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [28,35] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1468,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u124 (zu 59 1 [58,57,63] (by decide)) 124)⟩,⟨⟨(R Z959 u20 20),(zp true [11,22,47] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1609,(zp false [39,63] [46] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.2.2.1.1,(zp false [29,30,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R u124 (zu 63 1 [61,59,55] (by decide)) 124)⟩,⟨⟨(R u70 Z1133 70),(zp true [21,26,35] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1864,(zp false [6,18,29] [] 0 0 (by decide)),Z1864,Z1864⟩,bk113.2.1.2.2.2.1,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 37 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1159,(zp true [21,41,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 53 1 [52,55,49,61,21] (by decide))⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1281 90),(zp true [28,31,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2170,(zp false [17,51,63] [] 0 0 (by decide)),Z2170,Z2170⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u16 Z584 16),(zp true [31,61] [16] 1 0 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1521,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),Z1521,Z1521⟩,⟨bk109.2.2.1.1.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zu 61 0 [60,63,29] (by decide))⟩,⟨⟨(R u84 Z1034 84),(zp true [11,28,55] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1645 16),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2575,(zp false [29,54,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1181,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1181,Z1181⟩,⟨Z2021,(zp false [9,23,53] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u8 Z360 8),(zp true [21,28] [16] 1 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),(zp true [47,55] [16] 1 0 (by decide)),(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1554,(zp false [17,39] [40] 1 0 (by decide)),Z1554,Z1554⟩,⟨(R (R Z2485 u80 80) u111 111),(zp false [23,33,63] [] 0 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z1076,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1076,Z1076⟩,⟨Z1731,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1731,Z1731⟩,⟨(R (R Z2652 u20 20) u60 60),(zp false [51,53,63] [] 0 0 (by decide)),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 54 2 (by decide)),Z88,Z88⟩,⟨Z1197,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1197,Z1197⟩,⟨Z2052,(zp false [17,20,51] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1407 u92 92),(zp true [31,47,55] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,24,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1581,(zp false [23,29] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z1106,(zp true [11,47,61] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk49.2.2.1.1.2.2,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 61 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1228 84),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2069 8),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨Z512,(zp true [28,55] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1477,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1477,Z1477⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u124 (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) 124)⟩,⟨⟨(R u84 Z968 84),(zp true [11,26,28] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1620 u127 127),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.1.2.2.1.2.2,(zp false [29,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨(R u70 Z1137 70),(zp true [21,26,55] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,(zp false [6,20,53] [] 0 0 (by decide)),Z1876,Z1876⟩,(zu 53 0 [55,49,61] (by decide)),(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1164,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1164,Z1164⟩,⟨Z1955,(zp false [9,18,29] [] 0 0 (by decide)),Z1955,Z1955⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u102 102)⟩,⟨⟨(R u8 Z310 8),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1287 90),(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,(zp false [18,20,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [23,29,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 61 0 [63,45,29] (by decide))⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1660,(zp false [3,20,39] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.2.1.1.1.2.1,(zp false [30,51,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1185,(zp true [22,31,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2032,(zp false [9,29,33] [] 0 0 (by decide)),Z2032,Z2032⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u127 127)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [22,28] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1358 90),(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,39,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z796 16),(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1558 90),(zp false [20,23] [40] 1 0 (by decide)),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨bk49.1.1.1.2.2.1,(zp false [23,39,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z1089,(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),Z1089,Z1089⟩,⟨Z1756,(zp false [3,29,30] [] 0 0 (by decide)),Z1756,Z1756⟩,(R u84 (zu 51 1 [50,55,19] (by decide)) 84),(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1201,(zp true [26,28,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2057,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2057,Z2057⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [26,38] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1411 u92 92),(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1590,(zp false [29,33] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R Z1119 u6 6),(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1840,(zp false [3,39,63] [] 0 0 (by decide)),Z1840,Z1840⟩,bk113.2.2.1.2.1,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 62 0 (by decide)),Z182,Z182⟩,⟨Z1236,(zp true [26,41,55] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2092,(zp false [17,29,51] [] 0 0 (by decide)),Z2092,Z2092⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1493,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),Z1493,Z1493⟩,⟨bk109.2.1.1.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) 124)⟩,⟨⟨Z981,(zp true [11,26,38] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1630,(zp false [3,9,53] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,33,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R u124 (zu 63 1 [59,47,31] (by decide)) 124)⟩,⟨⟨Z1143,(zp true [21,28,47] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1881,(zp false [6,24,54] [] 0 0 (by decide)),Z1881,Z1881⟩,(zu 53 0 [55,37,21] (by decide)),(zb 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1152,(zp true [21,31,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1887,(zp false [6,29,39] [] 0 0 (by decide)),Z1887,Z1887⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1251 u72 72),(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2101 u72 72) u102 102),(zp false [17,30,63] [] 0 0 (by decide)),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(zp true [31,41] [32] 0 1 (by decide)),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1507,(zp true [38,47,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨Z2329,(zp false [20,53,54] [] 0 0 (by decide)),Z2329,Z2329⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u84 Z1019 84),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1637 16),(zp false [3,17,39] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 42 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1172,(zp true [22,26,61] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R Z1967 u6 6),(zp false [9,20,53] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R u79 Z343 79),(zp true [11,55] [32] 0 1 (by decide)),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1341 90),(zp true [28,55,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2204,(zp false [18,23,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [38,41] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1547,(zp false [3,39] [46] 0 0 (by decide)),Z1547,Z1547⟩,⟨Z2435,(zp false [23,29,63] [] 0 0 (by decide)),Z2435,Z2435⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z1064,(zp true [11,31,61] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R Z1675 u80 80),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.2.1.1.1.2.2,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1190,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨(R Z2044 u111 111),(zp false [9,39,63] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127)⟩,⟨⟨Z406,(zp true [22,41] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1365,(zp true [31,38,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,23,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u124 (zu 57 1 [56,59,61] (by decide)) 124)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,21,22] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),(zp false [20,33] [40] 1 0 (by decide)),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u49 Z2505 49),(zp false [23,53,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z1095,(zp true [11,38,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1781,(zp false [3,29,54] [] 0 0 (by decide)),Z1781,Z1781⟩,(R u124 (zu 51 1 [49,59,35] (by decide)) 124),(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1210,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1210,Z1210⟩,⟨(R u8 Z2062 8),(zp false [17,23,53] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [26,61] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u60 60),(zp true [35,38,55] [] 0 0 (by decide)),(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z1439 u20 20) u26 26) u60 60)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [20,29,33] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨Z936,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨Z1603,(zp false [29,63] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨(R u113 Z2521 113),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨(R u70 Z1127 70),(zp true [21,22,55] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1856,(zp false [6,17,20] [] 0 0 (by decide)),Z1856,Z1856⟩,bk113.2.2.1.2.2.2,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1156,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1156,Z1156⟩,⟨bk45.1.1.2.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1278 u26 26),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,39,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R u16 Z577 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1516 u77 77),(zp true [41,47,61] [] 0 0 (by decide)),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨bk45.2.1.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u84 Z1027 84),(zp true [11,28,38] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1641 16),(zp false [3,18,39] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1178,(zp true [22,28,61] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2017,(zp false [9,23,29] [] 0 0 (by decide)),Z2017,Z2017⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z349 u72 72),(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1351 90),(zp true [31,35,47] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk43.2.1.1.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk49.2.2.2.1.2.2⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp false [17,20] [40] 1 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R Z2482 u111 111),(zp false [23,33,39] [] 0 0 (by decide)),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨Z1070,(zp true [11,35,55] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,24,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2628,(zp false [39,53,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1194,(zp true [22,41,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2049,(zp false [17,20,29] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [22,61] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1385,(zp true [31,41,55] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,23,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u124 (zu 57 1 [59,61,49] (by decide)) 124)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,35] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1576,(zp false [20,54] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.1.1.2.2,(zp false [24,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z1100,(zp true [11,41,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u84 (zu 51 1 [55,35,19] (by decide)) 84),(zb 21 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 0 (by decide)),Z141,Z141⟩,⟨(R u8 Z1217 8),(zp true [26,31,61] [] 0 0 (by decide)),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2066,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2066,Z2066⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨(R u78 Z503 78),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1471,(zp true [35,55,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u124 (zu 59 1 [58,63,51] (by decide)) 124)⟩,⟨⟨(R Z960 u20 20),(zp true [11,22,55] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u79 Z1610 79),(zp false [3,6,20] [] 0 0 (by decide)),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨bk49.1.2.1.2.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R u124 (zu 63 1 [61,59,47] (by decide)) 124)⟩,⟨⟨Z1134,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1134,Z1134⟩,⟨Z1870,(zp false [6,18,54] [] 0 0 (by decide)),Z1870,Z1870⟩,(m.sepC 53 (by decide)),(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1160,(zp true [21,41,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.2.1.1.1,(zp false [6,39,63] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [11,31] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1283 90),(zp true [28,31,61] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,(zp false [17,53,54] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z589,(zp true [31,61] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1523,(zp true [47,55,61] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.2.1.1.2,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(zp true [11,28,61] [] 0 0 (by decide)),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1647,(zp false [3,20,29] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1182,(zp true [22,31,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2025,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [21,28] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(zp true [47,55] [32] 0 1 (by decide)),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u78 Z1555 78),(zp false [17,53] [40] 1 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [23,39,51] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z1077,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1077,Z1077⟩,⟨Z1742,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z1742,Z1742⟩,⟨(R (R Z2653 u20 20) u60 60),(zp false [51,54,63] [] 0 0 (by decide)),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1198,(zp true [22,55,61] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R u8 Z2053 8),(zp false [17,20,53] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [26,28] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1408 u92 92),(zp true [31,47,61] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u124 (R u90 (zu 57 1 [59,49,25] (by decide)) 90) 124)⟩,⟨⟨(R Z906 u20 20),(zp true [11,21,47] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1583,(zp false [23,39] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z1108,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1108,Z1108⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk49.2.1.2.2.2.2,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z176,(m.conC 7 (by decide)),Z176,Z176⟩,⟨Z1229,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1229,Z1229⟩,⟨Z2080,(zp false [17,29,30] [] 0 0 (by decide)),Z2080,Z2080⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1487,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1487,Z1487⟩,⟨(R u45 Z2312 45),(zp false [20,30,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) 124)⟩,⟨⟨(R u84 Z969 84),(zp true [11,26,31] [] 0 0 (by decide)),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1625,(zp false [3,9,20] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨(R u70 Z1138 70),(zp true [21,28,31] [] 0 0 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1878,(zp false [6,23,29] [] 0 0 (by decide)),Z1878,Z1878⟩,(zu 53 0 [55,49,37] (by decide)),(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1165,(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),Z1165,Z1165⟩,⟨Z1960,(zp false [9,20,23] [] 0 0 (by decide)),Z1960,Z1960⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z326 u15 15),(zp true [11,38] [32] 0 1 (by decide)),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1306,(zp true [28,41,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2195,(zp false [18,20,30] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [35,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1541 u26 26),(zp false [3,20] [40] 1 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [23,29,51] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(zp true [11,31,38] [] 0 0 (by decide)),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1666,(zp false [3,20,53] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨bk113.2.1.2.1.2.2,(zp false [30,54,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1186,(zp true [22,31,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2035,(zp false [9,29,51] [] 0 0 (by decide)),Z2035,Z2035⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u127 127)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [22,31] [16] 1 0 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R u90 Z1359 90) u92 92),(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,51,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u78 Z1559 78),(zp false [20,24] [40] 1 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk49.1.1.2.1.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z1090,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1090,Z1090⟩,⟨Z1773,(zp false [3,29,33] [] 0 0 (by decide)),Z1773,Z1773⟩,(R u124 (zu 51 1 [50,59,35] (by decide)) 124),(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 55 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1203,(zp true [26,28,47] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R u8 Z2058 8),(zp false [17,23,29] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨(R u90 Z488 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u84 Z922 84),(zp true [11,22,26] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1593 u15 15),(zp false [29,39] [40] 1 0 (by decide)),(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨(R Z1121 u6 6),(zp true [21,22,26] [] 0 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1849,(zp false [3,51,63] [] 0 0 (by decide)),Z1849,Z1849⟩,bk113.2.2.1.1.2.2,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(m.conC 6 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1238 84),(zp true [26,47,55] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1494,(R (zp true [37,55,61] [] 0 0 (by decide)) u102 102),Z1494,Z1494⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z982,(zp true [11,26,41] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u16 Z1631 16),(zp false [3,17,20] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.1.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u127 127)⟩,⟨⟨Z1148,(zp true [21,28,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1882,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1882,Z1882⟩,(zu 53 0 [61,37,21] (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 33 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1153,(zp true [21,31,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1888,(zp false [6,29,51] [] 0 0 (by decide)),Z1888,Z1888⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [11,21] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1267,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1267,Z1267⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,33,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,47] [16] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1510,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1510,Z1510⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u84 Z1021 84),(zp true [11,28,31] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1638,(zp false [3,17,51] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.2.2.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1175,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1175,Z1175⟩,⟨(R Z1969 u6 6),(zp false [9,20,54] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u79 Z344 79),(zp true [11,61] [16] 1 0 (by decide)),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1342 90),(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2205,(zp false [18,24,29] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [38,47] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u78 Z1548 78),(zp false [3,54] [40] 1 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u16 Z2455 16),(zp false [23,30,51] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z1065,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1065,Z1065⟩,⟨(R (R Z1676 u80 80) u92 92),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.2.1.1.2.2.2,(zp false [39,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 51 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1191,(zp true [22,38,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z2046 u111 111),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [22,47] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1368,(zp true [31,38,61] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [20,23,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u124 (R u90 (zu 57 1 [56,59,25] (by decide)) 90) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1572,(zp false [20,39] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.2.1,(zp false [23,54,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z1096,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1096,Z1096⟩,⟨(R Z1782 u102 102),(zp false [3,29,57] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u124 (R u84 (zu 51 1 [49,59,19] (by decide)) 84) 124),(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u8 Z1211 8),(zp true [26,31,38] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2063,(zp false [17,23,54] [] 0 0 (by decide)),Z2063,Z2063⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [28,31] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1466,(zp true [35,47,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z957 u20 20),(zp true [11,22,38] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u79 Z1604 79),(zp false [39,63] [40] 0 0 (by decide)),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨Z2522,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨(R u70 Z1129 70),(zp true [21,26,28] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1859,(zp false [6,17,29] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.2.1.2.2.1,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 37 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1157,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1157,Z1157⟩,⟨bk45.1.1.2.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1279 u26 26),(zp true [28,31,41] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,39,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z579,(zp true [31,55] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R Z1517 u77 77),(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩,⟨⟨(R u84 Z1028 84),(zp true [11,28,41] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1642 16),(zp false [3,18,63] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1179,Z1179⟩,⟨Z2018,(zp false [9,23,30] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [11,62] [32] 0 0 (by decide)) u127 127),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1352 90),(zp true [31,35,55] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(zp true [41,61] [16] 1 0 (by decide)),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u90 Z1552 90),(zp false [17,23] [40] 1 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R (R Z2483 u80 80) u111 111),(zp false [23,33,51] [] 0 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨Z1071,(zp true [11,35,61] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,24,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R (R Z2650 u20 20) u60 60),(zp false [39,54,63] [] 0 0 (by decide)),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1195,(zp true [22,47,55] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2050,(zp false [17,20,30] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R Z455 u77 77),(zp true [22,61] [32] 0 1 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1397,(zp true [31,41,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u124 (zu 57 1 [59,61,41] (by decide)) 124)⟩,⟨⟨Z883,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z883,Z883⟩,⟨Z1577,(zp false [20,57] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.1.1.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z1102,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,33,54] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u124 (R u84 (zu 51 1 [59,35,19] (by decide)) 84) 124),(zb 21 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(m.conC 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1221 8),(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2067 8),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [28,38] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1474,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Z1474,Z1474⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u124 (zu 59 1 [57,63,51] (by decide)) 124)⟩,⟨⟨Z962,(zp true [11,22,61] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u79 Z1612 79),(zp false [3,6,29] [] 0 0 (by decide)),(R u79 Z1612 79),(R u79 Z1612 79)⟩,⟨bk49.1.2.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R u124 (zu 63 1 [61,59,31] (by decide)) 124)⟩,⟨⟨(R u70 Z1135 70),(zp true [21,26,38] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1874,(zp false [6,20,23] [] 0 0 (by decide)),Z1874,Z1874⟩,(zu 53 0 [52,61,21] (by decide)),(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1161,(zp true [21,47,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z1939 u102 102),(zp false [9,17,29] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u102 102)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(zp true [11,35] [16] 1 0 (by decide)),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u90 Z1284 90),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,(zp false [17,53,63] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1528,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [23,29,30] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1653,(zp false [3,20,30] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.2.1.2.1.1,(zp false [29,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1183,(zp true [22,31,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2026,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [21,47] [16] 1 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R u90 Z1356 90) u92 92),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨bk107.2.1.1.1.1,(zp false [18,29,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [47,61] [16] 1 0 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u90 Z1556 90),(zp false [17,57] [40] 1 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk49.1.1.1.1.2.2,(zp false [23,39,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z1082,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1082,Z1082⟩,⟨Z1754,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1754,Z1754⟩,⟨(R (R Z2654 u20 20) u60 60),(zp false [51,57,63] [] 0 0 (by decide)),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1199,(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),Z1199,Z1199⟩,⟨Z2054,(zp false [17,20,54] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [26,31] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1409 u92 92),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u124 (R u90 (zu 57 1 [59,41,25] (by decide)) 90) 124)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [11,21,55] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1585,(zp false [23,53] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z1110,(zp true [11,55,61] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk107.1.2.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk49.2.2.1.2.1,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 61 3 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1232 84),(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2081,(zp false [17,29,33] [] 0 0 (by decide)),Z2081,Z2081⟩,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1488,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) 124)⟩,⟨⟨(R u84 Z971 84),(zp true [11,26,35] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1626,(zp false [3,9,29] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.2.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩,⟨⟨(R u70 Z1140 70),(zp true [21,28,35] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(zp false [6,23,39] [] 0 0 (by decide)),Z1879,Z1879⟩,(zu 53 0 [55,61,37] (by decide)),(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1166,(zp true [22,26,31] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1964,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z1964,Z1964⟩,(zu 54 0 [55,52,22] (by decide))⟩,⟨⟨(R u79 Z340 79),(zp true [11,47] [16] 1 0 (by decide)),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1338 90),(zp true [28,47,55] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2201,(zp false [18,20,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp false [3,29] [40] 1 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(zp true [11,31,41] [] 0 0 (by decide)),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1672 u80 80) u92 92),(zp false [3,20,63] [] 0 0 (by decide)),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨bk113.2.1.2.2.1,(zp false [33,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 48 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1187,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1187,Z1187⟩,⟨Z2038,(zp false [9,29,53] [] 0 0 (by decide)),Z2038,Z2038⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R u8 Z372 8),(zp true [22,31] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1360,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1360,Z1360⟩,⟨bk107.1.2.2.1.1,(zp false [20,23,24] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u78 Z1561 78),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk49.1.1.2.1.2.2,(zp false [23,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z1091,(zp true [11,38,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R Z1778 u102 102),(zp false [3,29,39] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u124 (R u84 (zu 51 1 [50,59,19] (by decide)) 84) 124),(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 9 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u8 Z1204 8),(zp true [26,28,61] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2059 8),(zp false [17,23,30] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [26,55] [16] 1 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(zp true [11,22,28] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1599,(zp false [29,51] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z1123,(zp true [21,22,28] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1850,(zp false [3,53,63] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.2.1.1.2.1,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(zb 62 1 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1240 84),(zp true [26,47,61] [] 0 0 (by decide)),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2098 u72 72) u102 102),(zp false [17,29,54] [] 0 0 (by decide)),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(zp true [31,38] [16] 1 0 (by decide)),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1497,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u127 127),Z1497,Z1497⟩,⟨bk109.1.2.2.1.1,(zp false [20,39,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z988,(zp true [11,26,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1632,(zp false [3,17,23] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1149,(zp true [21,31,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1884,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z1884,Z1884⟩,(zl 53 0 [52,55,49,61,21] (by decide)),(zb 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 35 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1154,(zp true [21,31,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1889,(zp false [6,29,53] [] 0 0 (by decide)),Z1889,Z1889⟩,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [11,21] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1275 u26 26),(zp true [28,31,35] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,33,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨Z565,(zp true [31,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R Z1513 u77 77),(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨bk45.2.2.1.1.1,(zp false [20,54,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u84 Z1022 84),(zp true [11,28,35] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u16 Z1639 16),(zp false [3,17,53] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1176,(zp true [22,28,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1996,(zp false [9,20,63] [] 0 0 (by decide)),Z1996,Z1996⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z345,(zp true [11,61] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R u90 Z1343 90),(R (zp true [28,61,62] [] 0 0 (by decide)) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2206,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(zp true [38,55] [32] 0 1 (by decide)),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1549,(zp false [6,20] [40] 1 0 (by decide)),Z1549,Z1549⟩,⟨Z2456,(zp false [23,30,53] [] 0 0 (by decide)),Z2456,Z2456⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z1067,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1067,Z1067⟩,⟨(R (R Z1677 u80 80) u92 92),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨bk113.2.1.1.1.2.1,(zp false [39,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 51 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1192,(zp true [22,38,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z2047 u111 111),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1369,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1369,Z1369⟩,⟨Z2242,(zp false [20,23,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1573,(zp false [20,51] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z1097,(zp true [11,41,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1784,(zp false [3,29,63] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u124 (zu 51 1 [55,59,35] (by decide)) 124),(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u8 Z1215 8),(zp true [26,31,47] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2064 8),(zp false [17,23,63] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨(R u90 Z499 90),(zp true [28,31] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1467,(zp true [35,47,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [20,29,51] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z958 u20 20),(zp true [11,22,41] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u79 Z1606 79),(zp false [39,63] [40] 1 0 (by decide)),(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨(R u70 Z1131 70),(zp true [21,26,31] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1863,(zp false [6,17,53] [] 0 0 (by decide)),Z1863,Z1863⟩,bk113.2.1.2.2.2.2,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 37 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1158,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u102 102)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,28] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1280,(zp true [28,31,47] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2155,(zp false [17,51,53] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,(zp true [41,55,61] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u84 Z1031 84),(zp true [11,28,47] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1644 16),(zp false [3,20,23] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2574,(zp false [29,53,63] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 2 (by decide)),Z35,Z35⟩,⟨Z1180,(zp true [22,31,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2020,(zp false [9,23,39] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨(R u8 Z359 8),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1353 90),(zp true [31,35,61] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(zp false [18,29,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(zp true [41,61] [32] 0 1 (by decide)),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u78 Z1553 78),(zp false [17,29] [40] 1 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2484 u80 80) u111 111),(zp false [23,33,53] [] 0 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z1072,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1072,Z1072⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,24,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2651 u20 20),(zp false [51,53,54] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 54 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1196,(zp true [22,47,61] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2051,(zp false [17,20,39] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨Z459,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),Z459,Z459⟩,⟨Z1400,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1400,Z1400⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u124 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 124)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1579,(zp false [20,63] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.1.2.2,(zp false [24,30,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z1104,(zp true [11,47,55] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,33,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(m.sepC 52 (by decide)),(zb 21 4 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 61 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1223 u20 20),(zp true [26,35,55] [] 0 0 (by decide)),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2068 8),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1475,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1475,Z1475⟩,⟨bk45.1.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u124 (zu 59 1 [63,51,43] (by decide)) 124)⟩,⟨⟨(R u84 Z967 84),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u79 Z1615 79),(zp false [3,6,33] [] 0 0 (by decide)),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨bk49.1.2.2.2.1,(zp false [29,30,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨Z1136,(zp true [21,26,47] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1875,(zp false [6,20,29] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 53 0 [52,37,21] (by decide)),(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1163,(zp true [21,47,61] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1949,(zp false [9,17,54] [] 0 0 (by decide)),Z1949,Z1949⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u102 102)⟩,⟨⟨Z300,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),Z300,Z300⟩,⟨(R u90 Z1286 90),(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2177,(zp false [18,20,23] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1534,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z1534,Z1534⟩,⟨bk109.2.1.2.2.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u84 Z1038 84),(zp true [11,31,35] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1655,(zp false [3,20,33] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.2.1.1.2.2.2,(zp false [30,39,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1184,(zp true [22,31,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2029,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2029,Z2029⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨(R u8 Z363 8),(zp true [21,47] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,33,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [47,61] [32] 0 1 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp false [18,20] [40] 1 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk49.1.1.1.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z1083,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1083,Z1083⟩,⟨Z1755,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1755,Z1755⟩,⟨(R u124 Z2659 124),(zp false [53,54,63] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 55 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1200,(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),Z1200,Z1200⟩,⟨(R u8 Z2056 8),(zp false [17,20,63] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1410 u92 92),(zp true [31,55,61] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R Z908 u26 26),(zp true [11,21,61] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1587,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1587,Z1587⟩,⟨bk113.1.2.1.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z1113,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1113,Z1113⟩,⟨Z1837,(zp false [3,39,57] [] 0 0 (by decide)),Z1837,Z1837⟩,bk49.2.1.2.2.1,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zb 61 4 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1234 84),(zp true [26,38,61] [] 0 0 (by decide)),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,(zp false [17,29,39] [] 0 0 (by decide)),Z2083,Z2083⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(zp true [31,35] [16] 1 0 (by decide)),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1490,(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨bk109.1.2.2.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) 124)⟩,⟨⟨(R u84 Z972 84),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u16 Z1628 16),(zp false [3,9,39] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,33,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩,⟨⟨(R u70 Z1141 70),(zp true [21,28,38] [] 0 0 (by decide)),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1880,(zp false [6,23,53] [] 0 0 (by decide)),Z1880,Z1880⟩,(zu 53 0 [55,61,21] (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1167,(zp true [22,26,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z1965 u6 6),(zp false [9,20,29] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R u79 Z341 79),(zp true [11,47] [32] 0 1 (by decide)),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),(zp true [28,47,61] [] 0 0 (by decide)),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2202,(zp false [18,23,29] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z1044,(zp true [11,31,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R Z1673 u92 92),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨bk113.2.1.2.1.1,(zp false [33,39,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1188,(zp true [22,35,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2041,(zp false [9,29,54] [] 0 0 (by decide)),Z2041,Z2041⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u127 127)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [22,35] [32] 0 1 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1361,(zp true [31,38,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u60 60)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [61,62] [16] 1 0 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),(zp false [20,29] [40] 1 0 (by decide)),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk49.1.1.2.2.2.2,(zp false [23,51,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z1093,(zp true [11,38,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R Z1779 u102 102),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u124 (zu 51 1 [49,55,59] (by decide)) 124),(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1205,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1205,Z1205⟩,⟨Z2060,(zp false [17,23,39] [] 0 0 (by decide)),Z2060,Z2060⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [26,55] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(zp true [11,22,31] [] 0 0 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1600,(zp false [29,53] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨(R u70 Z1124 70),(zp true [21,22,31] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1851,(zp false [3,54,63] [] 0 0 (by decide)),Z1851,Z1851⟩,bk113.2.2.1.1.1,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 62 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1242,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1242,Z1242⟩,⟨(R (R Z2099 u72 72) u102 102),(zp false [17,29,63] [] 0 0 (by decide)),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,38] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1503,(zp true [38,41,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u84 Z1016 84),(zp true [11,26,55] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u16 Z1633 16),(zp false [3,17,29] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨Z1150,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1150,Z1150⟩,⟨Z1885,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z1885,Z1885⟩,(zl 53 0 [52,55,49,37,21] (by decide)),(zb 33 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
