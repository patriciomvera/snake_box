import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s27653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 864783491727163420) (lf 123705863954577) (lf 123705863954577)) (node (lf 3557138461) (lf 950357387439915022) (lf 3557138461) (lf 3557138461)) (node (lf 778271) (lf 8707745985290935238668) (lf 778271) (lf 778271))) (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 1071972720797663268) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 801730897383931940) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 878307492533633076) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062946280693858444) (lf 113261777895476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 116012436029496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 909393)) (node (node (lf 117108257235077) (lf 113259361976336) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639461) (lf 950336496316022792) (lf 3825639461) (lf 3825639461)) (node (lf 2023641) (lf 7674611221371986198536) (lf 2023641) (lf 2023641)) (lf 16846250171))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 864790088797028380) (lf 1368227) (lf 1368227)) (node (lf 1532087) (lf 1004393986301149204) (lf 1532087) (lf 1532087)) (node (lf 827427) (lf 738671706507608084) (lf 827427) (lf 827427))) (node (node (lf 6198790635083801870468) (lf 3342691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 1062965521677123622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 8781442906086034505770) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175837705) (lf 1144024269602144328) (lf 26939175837705) (lf 26939175837705)) (node (lf 1368207) (lf 112162400469046) (lf 1368207) (lf 1368207)) (node (lf 5436448785) (lf 1044949469739245648) (lf 5436448785) (lf 5436448785)) (lf 16846332147)) (node (node (lf 10268893319) (lf 7084261376612771282968) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 116007603994632) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 954868679756480540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953452704) (lf 122606553661476) (lf 12953452704) (lf 12953452704)) (node (lf 1925283) (lf 1062940782262845478) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1062965521945559082) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8781713125362212110384) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697043081) (lf 756683904920027152) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653521) (lf 139650460008506) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229322190992) (lf 5239505895649074839560) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1117027414004498612)) (node (node (lf 88520954912905) (lf 9150395792063801491480) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136281) (lf 116009215295500) (lf 66524279136281) (lf 66524279136281)) (node (lf 680011) (lf 765699906978791436) (lf 680011) (lf 680011)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 94568603549726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 130856850292846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1062957274937262148) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1062972119417978928) (lf 130305886822541) (lf 130305886822541)) (lf 130307430383788)) (node (node (lf 7748434236364146507923) (lf 6715425569931664982032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816485367955) (lf 116561923440716) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 8707529810309797806088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131113)) (node (node (lf 837756402512576650) (lf 9371810764144247308312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3959840811) (lf 1044951121422778380) (lf 3959840811) (lf 3959840811)) (node (lf 1663131) (lf 765688906225369100) (lf 1663131) (lf 1663131)) (lf 3293461)))) (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 1008898681950502940) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423169371576303644) (lf 1004417075643023374) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1826975) (lf 8781713105571002810380) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 9150395800859894513704) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 950356289538883622) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 1098968476816965668) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 12215148598) (lf 13892706443) (lf 13892706443)) (node (lf 16040468651) (lf 139650057355316) (lf 16040468651) (lf 16040468651)) (node (lf 1712209) (lf 129756532932664) (lf 1712209) (lf 1712209)) (lf 7315726417)) (node (node (lf 954846693886673028) (lf 139647641436176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864357) (lf 950340894362599432) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663)) (lf 17114816751))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 837769590141796380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2089147) (lf 950357387842568212) (lf 2089147) (lf 2089147)) (node (lf 106994141370981130044981282) (lf 792714902036152340) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3309929) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 58827831861259) (lf 109962437656616) (lf 58827831861259) (lf 58827831861259)) (node (lf 13893214411) (lf 1098994318696153126) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425576) (lf 8707908131370195288106) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 82209907429028706310520840) (lf 13826023502) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1071953479747289230) (lf 136351656640566) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510223377) (lf 1071972723750453328) (lf 6510223377) (lf 6510223377)) (lf 66528305913909)) (node (node (lf 12282159239) (lf 6715371531134182948888) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968597014) (lf 950373879711924232) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8120901657) (lf 6493893502061884063756) (lf 8120901657) (lf 8120901657)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3326265) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1117004865827602460) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 122606956314666) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 882798996190953514) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416811) (lf 7527091331768779194412) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 1098994318964588586) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 1062963868517138488) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773257) (lf 900799095143366672) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 6493884492663606050824) (lf 696403) (lf 696403)) (lf 1117027413064843444)) (node (node (lf 972861642219094152) (lf 9150404799263056248856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 950350790235832332) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 1044923083876270092) (lf 1827037) (lf 1827037)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 102265185058846) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 950352990869733412) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 747687701855387684) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 100060054863900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577771) (lf 7084369478396991160372) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 1099000916437008432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485263)) (node (node (lf 46731190542357) (lf 9150404794865009737744) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 116562057658446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406036) (lf 936836692550746120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775554793)) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 1071979316256817164) (lf 12550824107) (lf 12550824107)) (node (lf 6510321741) (lf 8707628891700623392780) (lf 6510321741) (lf 6510321741)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 810742494416699420) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953542815) (lf 1062972117136277518) (lf 12953542815) (lf 12953542815)) (node (lf 123709622460577) (lf 7674638246268285353998) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 9150404808059149271080) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 116009617260582) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 8781713118765142343716) (lf 8121032777) (lf 8121032777))) (node (node (lf 7600770206283894702214) (lf 900827140743299136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450127) (lf 7822257256844736544822) (lf 1450127) (lf 1450127)) (node (lf 5436465225) (lf 134154579509304) (lf 5436465225) (lf 5436465225)) (lf 7315529777)) (node (node (lf 954862087250813060) (lf 837753097467166744) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 950350789967396872) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 1062924286098341896) (lf 2023623) (lf 2023623)) (lf 8523817025))) (node (node (node (lf 1409359877) (lf 3162419) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 1116992771199516700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2089119) (lf 950373880517230612) (lf 2089119) (lf 2089119)) (node (lf 1876163) (lf 9002812830075578630164) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 113260972589096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1044931877552980016) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 15033720928) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477609) (lf 7822284280641524072506) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573321) (lf 1062977070374420584) (lf 123709085573321) (lf 123709085573321)) (lf 13724918087123332661300)) (node (node (lf 48932092846101) (lf 9150341748868272947224) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 1062965519663857672) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 6124985642184786214924) (lf 14564368537) (lf 14564368537)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3244349) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 1117009263874179100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 14161281080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1098971778305130538) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 102266124582956) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 122607358115888) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 9003074085033454960744) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638247921714299016) (lf 7600815242275805528080) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 32439284441139) (lf 139650862661696) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990867) (lf 8781280757807751200776) (lf 1990867) (lf 1990867)) (lf 16712130803)) (node (node (lf 2080612379) (lf 9150422813661565763608) (lf 2080612379) (lf 2080612379)) (node (lf 66524816023593) (lf 950356287794053132) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810587) (lf 6272631652368769122316) (lf 1810587) (lf 1810587)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 112160789856286) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 950357388916310052) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 765702100364902436) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 1335324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 950373882530496562) (lf 44535523139655) (lf 44535523139655)) (lf 17114718415)) (node (node (lf 83417800140907063963435012) (lf 102264245534736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061901273685835922) (lf 123159530176596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 738665109437841416) (lf 729111) (lf 729111)) (lf 1121531563521933528)) (node (node (lf 1288081172555022350) (lf 136349643374616) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362559541) (lf 116009215311886) (lf 4362559541) (lf 4362559541)) (node (lf 6241755165) (lf 7674638245168773726220) (lf 6241755165) (lf 6241755165)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 1116987273641295900) (lf 319523) (lf 319523)) (node (lf 17114341559) (lf 116009215361044) (lf 17114341559) (lf 17114341559)) (node (lf 1013431976714698912) (lf 1062937482922655764) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 950373881725190182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 7231916403891613597738) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040419495) (lf 9371783759039157452854) (lf 16040419495) (lf 16040419495)) (node (lf 5436465169) (lf 1062965523690389572) (lf 5436465169) (lf 5436465169)) (lf 663601)) (node (node (lf 3691175955) (lf 1116976278524887064) (lf 3691175955) (lf 3691175955)) (node (lf 99517749035156) (lf 950356287525617672) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981)) (lf 991329))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 12482723868) (lf 125906229469349) (lf 125906229469349)) (node (lf 532537) (lf 1062972117538930708) (lf 532537) (lf 532537)) (node (lf 1892547) (lf 801730904363253796) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 15772000427) (lf 136350717116456) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 950373881993625642) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 8707746005082144538672) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 113262180548666) (lf 11879686313) (lf 11879686313)) (node (lf 114912724066449) (lf 1071986467847127148) (lf 114912724066449) (lf 114912724066449)) (lf 136905641205941)) (node (node (lf 10330573028832560988168) (lf 8264916047727113371672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 1098994316682887176) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 8559955859918876213260) (lf 16711885001) (lf 16711885001)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 17046683676) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 122609506451536) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 107762877497400) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315267629) (lf 9150503889449974857772) (lf 7315267629) (lf 7315267629)) (node (lf 130306960662733) (lf 1004417077924724784) (lf 130306960662733) (lf 130306960662733)) (lf 130307833233580)) (node (node (lf 10403094675) (lf 9371702673355143708688) (lf 10403094675) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 123158724870216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 6493920521460625080328) (lf 51132995510293) (lf 51132995510293)) (lf 17114783975)) (node (node (lf 10671579275) (lf 7600923333064909127704) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481776877608) (lf 122604942196748) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (lf 3178773))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 139648580960286) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1044951123033391140) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8781415881189735350308) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 13087522846) (lf 17043571204103) (lf 17043571204103)) (node (lf 792728653582860428) (lf 105565196386356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929432590) (lf 1071972721737187378) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449976913)) (node (node (lf 99516071190675) (lf 9150485859658302554128) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 139653010145376) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 747672308692598792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755)) (node (node (lf 8191075032088930599054) (lf 10603446300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3959791645) (lf 1004393985898496014) (lf 3959791645) (lf 3959791645)) (node (lf 1826911) (lf 9002803818478277361676) (lf 1826911) (lf 1826911)) (lf 3359007))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 900812289282998300) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658630516849915559964) (lf 116008006647822) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1843423) (lf 8781587004781436207116) (lf 1843423) (lf 1843423))) (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 6862999535715749363752) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1071979317867429924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 9002812838871671652388) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (node (lf 11879669927) (lf 116560312827956) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125297806) (lf 122609505796152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 909361)) (node (node (lf 117110136316053) (lf 116557896908816) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639445) (lf 1004379691844468744) (lf 3825639445) (lf 3825639445)) (node (lf 1777815) (lf 8560054936911655288840) (lf 1777815) (lf 1777815)) (lf 1144052310303654074))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 954862082686615580) (lf 1400995) (lf 1400995)) (node (lf 12550856863) (lf 950352989795991572) (lf 12550856863) (lf 12550856863)) (node (lf 876647) (lf 9002749779680795328532) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 9371810772940340330536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663051) (lf 1062972118746890278) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 9002803834970951778346) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 13691543628) (lf 44531361882121) (lf 44531361882121)) (node (lf 1958055) (lf 113261912113206) (lf 1958055) (lf 1958055)) (node (lf 6510223433) (lf 1044951125986181200) (lf 6510223433) (lf 6510223433)) (lf 16443662515)) (node (node (lf 12282175639) (lf 7379409281792660979736) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 122604673761288) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 8781713103371979554824) (lf 6510288921) (lf 6510288921)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3227961) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 12885426204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 116009618112550) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 792727003643379754) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 59929625468941) (lf 1062972119015325738) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 9003074054247129382960) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773261) (lf 774698303697944592) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460881) (lf 109964048269376) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 5460866824533992112136) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1117027414004367540)) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953542185) (lf 122606285062156) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 792721504743063564) (lf 679963) (lf 679963)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 98966650126366) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 134154579869812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1062977066146562152) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315234829) (lf 123156845821996) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 1071972721602969648) (lf 130306960629901) (lf 130306960629901)) (lf 1957999)) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 123158993305676) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 8781316786604770230280) (lf 134704470204565) (lf 134704470204565)) (lf 8121131065)) (node (node (lf 1946378261) (lf 9150485864056349065240) (lf 1946378261) (lf 1946378261)) (node (lf 3959775259) (lf 1044957718492545036) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956932425629850) (lf 7231889365801174908940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326229)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 1116985074618007580) (lf 123708011454609) (lf 123708011454609)) (node (lf 1423172670111186972) (lf 1044951121556996110) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1843297) (lf 9003074034455920082956) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 98967321215016) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 1004399485067329574) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 13087719478) (lf 10671480967) (lf 10671480967)) (node (lf 1450151) (lf 7084387493895012302902) (lf 1450151) (lf 1450151)) (node (lf 44535523156041) (lf 129757338239032) (lf 44535523156041) (lf 44535523156041)) (lf 7315726385)) (node (node (lf 954862087250813074) (lf 756688302966538264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3557072917) (lf 116009215262728) (lf 3557072917) (lf 3557072917)) (node (lf 1827015) (lf 7674647250169005228040) (lf 1827015) (lf 1827015)) (lf 1148555360443678942))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 918834384642424860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114292383) (lf 116008409301012) (lf 17114292383) (lf 17114292383)) (node (lf 1892581) (lf 8560081965106489327636) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 10994520700901422022666) (lf 9371846801737359360040) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772262603) (lf 1099000915765919782) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 9003074050948594499626) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389090457605750796) (lf 14228676692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 139650191573046) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1071979320820219984) (lf 114912858317001) (lf 114912858317001)) (lf 13724918087124272316468)) (node (node (lf 6715326495144419672198) (lf 6862945483724127797272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 936823495659749384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 7674485122781442850828) (lf 15101272277) (lf 15101272277)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 10846928731713944436742) (lf 13690830876) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1613893) (lf 116010289201200) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 936842191719497770) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251173) (lf 9150404810258172526636) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 950357389721616432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1062977062656868408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817673) (lf 9663905808) (lf 114909770817673) (lf 114909770817673)) (node (lf 106114751733905) (lf 116561118134336) (lf 106114751733905) (lf 106114751733905)) (node (lf 679955) (lf 7674476113383164837896) (lf 679955) (lf 679955)) (lf 2023543)) (node (node (lf 972865490711134344) (lf 100065759117336) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524279119913) (lf 1004393985764278284) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 1062937482385784844) (lf 1810643) (lf 1810643)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3539273) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7379562407478526738462) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 1004396186398179364) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901))) (node (node (lf 918813498284261508) (lf 107214597963804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 116010422566962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718443)) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273753084066) (lf 123159127523406) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9002984002601856041108) (lf 1062937482117349384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933528)) (node (node (lf 10551960965571011592206) (lf 113259898847256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12550758555) (lf 1098994316951322636) (lf 12550758555) (lf 12550758555)) (node (lf 6510321693) (lf 8781415867995595816972) (lf 6510321693) (lf 6510321693)) (lf 3473689)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 819749693805658140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114341563) (lf 1071972719321268238) (lf 17114341563) (lf 17114341563)) (node (lf 1013431976714764496) (lf 765699907515662356) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 122606687027238) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032745) (lf 1044926379994841126) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187857) (lf 918841539252813888) (lf 1187857) (lf 1187857)) (node (lf 1958065) (lf 8264979114614571089974) (lf 1958065) (lf 1958065)) (node (lf 44535523123217) (lf 134155384815672) (lf 44535523123217) (lf 44535523123217)) (lf 860241)) (node (node (lf 1237015) (lf 864774695634042904) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 1004393985495842824) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 1071931485487300616) (lf 1630359) (lf 1630359)) (lf 1040481))) (node (node (node (lf 2483101701) (lf 3195187) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 12214255644) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019870952112286) (lf 1044951121959649300) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1876131) (lf 1098959680723943444) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 9150539916047970631720) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 116009885696042) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1062946276330897456) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992845) (lf 15033172035) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288670225) (lf 105565599039546) (lf 3288670225) (lf 3288670225)) (node (lf 114912858284177) (lf 1071984268823871592) (lf 114912858284177) (lf 114912858284177)) (lf 136905641320661)) (node (node (lf 10330428896601853558792) (lf 92369177608216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 1062972116733624328) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272265) (lf 6272559594774731063308) (lf 15101272265) (lf 15101272265)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 14227767324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 14966587448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1062946279820984368) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 105564659515436) (lf 3288703013) (lf 3288703013)) (node (lf 130305886871749) (lf 950367285326413872) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 9003083092232709718120) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 8264898028930557345808) (lf 3422724115) (lf 3422724115)) (node (lf 32439284424723) (lf 7600977402648716738632) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (lf 17114800375)) (node (node (lf 3959660571) (lf 102264782405656) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 1004399483322499084) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827019) (lf 6493992581253686394892) (lf 1827019) (lf 1827019)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 116558836432926) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 116009483042852) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 7674611236765148987428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401540) (lf 1597468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 7527136372163099492404) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1044951123972915250) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 83418980840614172431630340) (lf 7379562399781945344016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 7674584199774221926408) (lf 680007) (lf 680007)) (lf 136905708339416)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (node (lf 4362559533) (lf 122606285078542) (lf 4362559533) (lf 4362559533)) (node (lf 15101305045) (lf 8560081960708442816524) (lf 15101305045) (lf 15101305045)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 11543085084) (lf 352291) (lf 352291)) (node (lf 1581215) (lf 122606285127700) (lf 1581215) (lf 1581215)) (node (lf 1013431976446263456) (lf 1071944682177413140) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 9371783751342576058408) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 1004417077253636134) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 7674638261661448142890) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854089) (lf 954873085252239432) (lf 26939175854089) (lf 26939175854089)) (node (lf 1400975) (lf 9150449851752004452406) (lf 1400975) (lf 1400975)) (node (lf 5436448841) (lf 1062972120760156228) (lf 5436448841) (lf 5436448841)) (lf 1990771)) (node (node (lf 3691241495) (lf 10200776728) (lf 3691241495) (lf 3691241495)) (node (lf 134152566751396) (lf 1004399483054063624) (lf 134152566751396) (lf 134152566751396)) (node (lf 5973385289) (lf 8707800026287440527368) (lf 5973385289) (lf 5973385289)) (lf 991297))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 900825483422728220) (lf 99517413499013) (lf 99517413499013)) (node (lf 532529) (lf 1071972719723921428) (lf 532529) (lf 532529)) (node (lf 1892515) (lf 1062939682751217700) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 9372062974519473537064) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 1004417077522071594) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8707908134668730171440) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 17047249022) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460909) (lf 116560715481146) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 1071986468652433516) (lf 123709085556881) (lf 123709085556881)) (lf 136905641074869)) (node (node (lf 10330573028832560971784) (lf 94568200896536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023607) (lf 1004380791624548364) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 8707529812508821061644) (lf 14564270233) (lf 14564270233)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 7379454321087469649950) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 127557510103144) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 127554087092280) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 89619861569552) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 112161729380396) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 1044951123838697520) (lf 130306155323533) (lf 130306155323533)) (lf 1067481769849749676)) (node (node (lf 12013707411) (lf 6641602564839673528336) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 136352864600136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (lf 17114783927)) (node (node (lf 12550660251) (lf 7822284261949826400280) (lf 12550660251) (lf 12550660251)) (node (lf 94300641436780481776779288) (lf 950367282910494732) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (lf 3195157))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 6862963506918730334248) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 1044957720103157796) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7674638258362913259556) (lf 16040927463) (lf 16040927463))) (node (node (lf 43431850270727) (lf 878307491728326696) (lf 43431850270727) (lf 43431850270727)) (node (lf 1062946280693907620) (lf 9150485879449511854132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967695) (lf 1071979318806954034) (lf 131405666967695) (lf 131405666967695)) (lf 7449976881)) (node (node (lf 117108257235091) (lf 109960827043856) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187621) (lf 139654620758136) (lf 3557187621) (lf 3557187621)) (node (lf 1777875) (lf 7674593206973476683784) (lf 1777875) (lf 1777875)) (lf 17114816747)) (node (node (lf 106113677910169) (lf 810740295393411100) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362510381) (lf 950352989393338382) (lf 4362510381) (lf 4362510381)) (node (lf 794719) (lf 1044912086343680012) (lf 794719) (lf 794719)) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 918826688060915740) (lf 106113677861009) (lf 106113677861009)) (node (lf 1423172670513905708) (lf 122605076414478) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1827023) (lf 8707908114877520871436) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 7084360464600666636328) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 950352991003951142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1044925280483213348) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 13087703092) (lf 10671480971) (lf 10671480971)) (node (lf 1450155) (lf 123157382692916) (lf 1450155) (lf 1450155)) (node (lf 8781650092566125265038) (lf 127557509644344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449747505)) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852204085) (lf 950337595827666952) (lf 7852204085) (lf 7852204085)) (node (lf 1728711) (lf 8707628889501600137224) (lf 1728711) (lf 1728711)) (lf 2089087))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1116991671687872540) (lf 1466531) (lf 1466531)) (node (lf 17114292407) (lf 950356288330924052) (lf 17114292407) (lf 17114292407)) (node (lf 942183) (lf 6494019607249497178132) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 7600959370658021179432) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302231115) (lf 1071972720931880998) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 1062942977796014122) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44533509398541) (lf 13691805772) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040386703) (lf 116560447045686) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 1062965524495695952) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138)) (node (node (lf 12282159251) (lf 86871619387416) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508531) (lf 950367282642059272) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901705) (lf 720654015100207116) (lf 8120901705) (lf 8120901705)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 13422362652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 122606687879206) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 801734202898137130) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703019) (lf 6863008545114027376684) (lf 3288703019) (lf 3288703019)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1098976173398360114) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817677) (lf 810727101253779472) (lf 114909770817677) (lf 114909770817677)) (node (lf 106114751766697) (lf 112163071557696) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229187940496) (lf 720652915320127496) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9150688575524852891828)) (node (node (lf 7969714099905612644488) (lf 6863008534118911098904) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542169) (lf 950349690724188172) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 87970325921804) (lf 614427) (lf 614427)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 100066161770526) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 950350791846445092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1099005863165591656) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1071979318672736304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735147)) (node (node (lf 46731190509587) (lf 98965710602256) (lf 46731190509587) (lf 46731190509587)) (node (lf 133602810945683) (lf 136353133035596) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002018649834406084) (lf 765699906710355976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306077753)) (node (node (lf 1946329101) (lf 109961363914776) (lf 1946329101) (lf 1946329101)) (node (lf 8254873643) (lf 1062965519932293132) (lf 8254873643) (lf 8254873643)) (node (lf 1810525) (lf 7674611223571009454092) (lf 1810525) (lf 1810525)) (lf 3375385)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 11274616860) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953542839) (lf 1044957718626762766) (lf 12953542839) (lf 12953542839)) (node (lf 12986944728738600517712) (lf 792721504877281294) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 6863008542915004121128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035269) (lf 950357389050527782) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 8707908128071660404772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879637135) (lf 7379535399074901999670) (lf 11879637135) (lf 11879637135)) (node (lf 5436465229) (lf 130856044576824) (lf 5436465229) (lf 5436465229)) (lf 893009)) (node (node (lf 7822230218758660702340) (lf 774702701744455704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7852171301) (lf 122606285029384) (lf 7852171301) (lf 7852171301)) (node (lf 2023647) (lf 936823494652919816) (lf 2023647) (lf 2023647)) (lf 1040505))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 954863182198259740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1499295) (lf 122605479067668) (lf 1499295) (lf 1499295)) (node (lf 1925349) (lf 8707655917696434176020) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380184383522) (lf 112161460944936) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13758980235) (lf 950356289807319082) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 801737494453698608) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389090457605750792) (lf 1144030866671910996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 7527136375461634375738) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 1098994321514725456) (lf 123709085573325) (lf 123709085573325)) (lf 112434528969722038816768052)) (node (node (lf 1253401) (lf 7084306412609045069848) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 1004417075240370184) (lf 12282388647) (lf 12282388647)) (node (lf 14564368585) (lf 8707502790911056789516) (lf 14564368585) (lf 14564368585)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764834) (lf 1144026463994478620) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 46734412161093) (lf 122607358967856) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1044928582776586282) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020251149) (lf 100067101294636) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114897932) (lf 1004400585250062384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8781713136357328388164) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446778294416) (lf 123158187999296) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 972865490711117960) (lf 7084387477402337886232) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524279119897) (lf 950352989259120652) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810635) (lf 1098966279404814348) (lf 1810635) (lf 1810635)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 7600923336363444011038) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899528711) (lf 950356289404665892) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 8707610890496253411364) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 107215269134364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 122607492333618) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439)) (node (node (lf 46731190509573) (lf 7084387473004291375120) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 136353267253326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437736)) (node (node (lf 1288081172555055126) (lf 116558433779736) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 16845856939) (lf 1099000914021089292) (lf 16845856939) (lf 16845856939)) (node (lf 6241820749) (lf 9002776796880513089548) (lf 6241820749) (lf 6241820749)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 837764092583575580) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1581239) (lf 1071979316391034894) (lf 1581239) (lf 1581239)) (node (lf 8302034753247350751392) (lf 87970862792724) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 7084387486198430908456) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 950367284655325222) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 1062940778772758566) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 954870336271843392) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040468623) (lf 9150422830154240180278) (lf 16040468623) (lf 16040468623)) (node (lf 6510223439) (lf 950373883738456132) (lf 6510223439) (lf 6510223439)) (lf 860209)) (node (node (lf 2080579607) (lf 918817891967795224) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573461) (lf 950352988990685192) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 7674728314962298044424) (lf 2023575) (lf 2023575)) (lf 1040449))) (node (node (node (lf 4630585349) (lf 3227955) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 1144014369366392860) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 1044957719029415956) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8781713109969049321492) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 12550774955) (lf 116559507521576) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 122606955462698) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 1098975073886732336) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 109963645616186) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573265) (lf 1071984269629177960) (lf 123709085573265) (lf 123709085573265)) (lf 136905641320629)) (node (node (lf 10330573011789929414664) (lf 9371702677753190219800) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136309) (lf 1071972718918615048) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 6493920523659648335884) (lf 16711950553) (lf 16711950553)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3326269) (lf 13221798021) (lf 13221798021)) (node (lf 12282306727) (lf 15033171996) (lf 12282306727) (lf 12282306727)) (node (lf 117111747322053) (lf 116011631378500) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 1062947379332612146) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1004410480854859824) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 9003083094431732973676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82814444134824463330082835) (lf 9150341744470226436112) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92484965266054652776169490) (lf 8265060189303468556360) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 6493893499862860808200) (lf 1744981) (lf 1744981)) (lf 16712130791)) (node (node (lf 3959676955) (lf 7379562404179991855128) (lf 3959676955) (lf 3959676955)) (node (lf 66524279021593) (lf 950357387305697292) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056415) (lf 738667308461096972) (lf 2056415) (lf 2056415)) (lf 3391763))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 123155906297886) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 122606552809508) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 8560054952304818077732) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 7822284277342989189172) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 1044957721042681906) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976937)) (node (node (lf 83418980840616371454885892) (lf 7527136352371890192400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639475) (lf 139652204838996) (lf 3825639475) (lf 3825639475)) (node (lf 974919) (lf 8560027915313891016712) (lf 974919) (lf 974919)) (lf 136905574121688)) (node (node (lf 10805829783) (lf 864777994168942620) (lf 10805829783) (lf 10805829783)) (node (lf 4362559517) (lf 950349690858405902) (lf 4362559517) (lf 4362559517)) (node (lf 15101305037) (lf 8707655913298387664908) (lf 15101305037) (lf 15101305037)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 819754091852234780) (lf 417827) (lf 417827)) (node (lf 2089153) (lf 950349691261059092) (lf 2089153) (lf 2089153)) (node (lf 843877) (lf 1098966279941685268) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 792726454291169416) (lf 8265006128515753967656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262138234951729288) (lf 1044951123167608870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 8560081977201117233194) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898505) (lf 13423108168) (lf 44531361898505) (lf 44531361898505)) (node (lf 1958059) (lf 105565330604086) (lf 1958059) (lf 1958059)) (node (lf 44535388905489) (lf 1071972722945146948) (lf 44535388905489) (lf 44535388905489)) (lf 7852679219)) (node (node (lf 10268893331) (lf 1143997876691763224) (lf 10268893331) (lf 10268893331)) (node (lf 134152566751380) (lf 950357387037261832) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901717) (lf 8781587002582412951560) (lf 8120901717) (lf 8120901717)) (lf 8120967233))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 918839882200645660) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 1098994317488193556) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1098968479770247204) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 139649252048936) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 1044951123436044330) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8781695110963702595632) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 9150269686876188377104) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686289) (lf 123157785346106) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1099008065611399276) (lf 123709085524113) (lf 123709085524113)) (lf 134705544077493)) (node (node (lf 88520954929301) (lf 6715425574329711493144) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772715033) (lf 950340894631034892) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 738678309214519308) (lf 16711884953) (lf 16711884953)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 15503646887) (lf 92369580261406) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 129756533358700) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 129753110380600) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 107212047613968) (lf 112709673787531) (lf 112709673787531)) (node (lf 3020201997) (lf 113261241024556) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 1044957720908464176) (lf 130306960629957) (lf 130306960629957)) (lf 130307833036972)) (node (node (lf 10403111059) (lf 7527046280379342618640) (lf 10403111059) (lf 10403111059)) (node (lf 102816619602099) (lf 139651399532616) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372063017957968363702)) (node (node (lf 12550627475) (lf 9150449835259330035736) (lf 12550627475) (lf 12550627475)) (node (lf 94300641436780481642561560) (lf 1004410478438940684) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1728667) (lf 8781388846397831544844) (lf 1728667) (lf 1728667)) (lf 3227925))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 7084324435803647606824) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 1062965521542905892) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 8560081973902582349860) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 1144021519011135528) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 109963242962996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405532684431) (lf 116011630624824) (lf 131405532684431) (lf 131405532684431)) (lf 909417)) (node (node (lf 117110136283283) (lf 9371846788543219826704) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 122607358337072) (lf 3557187605) (lf 3557187605)) (node (lf 1827033) (lf 8560036922513145774088) (lf 1827033) (lf 1827033)) (lf 17114816699)) (node (node (lf 123705863954585) (lf 819747494782369820) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362510365) (lf 950356287928270862) (lf 4362510365) (lf 4362510365)) (node (lf 778319) (lf 1062926485121597452) (lf 778319) (lf 778319)) (lf 3440927))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 954855485616750620) (lf 123705863905425) (lf 123705863905425)) (node (lf 1423172670513905692) (lf 950367283044712462) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2089183) (lf 9003056020057410568204) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 7379508369780556333096) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 1004396186532397094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1062939679261130788) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 878307492667850806) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879669903) (lf 136351522422836) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 127558314950712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 893033)) (node (node (lf 810731505810817156) (lf 136349106503696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1004380791356112904) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023635) (lf 792708304966385672) (lf 2023635) (lf 2023635)) (lf 14093884496544902529118))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 12080021532) (lf 1351717) (lf 1351717)) (node (lf 1532063) (lf 1004399483859370004) (lf 1532063) (lf 1532063)) (node (lf 942187) (lf 6567833605142233874452) (lf 942187) (lf 942187))) (node (node (lf 7379454317793767399558) (lf 3260777) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 9150485872852442087464) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1071979318001647654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 8707800044979138199594) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398537) (lf 13825761358) (lf 44533509398537) (lf 44533509398537)) (node (lf 1958031) (lf 123157516910646) (lf 1958031) (lf 1958031)) (node (lf 5436416017) (lf 1062972121565462608) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 12282224791) (lf 6641584554839210524696) (lf 12282224791) (lf 12282224791)) (node (lf 11437512781245968695318) (lf 936823494854443016) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 5973286937) (lf 6051171644292049518604) (lf 5973286937) (lf 5973286937)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3309881) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1008918473160097820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 116009886548010) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 93469226237994) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 1071979318270083114) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 1044949469739221048) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559501) (lf 837748699420655632) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 113262583201856) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (lf 1103514964915290292)) (node (node (lf 972865490711134356) (lf 7084369463003828371480) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524816023605) (lf 1004392886252634124) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 882793497290637324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 7084387480700872769566) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 1004393987374891044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 6272640672762163413028) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 107213658325020) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1098994319367241776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735119)) (node (node (lf 29139004497941) (lf 9371756716550672252944) (lf 29139004497941) (lf 29139004497941)) (node (lf 133603213631667) (lf 139651667968076) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 792721504474628104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121032761)) (node (node (lf 10478164980977407000588) (lf 9371846792941266337816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 1071972719187050508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 8560054939110678544396) (lf 6510321749) (lf 6510321749)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 1144006672784883740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1581243) (lf 1062965520066510862) (lf 1581243) (lf 1581243)) (node (lf 123709890896033) (lf 8707601871202370748430) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824421) (lf 7084369471799921393704) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 1004400584578973734) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 13087752250) (lf 13892837519) (lf 13892837519)) (node (lf 16040468647) (lf 7527109351664846848054) (lf 16040468647) (lf 16040468647)) (node (lf 44535523155985) (lf 130856849883192) (lf 44535523155985) (lf 44535523155985)) (lf 892977)) (node (node (lf 954862087049461892) (lf 810731499300290584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171285) (lf 1004392885984198664) (lf 7852171285) (lf 7852171285)) (node (lf 1826967) (lf 1044909887320424456) (lf 1826967) (lf 1826967)) (lf 8523817057))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 1008906378532012060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089143) (lf 950367283447365652) (lf 2089143) (lf 2089143)) (node (lf 1990885) (lf 801722101290909716) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 8265069178910537269288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 1004399485335765034) (lf 13893197963) (lf 13893197963)) (node (lf 1117020815994978472) (lf 936845484885475376) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10035389090457605734408) (lf 15033172003) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416572945) (lf 7600923351756606799930) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858316945) (lf 1062977069569114216) (lf 114912858316945) (lf 114912858316945)) (lf 13724904574675183108148)) (node (node (lf 31337759285257) (lf 7822176175558769311768) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 1044957718224109576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 720657313635139596) (lf 16711885013) (lf 16711885013)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3195197) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 13825064988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 116010423418930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1062942981286101034) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234859) (lf 7084387488397454164012) (lf 7315234859) (lf 7315234859)) (node (lf 130306155323595) (lf 116010288349232) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 8781713156148537688168) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844690577) (lf 7379454313390888255504) (lf 114910844690577) (lf 114910844690577)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8707493781512778776584) (lf 1728707) (lf 1728707)) (lf 8523800631)) (node (node (lf 1269787) (lf 7379535382582227583000) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 1004396184787566604) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 6125057699778824273932) (lf 2056413) (lf 2056413)) (lf 3440913))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 105563719991326) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 1004399484933111844) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 6494019616045590200356) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 109964249595932) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 7084387492795500675124) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 950367285460631602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911055)) (node (node (lf 46732801187861) (lf 7527109330774125920272) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061900174174208146) (lf 139651802185806) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 6272631650169745866760) (lf 729159) (lf 729159)) (lf 136905708437720)) (node (node (lf 1288081172555055118) (lf 123155503644696) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1126002723126591642) (lf 950340894765252622) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 7231916387398939181068) (lf 6241820701) (lf 6241820701)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 918828887084204060) (lf 303139) (lf 303139)) (node (lf 12953510047) (lf 1098994317085540366) (lf 12953510047) (lf 12953510047)) (node (lf 1013431976714764448) (lf 1044923084413141012) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 8264979106917989695528) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1004410480183771174) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 8707908129171172032550) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 1400999) (lf 102266795671606) (lf 1400999) (lf 1400999)) (node (lf 53331750412305) (lf 1044951125180874820) (lf 53331750412305) (lf 53331750412305)) (lf 7047094321)) (node (node (lf 3691192343) (lf 954846689523630104) (lf 3691192343) (lf 3691192343)) (node (lf 134702322458773) (lf 1004396184519131144) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 8560172030501967134728) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523620417))) (node (node (node (lf 1409392645) (lf 3277107) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 864793387331960860) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362543153) (lf 1062965520469164052) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 765702107344224292) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 123156577386536) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 950367284923760682) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 8560172052492199690288) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 16644595832) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132547092496) (lf 112162668904506) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556937) (lf 1099005866588143720) (lf 123709085556937) (lf 123709085556937)) (lf 136905641205973)) (node (node (lf 10330573028832560988180) (lf 7822194189957278826520) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558569) (lf 1071979315988381704) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 7231790286609372577804) (lf 15101272217) (lf 15101272217)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 16643981340) (lf 11342766215) (lf 11342766215)) (node (lf 112713432342661) (lf 116012436684880) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1098976176351641650) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702989) (lf 7822338316140471222316) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 950373882396278832) (lf 114912724033677) (lf 114912724033677)) (lf 130307833233612)) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 116561655005256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972254741) (lf 7674485120582419595272) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743)) (node (node (lf 3959644179) (lf 7527136356769936703512) (lf 3959644179) (lf 3959644179)) (node (lf 94298575369917379513745432) (lf 116007872430092) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826971) (lf 7674584201973245181964) (lf 1826971) (lf 1826971)) (lf 3424531))) (node (node (node (lf 1122313) (lf 3440975) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 1004410480049553444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 8707628904894762926116) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 10940039198) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739076749) (lf 9150449850652492824628) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1062965522482430002) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 909421)) (node (node (lf 83418980840616371656237060) (lf 105562780467216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 136354475212896) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 8707601867903835865096) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 10805829775) (lf 900806791724777500) (lf 10805829775) (lf 10805829775)) (node (lf 3959857181) (lf 1004392886386851854) (lf 3959857181) (lf 3959857181)) (node (lf 14832804045) (lf 8781442889593360089100) (lf 14832804045) (lf 14832804045)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 837768490630152220) (lf 1351843) (lf 1351843)) (node (lf 17114341535) (lf 950350790772703252) (lf 17114341535) (lf 17114341535)) (node (lf 876645) (lf 6567779561946705330196) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915957412) (lf 9150449844055423057960) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443769480) (lf 1044957720237375526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 8707655929791062081578) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398543) (lf 13423370312) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040419471) (lf 109963377180726) (lf 16040419471) (lf 16040419471)) (node (lf 6510223437) (lf 1098994320709419076) (lf 6510223437) (lf 6510223437)) (lf 8255332403)) (node (node (lf 10671562903) (lf 6198817661073102192664) (lf 10671562903) (lf 10671562903)) (node (lf 134152566636692) (lf 1004400582565707784) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973385241) (lf 9002947931467330224136) (lf 5973385241) (lf 5973385241)) (lf 794689))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 927847081589604380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953460897) (lf 116009483894820) (lf 12953460897) (lf 12953460897)) (node (lf 1925315) (lf 765703206855852070) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3228021) (lf 10403045515) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 7084360466799689891884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1044957720505810986) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 9003056039848619868208) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 83572547584016) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460905) (lf 136351925076026) (lf 12953460905) (lf 12953460905)) (node (lf 941365585509941392) (lf 1099008066416705644) (lf 941365585509941392) (lf 941365585509941392)) (lf 1117027414004498644)) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136297) (lf 1004384090159480844) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 747685508469276684) (lf 761931) (lf 761931)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 8264916051025648255006) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 130856044986478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 134151156957240) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 878307490117713936) (lf 112711552835723) (lf 112711552835723)) (node (lf 7315234853) (lf 8265096202707324796972) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 1062965522348212272) (lf 121509793800333) (lf 121509793800333)) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 113263388508236) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 8559955857719852957704) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 12550627467) (lf 105563317338136) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 950373879980359692) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 6494019602851450667020) (lf 2056395) (lf 2056395)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 7527046293573482151976) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1062972118612672548) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8707655926492527198244) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 13087637548) (lf 9731956875) (lf 9731956875)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 122608700391480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449944113)) (node (node (lf 99516071190661) (lf 112159850332176) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171315) (lf 116010288668720) (lf 7852171315) (lf 7852171315)) (node (lf 1777863) (lf 8707610875103090622472) (lf 1777863) (lf 1777863)) (lf 16846315707)) (node (node (lf 106113677910161) (lf 837761893560287260) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362444829) (lf 1004399483456716814) (lf 4362444829) (lf 4362444829)) (node (lf 1040479) (lf 1098955282677432332) (lf 1040479) (lf 1040479)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p27653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c6cc82990cca3c8c1218d95005a01342ad87c88987222c3e044079b1a1d9432683e31aba09d433b884f0d2e11e4457873111821eac43088bf0f5221442618d8b080e2b2256cc44500aa19c42314ac982ea3c1c33586db0d721bf46ce440787c6357425984071b2a110c01f8452880f05d41f18d5d043e19c43838d9b080e18f436c48af8aaa156c6ca88a7888a01543388464909f05d46c687650c9a130c6c583e31aba087c45287a5109e22bc45e87310e5615542ad86270e36365422280550ce2119c25984071b361b4416783051b01101e1d084e11a960794769840708160f7c16683711b02008435f82be8fc335ec1f18d5d1b1a1f8413182991b3219343b28677159215542ad8d95088a0154338846508f21a5c45387ab108a3b4c1ec4ac99af61f8414c8d990cee36343b2826304322b6432688bb0e611f861f18d5d02ea36347918d950cb2156c5648d990eca2e9c39847ad8f5a1f825d3c2750cee086445d8ad98f4620441264ac987c635740ba8f231b2a156c01f821f0cca090c02687c99a9607943e44a7f9176222e465881e8f9319642218d8d1da61d8c39888bf11821ea43d5885110c2102c22982e3059a12cc6cd8d810e5b1afc36d44c384320f8c6ae81751b1a054c38e83a306b220c43d188bb09863c8c6ca86590ab61d8c39644c39b1a0e8c10c871d07c635740a9835910661e9440982630532366433b824c87c705d410f805107c6366c3358243048e0a641b98391072e36646c58d9f0c9a130a1f1c05102ea363410f83e306e60e441cb8d8b1b3e1c7432984c3048619946cc87650e5622ec3d18811106212843dac30b1af513a610e800900b20d641d082608943087413a83a30941130e38e821d0f6a36321f1c3e31a9601440ba8d8d043e091c11f86490cca19bc1478d991b3e35ec2618d81070a367c3b2826309d203a40a18d6889d319dc01080b71aae3c3c40887a31176063c2aa8730898705d410f8051047e0f8c6a583411e010f8e26182e307c5130e2618d8100a205d46c6837307220e5c6c58d9f05c6087438e865309d23c8c3dac263051e0a646bd8d9907461d9439588bb0f46204441884a1894213be004835889d3367c6c580c70d9a05d46c6821f1b2a0f9426084e904860a3c14c8d7b1b320e8c3b28ac915b21d5c1d785830ee113a60ba8d8d0cca08e46cc8a7f04ea0c0c6bd44c3815e0b4479483e380a205d46c6821f048e19bc1f18d9e87cb13bc2e684e887c70e145614175843e0bcc17882e51b36352c6c08f271e2636543388175067209120d8c8b30da105d67898d950ce20bcc6cd82f11a960b946c08f27015e1ad416083731e5235740ba8d8b0726367c3298d9f1b1a357401b81e5015e1ad410d82c117562e9c5d48f2f0f46207c15883e507c606c436880d7116612e644887c88363079422284b3098612e423184670b8e16b444585690f6a17cc44981b112960d2421c8a428363295408981b11336070c77d843f03ea084a0d8c1b10c193cbe01b81e5088a1f043ec884d1176035c20584b308ce15540bb83d30e6105d601b81e5088a02bc10d83e102a60ac440f87a30f821f6406b8175096615542334f2986e61ad410d8391072e36346c58d9f07c2194c38e82b1103e208c3d187a9109a22ec41a84050e560eec1ab4f1385e2352c1728d81015e0bcc6cd86b504360b0432a84c11e263cb46c583e105623ca440f4f2d8076110c1c883931aba367c0f2855b01ae114c795c7c510bf231c42f4f1385e2352c01d82f31b36130432a844305ca360479380af0d6a086c160821f06720914317866f1b3e1b4445688b10f461ea440f885f0562114c1ef83e10ab6362c7898d5c9e531e8c45686d09e4f02bc35a821b0582087c00a802d00aa08ec0288d951aba110c32a84c103ca035c3e087c50f461ea440f885f0562114c1ef83e10ab6362c6cf8f258e460dba791c21f00aa19c41214f21887e35a278fc3a31b193c7646388088d931b2406182be9e37357478cc3831b193c5e6c68f15870a367a789c15b06dd3c463858d9a92bb1ea444f862886d70da41b580150c5e091a370cd4b0656355c0a8811712b91b7636e862d0dc13c3e10d8061049d3c363e68f0b91a21fe2784c5790ffa232444449a987a20eec1e989a89dab0efc1ea89c69da710e46c64ed19da63b5437b8ed09da73b547694d979b2e36842608d4c9e0f1c1c6cd4f0580ba19dc1274ed58e0e1bf476a46af8e46198439f46ad8d5e18ac3564f038c0616d430b45058c0a1412780c0bb05ce03a2765ccd519a6165a759ceb30e2e1c447654eb39d621c247594eff8d821bca3c0c7810efe191a77ec43706ea0f5a250c67704a1126e250857f09351b0e22285630cda119a360c6c30d82178a77dc5bb03913be62dd81ca9def233c43f4ef58bde157c0f3888191023bce46487f2895f12bc2834ef18b66180c2988eeb0b9a184a777c60508de12a429585009ddb180c298850588de1412775c46f0c0614c42804ee98c0614dc2fa86129dcf06e4772c7f911a21f9246bc5bd03950736400889b11ad070e0e6858303853b8e33086a69dc30cd429080cd02552bae30081d11dbd27261a883a687630ec45758b1b07662bda1d8c9dd13920ec44e04aeb878a0ee45754edf833607b276ecd9d1b361bec6c44edb817202f42f14ed982b60db276bc04b01d5) (q (ReplayFast.packedGroup 6 0x204c41a889f0c4a3634277c3a309de092a44fca7d0016362c26988210f4a204c3bfcd7b1b02086c27e82631e3e0932269ca7d1b02086c1f083e2801702ac53e81751af6360410d87ed09fa098c79a800b1b360bf435a80b7055e355c41188151e1d002e79a84fd046608d4055802114fa35ec6c0821b0fda098c10f8ba9175a0bdc6a58f37049a093c78783a10016355c1b4836d017e0f7c3bf863d0e361c8c15583271b3e208c6ce87a90d6e227c31486591b2a134c36b4f3789fa29f46c0821b0fda098c0ba8d891022204c3d187a51056208415786b71b3a0c9c6c68d57086e366279ac0ab14fa05d46bd8d8104361fb427e82631b12188c33c82af1b3a207c3d18d8d105610dc567c337159e366c17b8d4b1e67045c798c3271aad3cbe35b8d9c9dbb0e4478f8d8a8f431e840074a7d82ea0c7453e8edc9b33045c19b4a7d89fa366411c8a7d0fc1366653e8175043e36643328247009a256c18f87e11db9256e6a587ed06ce05d46c48d5702a2045c4ad4d9989fa05d46c48d9905460c6437f8d9c9e5b0a4c38a8d9894fb05d453e4f2984320e8c1ab4f1780c23c5c1274f279022232c41583369e3319ac36c484f8432093c030831b1aad1fb60ba8d890fda213a78bc679063a3672427c2c102ea362416c8d9b058a213a76cc8bd119a2292418c5550ab6365426ec44508cf13842334453888619642ad845289a7137426985e289fb05d46c4821f09fa0b044188243009a0b5c6a5483189fa05d46c487ed8cd60b646cd47b3919620c23d5c7b30fd913f627e8d8c8dc3177c2754621906a231c41144fd89fa367c0ba8d89086e1b846a58f170f56187c31086591b2a3c8c78382ed1b0202bc157881f0f4621345d58d5d07223b625d5cd4b06ce079420547ab9e2e19ac3708d4b02ea362421b84fd1b3e0d9c10f8ed91e322eac12282ed072236046ae821b015e079401b840b109a214442987a30f521eac40f88bf0f8e0abc06b862709661cbc2aa855b1b2a3c6e22284669e331b846a581751b1210dc27e8d9f06ce01540288d951aba07942ad840b10a21ea445f87630e613b6678b866b09fa087c6c58ed917560904028839c9db3087478b81751b1210dc1b382ed1db2360278ac67b0d553c4633d86a8974f2184460c8b711811b860ba8d89086e0d9c10f804d17560bac17b8d8104362e9c12286e11aba0e446c58ed987c20f8c769c40708091b860ba804d17560bdc27e8d9f1b362e9c32982eb1b021ad410d86e10aaa156c6ca844508ce12cc36888ad0f46207c15780b31aae0c9c76e46e182ea362421b804d17560bdc5d382eb1b023b4c1368d7b02ea1b82769c4fd1b3e366c32986b5043601341b381751b121c2c76e8d990cf61aa43af8731117622f445f87a30f4a1ea440f882d11620abc19b86d10156044c25980ea975705d46c4821f1db2090a370c3231db913f627e81750dc229f61768baa8f871f0c53dc8cd10591b8627e866f06ce05d46c4821f1e46090412183970726004c016804d1aba36346c58d4b03ca10dc53d8d4b1b2a05d46c4821f07be0afc35f831b1b360f943704a7b843a054c201884d10a21e8c3d488310fba22bc0b883bd14f6103c53e44fd8cde0d9c0ba8d89043e360410d84fd0482090c1cb8393009a35746c68d8b1a9610dc1f087c889fb05d45d58d810cde087c27e83df07c2362c1c98f25002a091227ec2f71a96360410d836702ea3624769839709f93b4e17b8d4b1b02086c337836702ea362410f824500a213f66ae843b0f910dae10f836a86cf0d9c27e48b58f6222d21b3c36702b63c6a1b3cf1106ce0f7c7694f1391962042788c373043e086c10e8d811b1636341c183851aba367c0ad83e91e490d9e1b98367043e3c5c335824500a23c6a5d3cd9b02ea36243328ba69e0f087c02a867104891b8626086e086cf0d9c27ec4fd1b1520563d48814914320a4342c6290f62228227ec3751b1901be223806f09fa1a1423b436786e605d46c4821f1e3235740288367048e3b66332866b1e2236621edc6b505590d9e6c68f191aba0dcc10f83671db21c8c78a43679e263c1c6c082351e3235740ad805104c60dcc0ba8d8907420d9c1f1881f0f4620fc1c284371b3e1d043af83db035a061a790c6d70d7b1aec35e85e29e2f366c567c175159d0f8e160817507c63622789cf191aba056c769c373043e3b4a783cf191aba056c1b9821f07d23b4e7928f169ad3087c3378723048e00541b643e387c60ab46a586b505ee366a5d5cacf1b352e9e3858d98959f1c3c6c443e3815e0b1c15541759b1a0f8c6ae838302e92b264098ac7919a20820bac30b02e92b0634086a8915f054c1aa48378f5620da3e4c1e5015e0b3420182ab080f222c42641759af608641f18d5d02ea36343e48d9b060a36041678407005a013402a8d4b1b2a0f940f280af0caa13045608f2d01ae362c3e0815307460f843d1883106a9101e2038d9f060a36043378d7b04320f8c6ae81751b1a087c45747c9880e367c3378d7b04320f8c6ae81751b1a087c3e487e11b020b346a5804d115f090c1238299072636646c5867702a60e8c1f0835510661e9440982631e1e0c446ab47c982ea101c6cf8ed30cde1f24427cd810fc31afc36c47c99e42101c6cf8d7b02ea363455f83931b160e8c1f08ac708422b3a203cd7b07c635740ba821f0fc2) (ReplayFast.packedGroup 6 0x213e2cf8549109d2eae08a81e6975311bc24f4a7d8c0207540f6489b891221fe43f8867919e219a427c561036e20ce43f88cf0fcd20c643f88cf0ff5208633d878a903f068c0e3481181fa04b2404c54d0e6e1b043234801913620023f8c8cf0fe11e963a9868b8e761a262d7876e845b010411644ef8bee11542b344678d161a242cb407384421a2c03943e9817603a21f1c65f0d510dae16086d88587199c36c40f38586002c6b984ef01e60b0e1f48d8b001635cc10b83e31af60c2c18b8323064236246c08d9d1aae0b0c30f8823118e20241b543e38f4a36041f48d8b001635cc1bd82cb0f4a36040058d7308ce18744028d5711960c9c1f18d9c8f4b002c6b98305063a36246ce8679109e2044465880505a60fa46c5800b1ae60dae1b5846687d3002c6b982171b1a1e946c48279175220cc40288cb1022207c6bd83e91b020c6c78b8d5687d3207c6bd83e914fa2ea44198805119636340058d730f4a362413c83e30c3a20c240fcba910662014465881f001635cc10b831706460c844108d8097531e946c4800b05a635ca53dc6bf01760bbc15f485194f6201a419cd8d001635cc3d28d8904f20e0423343e987be0fa46c6800b1ae60e043d28d891b020b0c21b827908ce2024463885108091ed606085e28f4b08943da87a50f6a0c146c08a7d01e6002c6b9830b062235ec30e8d568f6b03cc6c6800b1ae60f7c1f48d8107020b2c23388051196207c41940f39b1a002c6b982670f6903be077801301e52b3e31a86d8957f06240d683dc950716f40e447a580161e946b94a7d9b1a002c6b98387071235746cf88c5844a2a0a1f1c6b707c520866ce8d570c3f1adc53e4467801635cc10b84668c3b018410b861f049e1874311822b118a29f230fc2171022204c46588cd100a2084115861f14f9119e115876d0452195c6cf84671b35214e45b88529507056c1ca8f2494fb02cc15743e38cf20f8a4fdc5f30ad1256e2dc86a50ee12316445880490c72244431489f9e262012419c00b1ae6085c1898f2f05591fb65428a8307ea27ea3e1c04b030d1ec633b86968f4b0b7416582df1a9636046cd80bb0d7e1e923d4c6b50da11e9617382be8f4711cc015477f8886156c2284775842e0b0c05982ab1046231c404823089fb02cc27e44678cce002c6b9802d008200f401c8d951aba352c222856308cd1db610b865b071a08aa361c0ad022e034a27ec21705860aaa277cd8904f23632269c6610d55102e0298563031d0dae1bb8d8c80e701cc130436980a61b0a1b3c7b111890aa63b685810ee905d635c86d88017002c0ba8d891e5a13f20efc1df03ba00aa005ca7d1af6360410d87ed09fa098c1b38d8d09a6002c6c583a3049a204c3d2882110660f8479486270559002e0ba8d8d1b1210dc15484d3001629f40ba8d7b1b021fb427e826306ce36241b58237072235741b48d9b0d6a0f8c3d1882b109a0cdc277840a86d70dac55f436989fa05d4151866506d21ae415486d887c7086c408881f049e001c157436b882a103c1b542a985520da66ce81750e063622154c4fd0466134c0ba8d8d14fa35ec6c0821b0fda098c1b38d8905520e8412688130f4a20841938d5701660abc35a8d9b05ee352c0a88437022e10544b142a994fa360410d87a907c60da4154877e86d3087c27e823314fa05d46c0821b0f520f8c1ef836902b635746c687ed04c6362415786b51b360bdc6a58037086e079444f83370f86034a44fc1751e6636223d4c4fd09a629f46bd8d8104c620843d288131e1e3cc2269c1751b1a35ec6c486230cf236743bf881f0f4620ac21b84d28eff29f46c0821b0fda1ea2269cd7b09fa134c33c8d9d02ea1fb41318acf1b11134e6bd86791b3a13f4269804d046e0c9c4ad44d39af619e46ce862314fa360410d87ed0f5205d46c48d8d086e1dfc10f84fd054619941238d7b14fa360410d826306ce207c41087a30f4a20fc40983d90496001c2698d8b07261d8c6cf477f94fa188c6bd86791b3a360410d87ed0efe1e8c40f87a9855e02cc798477f82ea36246c6821f09fa0a8c33282471af610dc76e8d5d00161fb4131882b109a0cdc5d484ef822607940748d4a80171ea431284ef1b16002c00981751af61fb427e82631b12087c6c682a30cca091c1c883931aba367c21b889f103e1e8c41588ad11760cdc0898bab0f52187433c8d9d064e355c08b8d4b01e612cc3bf86d11b351dfe1b3877e975305d46c484370fda0d9c20547a982ea36246c684ef1b16004c10f800b09fa0a8c3328247086e29f43f68263113e207c3d1884d072235743d48d7b175236025d5c013043e002c27e817505461994123889f103e1e8c4268d891b1a13bc6c58437072235743d48a7d1af636043f682630c462ea67878d57016e2eaa44fc7a9015629f46bd8d8104361fb427e8263055e188c35b8f0f10633cc46ce47a989de362c00580ab002629f40ba8d8104361fb41b38d89043e204440987a30f4a213445d8821055e187c31386b51b3619ac1238391072636346ae8d9f086e2eac3bfc8310e5d13be0558a7d1b02086c3f684ef10261e9441083e1055513be05584d314fa1dfa269ca7d1af6360410d87ed09fa098c1b386230c4a0abc41088230f4a1ea46c68813106a13ba005ca7d1af6360410d84fd04c60d9c0058d8b09a6208441187a50f52))) (q (q (ReplayFast.packedGroup 6 0x3dea085c4650cd213aa082c105021600aa7dbc46b1f6d3f7e3fc860c9fbb02640e14fdb8ea61e2a253c0990395003e253800e9fb31a843234fd78ce23c6a7eac09f1df51abe1cc86af073d3f4e2ca81ca9fa3067c0e54fcf8aee13d27e6c1d511a13f2e2e281ea9f931ae436d48c78b56231a7e3c069053d3f163f881e69f8717d47814fc1832e0f04779489b889a17b444d855e9f7f065407e81b51f7b3b747d3448788d603f42438fa6906720cc2b0448790b2121a7ddc5b30c2d3ee62ef84ec9f6f03f44554fb5814600740c34fb390f21ffa7d8c4db01d93d363938f4c9f5f012c0744fad808a028a7d5c021030d3ea631b873e9f23122443fc87f0ab906960d28f909f4f1ff443b88aa9f4b010c076801b01453e8e2378500895b12b427341b9832e0f040dc4fa1809211827cfc6670ee13e7625585e29f3702dc07848b7835222da7ccc5b50c253e5e0ca81d103d51316226855f098a3e5643688829ec317b42268f610abd219e241886709893e4e77b857908f6157a7c8c35f02c13e3e33684628e9312a427f47438e9218bc3a14f8d8b6a186a7c5c5c509e93e262b68f8795b20e7a792c5f102d23bcc2268f249f0b16cc3094f838cc6118a7c0c6f509e520ce41981b49eff17cc2d586129efb015433882469ef712942794f7987220a4c1d74f778bd63dca7b7c5910ee53dae02984629e4b20cc2af4f058f4220fa77ac5b90d4a127476ac5910ee12eb60e88f2c919f133c2f148cd8bea184a465c6e709e5126e352849a9193198c22f48c78be6185a45ec0450092159a035c06b0b2d22e622d8d88916f069401548af898a13cc43a886e90131ccc40448ab8bfa3dba44ec5b11ed513a611084e88f93086c3e448918a923bd2447c5a3175917ee2fd8f24845b1974116488d87a23b52444c21d115d21ce13b8f0487b7086c1ed41ef8c0207ba125c21904950d6610e835886af08741ab435b843a0d6a1aac21d06a9093e10c824e84a70864129424d84320932157c21b055d0aae10d82aa8563086c15842ad84360ab2159c21b0565113e221844e88a3110c228422b842e08aa118c217046113d62fe84f48ac315242b0455d8a9215720f5c60103d507c630081f08f0f17fc3c344f98bfa13e2279c5fd09e513de2fe84f6845f085c1174229842e08a23d3c8c70f4d1f7646387dc8f77231c3dd4843918e210a438c8cd11792176466885c8fb723343ed4807919a201a436c8b910e51f4645c87d08af323242bc41559192055240ec8c910391f5646787d48f5f233c3d74857919e21c2253c857094d219642b88aa908b215c43247bd91221ef23efc8b710891f5e45b87de8c53232c31447a191961e82314c89d0c51171e44785c68fab22342e34579911215e2253c86d094d05563eb81548f5f1f540aa400f8f5e003a3d3c7a7001d3dd633b8251843209420f6c60103d93dce2d1860d8bf618322b2c5ad0bee15923acc6070eb13c7e3018f1e9eb716f47ad4453807e114a30fc21b0c3d35a61c98d68895f18142574247843e091a122c21f0489117e222845e88cb111423247258aa21c920b0c55302c1090610f82408487087c121423f843e08fa130c22104c1186630186188c2f180c30b46158c061852309c6030c2515b62a6856c8acf15342b3456b8a9a15aa258c44909611186222846088c7111423145018c0a140230dc6030c3511de2238476857f088c15f45038c0a140a27fc60509fd141e30285068f17181c3c5436f844a0dba1b8c22506e10db6112836c9ee3068c46b41f98c1207e253dc22314f51b2611186c89dd316cc7744f6f83d6171427a4f6d895213aa410c14b014d0ea60cb83a88eb31d644104f6b838e072c0bd80929ed3156c6734f678ea61dca433c86710e13d9633286aa9ec7068c0e44f6190fe120a7afc4a91ebb17d429684e49e5b18040ca81ec90d3087c7964859919221a23fbc8590fed20d646388349eb71d5c3b9455f8a92157a3e7c86911921f3a7acc8750f993d0e2f88f429eaf16f43b74f558ee619fc2cb4f538ea61dba7a8c44d09053b7e1cd8edf07393d3e03c81b89e9b15240b185609dbf014412148d18c023b7a3e9c8590fa521d646888749e9719ec37941bb808603a20d9c1bb0ae206ca79ec60303fa3cf22b2c54d0ac93d26066850f025513be2a684ee9e8f160c2ca876e9e6b18e40154ef38b3e3cd22b4c54d0ad11fa62f880cd0fd23bcc0f34f45830a05f40154f43819a079a7a0c6031e793cfe04d8ef88127024c044802a9097233c425483991a220e279ec5b70c2d3cee235888791a2221c2bc4f39869e0e9a46ac8d510f322e443c4f3780f606e279ac169036d27263a683b5139115a60c185689e673b6c0154f318eae1dba797c07b03693cb633282409e4b1684292860c93f715344fd480390b2200a78fc5f50a76185278bc3a71077232441d4edd91921fa26cfc7550ea2191a6cec5790fca234444348bf918e22fa6a5c1971b392eb62fd81d50c1a224c468819517591fe66a587f89b3b168c2fd81d514fa07b26cdc77b0ef2191a6cac54d0bee15a26c6c54d0ad1159622a85649b17197c36c4d898a9a15926c0c7f10fcd29f677281b68153065453e40a7814e004405446ed8cbe1aaa375c6eb0dda191a6bdc7350e72191a6b9c5bd038d355e1d983a69a9723444494bad8ff207b240fc5bd103d) (ReplayFast.packedGroup 6 0x22d417a8bdd17062efc3688bec916b2ecc61c8d3f1a361b462b18f9e8d670cf416086050c062f3c17a8cc30cae1acc115880f116a1b4425986f90a8232ea5e3c061049d254e69882f517c50b9e84c82e7178e254c6418c7f062631ba63fcc6b0e1e31fa635c67b0c0a181c35c86f292a70b0463589530e0631ba4a9c30b12a619e46334c7b8cf2093a5e3d09918f62f1c787871518dd3d2e35b8ac69e1f31ec17a870718fd2fde369864692a70c2c189831118ce320c5fb8f0f1592187a173d099178e0bbc1738c7f18de0ae44a986050c0e1bec7a58c8292a70b9c63782ef18fe1c2c63d49518c0a180c4a8851512a5426e0d789b2a12f175c2ea9096a13308cc84c87930c062ada735c73b1cd542663038abca01b1664806509786ba0fba84ac3a31525206e432881aa12701940885091a12232bc1788bcea1230b941758bd2a11f2f4c1898be8a11b34ec1918ca2a11702cc563cac7066d40be01c822884fb40bc6838cd104fa31d2844c5bd0ee540be8178cdd050231ba817c279050e31ea0dfc1bf205d2b1e56382ae9c5f4224717838b1d0142261be837b1c413c7e2db82071e3d421e2db8209038d42162ca83230f15420e391836ca103010c098905096a7147c5a94b558a1a14445aa4b538a2a148c5a94ff78d721b5a7cfc4910cc601242324e6b8b7a060c6ca8e6b0ad53b262b088811e853b1e2cd8ff69d5f197c7cf47f98ade15dc30687f903d93a4e38e8f289cd71d5c0d187710392118e02486630922118a6c7cec91d5e1c2c7634d7d8d7e19ac17686da81e30bac02680f09aeb35f47428e6b04e635d26becd8f04ce09fc6be4d8f9b1e09a4749507f8d222a1a83ed07d058a0b4c73a507d9cfa0b2c74e4dd7859a0b2c6eb4de59bca0b74739507b873e056c1b85079a0f20b3416e8e76a0f337a41658ddaa0ef004c0108188a0eb004400e8188a0e7136c2a0507183820282837c04720db19ac121506b9f9a2eae2cc8baaa0d3033409750678a5a184a832c66f0481418e026823ea0c30254046802aa0bf0a5c11f505d8042063a82dc04b031d416627b90578b7e183282ac0ab0055414e0279051816e03aa827c0bb01d515b6028856c8b83014402a856689e71704279504d8ffe21e43fe860101fa11ac2bc85c109e93f167e287faa0971fec06685f11f8906de2d481b6a09316ac2f98d891b1a014c0c344ef8b5a13ba823c521019a37c2822c6350d4d410e025804f0acd408e02690229ff73fec22750418f7a22a227dc4fb0a8140ce02180ea9f03129427b4801a06620047e648cb8a36129423588ca898b146c2528f81098940de2fa903694fb05a42cf81d114f940fe29a8618933b1e344ce503d8f1a262279dc5fd1e7540ee42c8761090540e62d9853d0c3540de29d8618a06b16a403d81b8a067066c4e4483d8c7a1b6a258c4b10bc52006400883ca03340640f54ff78bda11347fb4a7d833629f44684fbf88d63efa818d03105a60b2c16e8ddea06340c46e982cd1cdd40c616282d71ba140be0ab81aa9d4737e41668ea2a05b014458cc66f048d2c4e589878f163140ae0ca8a7d1e5940a62f684a51ec21c1c2624fbf80f63efa249c5ed0ac1122e249848b0b2d19f633f867d0b2d409e2f38560a04b146c44d4e3d832a29f271cce3d06fe38e2811c66b05ee091a72bc197036d38f671e8e56a04311342af501f8e52259280dc0b3055538f61bd8e3c9c730e3471c5013868a0c026d2c72913d92b1e563882c9aa736946a981211c19401e0b3901297571fe4806419180f206ca0c5c191002a062a44ac89515c12b3600980a2912b26ec5698a1b112a2b34101900714c21e34566820b12be2b943fb8727106716d479847f7832a07442cf81690bde20cc2b0887d110a3c2c3fb8bab03d5401e569841915cd3e4e0e8859f02d217bc2da87570ede1c9c2b0887d1e163cb2566c9bb0406082c7ff859f02d217bc4af8a61159a07440ca874f15d61fec3fe87f11dba079c0da80cd1f262b6c7748ad49fff10745734a5f9dca2baa4dcc04d01d122568038ae11376406c56988951372105c52f49b995a61e4c573841f14c1225680d89b914362b8c0b485ef15a62b34530819703fe257c294900d112a225c77b8edd0ac206d4393807b1ffe16e456a501ba036401a78cc6bf1e31401e8038ae2a0372b8450d89b913762b4c80d84192039406e569901b08264076573879315c5406e5668ae3032a406c7e68ad0a03705a42f787fb0ffa3c2c77b8edd112615842af81b51de63ddc393844b00ee0ef454085231dea2b5280ccfb309f1405e2e68612a02b1c8c3a25013876606da7a7c3d51e9d20e641c87e4a02319bc39f500f80fa04b2806c5e70c19402e35082a8a01319ec3308646a00f1e645725005809a091a351c69d0d46191a801c66720031ae43234fff95c61e643c98ae51ea62b9a7e5c0fd1f9613da7fec6a50ee52b7e07e81ea937326e44db85a315bd26e62cf859913713fee422880e9feb1e2c3718ff509f1076601581d9020e07e27fcc1d103d911de23b85969fef15747ca84cc9feb21ec40181ee9f9f3f3c0f54ff39e921bec2654f938a9218040cd88d10ff63e4c3fe4ff18cc23b8c31b874088bf19b422f4fef816e03a27f6c46f09fd3fae04681a115053fa602784609fcf16540e34fe5809e3f8e33684649fc303f40f74f7b88d6)) (q (ReplayFast.packedGroup 6 0x98c2c6858f0afa09f417d8bcb0cbe1a04130806903920e545c340ff8bae174c301858f0c1215f41088213012607240bf802b056e03fc06d80c48127175c2e9813d0125162e2c5858d0b1e15f463b8ecb04f233fa5e5cbbf19a231bc1338c8a977f2efc633827919252efe136826518e92eee3408bb780d209825d9c6b5055d2ebe616826d18411e5e69a82871a1d1b4636882871a1e1bd468546d18da234d227dc6070c062ebc27d8b7b0f2e2dda5d7c6070c062d445a6878f169d2e36303860316522c9c3c78b2a970f1dbc3544b558c3e2094429840507c20eb46664b53988a09b46294aaf9a2609b46554a9d95462a745d74aa385120a146834a9d850e0a245d14a9b8c0618241084951806e07944a848fd87c21f2244fcbd904da2f2a1b4c05b01090a8608a805b010107360e68786800f001c06382a106760da484c82f890a32af43c98ab68c4733341f08ed305550da6150833b000e0b041b983690c4631bc5e7902e8c470dcc21a831b063a1c0c6418c15205e21446cc436985420cec176831d06d118761d189fc86d30da467286f719c10da638787031a750bd62e4857d07220e4c6c642a186d20b041b982a1067a1db46208311060a0c2c5f98c490c3a3112150c2a106d2001c06382c106e60be415a8317063a0c6c47e8623086e31bc17a889f205d188e63a8c05192640bc177c89f177d0a86550862306d2001c06382c106e6180c304833905f20ad415b82a10eda0844112858f0afa02640e4829d02b605fc12a825706e2190c01542a18c0a18246208c4d205e201c416833702260484150909305dd283e3c98b508c47283c3114a978e3a1caa507c369000e031c2c6858f075e0c2c18b82f8916b10e421d8cd08edb180c30482128c47175c2ea86070c1222d421943698eda188c119821f000e031c2eb85d5141e0fbc1c8836106d210e46294791989a10dc62943698bae174c301858f0c1215f41088213035a07240898137018a1e441b44a0f856a188a044c6030b1e18242be8211042602240e44a09803e191a4a8c4b901a523f65d98ce48edb188c2eb85d50eda0e4c45ac2b507dd1db61198603153a15f43038aa30b1a1db2311c2330c462a823b6c78f0ede2a7a311c2330c460fd43b64093826e024c15b80c48f23180c3cb8ab68edb181c3018a090f2e283a311c2330c0e180c54b8797153515062c686070b1e18242198321075d13863818c8286d3181c2c7857d12b226d447e809303910c6602e8c7a85eb181c3048433062e0e842708c8a85df180c304811304262e32173c703176d0a8630186090226045c1098bf281e71e7c3ca8b78800f0b9c84c82c106e6001c19582f501e600cc1148805100e3c4c445882d05420bbc1808be918d60c645f142ef8582001c17a80f306e60b9c0198229100a3c4c403882d2132222c15082ef06d113f602e825089f7181c30187910f3a2de21b4c36908760cda1b4c11b06d20c7c3878d3a86d322d460a42a180ee0cac10b82c105f60be41b484fd0c4631ac15084fb0d7231ac30286070c061bcc33a876d10e61c5c64d84db188a05142a044fb98d601dc302858b0c0615f45c384fb01ca04cc09a849f18b22d4c5aa8aae89f7254427d4b878226049c27dc6090c0a02dc08880590d72181c30186f30cea093c64d84db09f5188e30286070c061824653805d0496093c1d08623055a0f7c2198435066e044c0938bba89fb0c8430386090646305408d84fd066e0f7c1f0843519f60eb42194369998e31ac65f88730646321a079c2f5000e0cac173909906e60da417d82f9058203cc6638bb717ba0b040988c150c3a329c02186050c062e1c69a8717177741cc6954b8780d20a5405284951a56047c4a841318c0a182409840f38c0a182463580f3197e2ebc5c3813118192e1e635861d0646327a079cbbb172e03cc5c3861d06462e4a079c6030e2e03cc26d813509f52eee302860906462fb45dd8131816e04c25f6c6050c06136c0a0854097771c5c65d8c090c3a326a1b4c2f505ce0b041b9836905de2fa46358be30ca208ac4028f1306332eec18c8bca977719dc1278061063e2eea1b4c2f5000e0cac173909906d20c025d9c4371a1d0da6160837317660da44028f13116a2edc5eec13d18c12ece16083730c0a180c1b488051e2622d45db8d3b0e161c4469a8d2b092a150a45ac6050c0e1b1418c86f3063e19d433d876d0e1630445e38ca28edb327c5e38c0c8da31bec3688bb286d3085c116822904561db401e86510cae0da2368c6050c061bec37f86d10a86125469846d18e0a1bec69346b38d6e0aba098c13121250da645a8d3085eb1c0c003c369060a0dcc17383690da2201444582c1000e1acc17a861d06260c4460a42f585ea2f72359c313198d0bd616080b3055e1ad484782f52119001e368880511163c4c16086b30d6e187c157800718f62f76188830b17f10da6173909905820dcc5e98bdd05f632bc1b488051e26222c5f68ce506460c9c645861d17fd2fb635b861f055e2ffc003832118f6322a5eecbd305ce0b041b982ef19c2195c1158bcf900a3c4c18d8317063a2ffc6458ce5177f018463d495380d200aa270c24d049619e40308ce5063e2ffa1b4c2170b1616342c7857d045a08a43b68ecb007a33a42708369184d1b4610b82c1045a08a41158033007a194432d865712a6) (ReplayFast.packedGroup 6 0x2f4c27381e5097a28aa12dc007034a022420a80ff0476098c13d82ed18d62fcc5f48441026e029424a871904b509ee003870f0865096e64d826d1a0506960d28cd1173609cc645417d81be00aa07fc089000e098c07f40938112001c131809301ff09f45e5868101fe04c6034841504c103fe07f813118de09fc5cd4131850a09e45c740ff99a231d413d8ba28127001c1318093026205f407f825b06c62a74683806904c21a1c37f879684b731ac3818d0e84a7125405240ff82fa04c417b82ed000e024c13182c1050e0a1413680ff04b60d7c24880ff02fa04c417b8007175e227c003817d034a0b04049813105ee0a1c07f826305da0a14136825b06e602241af84350f9207941f0825305ea0e4c5578f9f16aa156c51683bf14a11246635832117e60b9a1afc36317c630d4190832303ca00dc60687970d86130c30f425b972e321c5dd8cbe81ff001c0be826d050a0a1c09882ed01260e4407f83bf0112103c00382630c0e180c12d825307c22c4a07fc391000e05f41368285050e04c417680930112103c13180ff162a096c1f0825281ff0e44003817d04da0a14143813105da024c0038089081e098c12d825307c203fa129cb9f19ea094c647425b972e321c65f825386422fca07fc007077a27440c180fe82fb04c417b82ed011210d41608373195e2f4c057817d0722188a0bec13105ee2f4c1768caf19a2001c0498089081e10d41b98c270f9207941f08ccd05ea0e4c674817d01fe28c20bec76319a104c60038093011210d416083730c0e180c0be8393072e04c46688ce1199a309c1298caf2122079412d83bf145e1e3c51a425b94620e8c18b8c8a84a71ad41f08ed3055904c60be83930b1e175c1cb8161012608f411d821f0262094c12d82fd088a001c131835f0036036c13086810d0e2a8c368435f84c6097c01586a900d22a7212dc3170261094e003823d012605f41cb81310afa17242b3826304a601a47d4826084a7001c11e813104c62b0454e4131800e08f40be839704b606945d7836304c6094c17581311e220ca2129cb550866174c30386030b92227c27684c103ca291c524878f149906960d2826d04de2e8a0d2cc93050a2e4a0bec007012608f410f85d50b1a17242be81a505ea36246c68725088a060c0be825306be096a219cd0b04da328a1afc2630baa174c18b832305fa1b2c5fc86470d022a7212dc26306c60d7c649826f04b62e8a1afc263050a09b45c9825b89221ab2129c57d0b923624222858d0baa1c946c68555011210d4160837319a233a46708ccd0ca61c7439788bb06ce3c4c42a840507c232bc15c82b7062e191c7a28c8b0cea01641d18252834b0224049840f034a2e340038089081e03fc3878d0a81ff18142fc86070c0618241df8b3f16f629dc5bb8b6d16e63f343bb874f03aa066c2f385990a9203fa0d2c6050bf2181c301860916fa33446748763171a2cfc5bd8a7716ee2db45b98fcd0eee1d3c0ea819b0bce166407fc7fb0ffa1f542bc84f10ff1024e20a808989f60224304860701fe10cc0498791000e0b041b981a517960c5c190876c81ff022407f84fb06be06960498791034a024c5a98006834b16342be825d04b60c5c19083230ede08ec10f85d70baa174c1cb81a5123235ec01586cb05ee03121afc089000e0dcc5e580ff062e0c8419183ad05f20bec1cd86670e7613841cc804b09ba162c13c865d008232d46028ced07c21dd2049ca9b116a024a07fc6070c1210ca049c3730582001c04486210c0e18242a08433012616342c7857d075e088412d835f039205e407f435f8b1e16341d7825b0442175c0e081a501ff246407f4093800e163c2be8225075a0d7c5df82f507260e4455781c9175e3e7c0498b5599fe09b464b454186e60b0400380890c42181c2c786090afa10cc2a08225075a0d7c5e582f507260e4467481c9184e3e7c66a80938ab6245404945418c12181c219858d0b1e0ebc2a083170edb0c8c5ff8caf16aa3392310c6070c121db46688cdd086609d414583a119162e6c190831706460eb40e08bff195e33946668621184d1db63038609153a070421983a106c60c8418b8323075a1e5c3b6828719ea32fc61a862118191db66168c05196a33b4310c1530c3e0f84310835486c70d8c64982711a0d0d8e1368287193d02262eb85d50b1a15f415a83ef06c60e4c0448bdc8127024c3b640898baa175c15a83ef06c60e44044909707be001c1318373179e0bf46048c4918361f245e14c11877a29f2604c6030b1e18242be8a9b0426072409b8bf2979f0d8c2ea85d7056a0fbc1c886030b1e18242be8bcf1536084c09e81c8979f17542eb82b507de0d8c1c9823d000e098c2c6857d170e001c3408b5396a631321b1c5d50bae0ad41f78363044a425c1ef800704c60b041b9858d0afa09f417c82fb17962f3c32f8c090d020984008801f0c8e1ac4354876f0e76137454d858b188219740208231100a222c1568caf04f62e5a604c13117e5097e31c825f00552fe602180690142098406d8f3497e731ac5f4832917db1a0413040898c06182404482110f212fa60348065065102262ea85d7056a0fbc1b08225212e001c131858d0c06163c304857d179e0e4c1c881c70392084c0448137012604f431c82fd04c20ca46358bdd8ee213ea5e7c5d50bae0ad41f79097000e)))) (q (q (ReplayFast.packedGroup 6 0x1b41304d8f8cd2199c6c44d3f8096062269dc87b100607aa69ac233056a0bea698c53908aa139a695c0650055349e0ca819b13950776066844d112105860ee81608217042c2734d1b812a05fc0e14d1389ae3fa265fccbf03dd343e318802a846319441184d0b8662281a683c1d51fc1340e4c68233131533fe23584828abb11342ae8cfa88b3410c075405788b222f482185c100ad33ee2858f7a8b5b11542d687a30116126230ac52d0c29116e22d891299eb0ff451c49bd87760f1c1e989bc99570eec1e989ca8abb32ac2ae4ced8fa622122aec59d0bda1572601cd01199e047c6014ce9891a0a8a5ffc2eb17fd339628d8f5099c31b3c6e54cdd8b6632d266cccab0ab9219e235886699ab161c3c549fb8b5627ea668c5b308de14c424c47a3888e1e8a574c3cd07822ba2666c7cd0255331e2d5904318e9330e2358fbc997f3c340954bc386722b4a2b9c601094a03f42878bc303d615cc65dc7d50ff532d6298861284ab09545d54533873e199c51545058a661412657c09d093d32ae43c8882994f01345fc4ca387163a22233c46704c131063158c408ebb18e4321875d173d1fe6321863f08921fe264fc67d0d4d326e14b8c2c992f0c5c14f4c9380aa3f5a2e3c5790b8d323e31686350d51322e0288244990f12543564c8384660e7a63fd07b07351e0e316862f0f0531de0ad836e8db718cc32086da98eb16ac4fd8f8f0ba920f6317883c8b7f1afc15f44cd843e088c17c44c9899216fc2664c6f84660be2635c37d1d59319e152829d0d023b8a630c2332025314e349907e989b12347c14c498cd60912622c6bf0dad310631a86d68e431c843c1447388e6024424e4c3980ca0282613cc271cb930d6316863d0e7d30b633782f106c5309e70c81af1ad530861d68370983719b40278f1a982b065456f4c0d8c5e18f436b4c0988e6127a602c66b048d2ffe05d80ec97f319bc122447588ea141a5f9c1030a052f8e3668ec697b32f641524bdd8d9608cc5eccfc701452e8e5d18ea88a8b140c283846f0a892f4e6c685ad1f112f3e10f839897970cc419a8956975316cc2988ba89787129407e81eb1f6613d25dfce7f05963a7a5ddcaf90e522d2a5d7cd2f0dfe34e25d5c23305392e8e75287651d552e7e223854f0b2d038606d80e100550d861f1865f04b505861b08160973737e42ad8db482c306740b04b978af616240e34b938b023f9a12bc47304ad2e3e1128221075d2e362c3855106de0eba5bec47300e92d566028c030b2d2d4e2a485ed0fa921fe43f8482894f068c2534b15873e0e6439183708213042425748f791ee23e401541c58342023c0e24b13820614cc7d145838a6a18542bf85830a0217840fc4aaf8bda4082551ceb31b1d2a760cb9006953716a47a74a7b8b36409244dc59b11350ba635f82e88a97011483841b98b5206e20aac54b02a91ebe2a587ae8ba719b42e94a518cf60f8a526c5f520cd06fe03381be81e302ec0784a49808e417a116c5b51ea5085e10b822c8bab16ac2ea4a47872e40b251ac1a3210d28be10488c6915f12944574a2b873e0e64391873e91ff23fc3678924941311142248f5c922716ac2f98d8891fb112422385350206140245ac445088e18e431885b30a7a125c24c809d0d51227e1a4844090e717d430b4855888a190c31885b10ace36240c187408ff31e0c2f14797852e090a3c8cdd71bc91e3e11382df20f11dd61f585e28eb7181c2a784470e371d6c38d476d85323b7a38cc29908651886310879f0c8e1c6448c472f8b5e159a392c5bd0a9e111c3ab871b8346165a38cc793083a24ea386c19f1ae51b465d581ec85d30ba436d46cb84660d1415246bb8b723ff2311c5bd1ea5188649a86468c3f1e6449a45f99226113448a45e784660e6a2ebcff70dae1aec3c544c588d617c42d3844d02d2157c7b0887d10ea13122eac5f30acd174e2b184648b1b1a6c7ec458b881e29ea26ec04f0cd213722bec79316811506365864689f70864439425784ae01d2278c0690141138611182bf0c7e00aa248c04d20d910ce3328363809a090a1afc29d15010bd6332829b05cf011c121427d852a2eea12fc25f101909ee25f8a1684bf1ef4040425b8c6a1b6a003c0070676096c303860301e5096e3038603034b283c5a6409385720adc12f809281ff1e3c52c409394120982044c68704c1001e2c6857d01261dcc07f821f011216342be8093000e098c2ea85d3082a069434083170646098400f825b05ee1b2c6bd876e84b7096c0d2800704c6022420a868104c201a4191831701fe024c21a83730b1a15f413d876f07260e5c13e828505cd09f66768cb511fa30b213dcbd9050a2e0a12dc1a5000e098c04484150d020984034801f06420c8c18b80ff047a087c04982c10b1a15f45cd8caf19ca2ffc059861f1046209c45f84b904b60bdc5e98115005e034c0f28c27072e1dba12dc75f06e617542e98ce10d9635ec3238ce90e36194c39541a584b6322c6688007034a022420a80ff012618142c686030afa11043b7873b07260e5c7cf8ccd074609f417a827b0296150a17accd101fe024c2c6857d0ede0e4c66683a30112103c063909107c22c5a13ec25b1916334407f80930b1a15f43b78393199a0e8c00381a50e763e7c1cb8089082a125466c827b05ee1c34670427b99b2335461385d30b92) (q (ReplayFast.packedGroup 6 0xb046d781c71b96371c6a29019051e19546e48dbf1b8a11fc02e81af010e1ee442e86cf089d370672f8dc1059e372a848ce37059e38ea846c2df0596393a6b5cd6b05a235923cbc0470f2d18f631e8746a0831a5c82080869037206c34b5087a10e42344bf508f9cc611fc730508d81a2252a843c0cb019e292a732c7651c8d397e17182cd1c9d396e72d8e5f0ece399272dc7630ec2396a68dcd1b1df30b0436e4dc3858203ba68dc2c103b203bc0e341d983b20b6c1688e4283b3393c1638e52838f370c6e582c91b8105e60cf8d1b1df2072c0e3853f011a05e40ec50178b6614c480b8feca0ff41fc557456d80aa15b253ec3b914f942063ab85bd1eb6134c3b74c89999e332c1d18c889a671bec3858d328abf05a42af507f90fa21d467d507b84163c0a83cc5ef0ac141ce0c28d309d9305a42cf8ec8996b17cc2d58cb4a0e31cec0f84f498bea14b42734f458bde05a40f34eef8b723d4a698cc4d05512e9e7a28d8c9137081c5d345e183862e4c24a90888b5b0aa47ab868f113514ae39d856888af05bc7c54159895a1fba071c7330e6e1baa06ec52b064e3bba02bc0e30bc2174429c84ef1a62015c0ac8ba901ba16b47a240e38bc2174429c845701c6139a0ffc1ff088138ce2dc849e991719bc6454a7f8c9e38ca1bfc3e10e3a0dfc80d8a7f0e5513d62528f4909e93be604f8ef8a0db06740bc8d72a0cf40c417c8ad2a0bf1e645a7489b972616040b180771135416605c80ea9acf370c08a8d66a0af3cac06b471b8c0e1c6a80fc1a100d52b3e3158ace858730d41614ee7930e407c4c14bbb97762d3a6f2c19d1bc9395e2d38e569d031d5c34544a78b6e081c2534e2180f2167c77380a8994738841c78ca2871b0e34740505386fe3b1280cc29910d13dee14c86aa9ee314742268f7a9e8311ac2898ee381fa4062037c5bd0ea6067c30481fd1e82172c2e785d10b2e3f6c03781f89da707f45d34a358062193423f855b08a23b4c34b417f812a05fc11b8ee28c2b17d430a48c58b7a068c3ab86031066082451a87a3174e42247b888c50b96122c330867d075e0a54355504d831e07227cecf9d0c8d3d9e2da8f66a05b16242bd81c8917b17cc45e8c74a053197c154502781be039c0155025881e0afa2a0c54f0aa217642ed854085df196417750218cc611921edc88b07b52e9e2db861a85df156c3bf8ba70e61051e0a380ee80e71ad415840718d0201cc13080710b2d08be177822ea027141c29f4e838036004c0524e3185da0bd21bdce8307160e341bd8e309d07404c1be838f1d05404e70f837f1c45404600d801301412b461fa8ad09ba341e417182cf1ba105ce0a98172a01f1c741ac4fe187463f82803c267045d3ff682990810931395e1dc8e569fe7080481c4f858a7a3e1279bc2071e8139762d38f36999b03f47598ccc8f4708247a044ad90ea3c2c0e88e5c820314d40804057813616ec2fb845509de14e402b849902f61e8c06e84ac82e3054c0b840ed804a00640764fe982b207821f1cc4107c53f9e78382450cca12727f0cf130f6613f431283589fb30aac564824c9faf312417e823e9a1f087c68782449fa7011c7e7c66504893f2e2a9854d031d3f1e68287631a6d322e1cb8c8a89f7193c27d8ddb889e21744094dd39bb6374a2b4c5b10ad13ef636382be9d8b3ef474183811d893ef61ba837b1d11316662b8c590bc51d063a3872f0e813ede01b81e501a53d6605680d49bb70b4c16f82dd1be9374e6ed82d905c6374a6edce7f05ae376a4dec435137a0ec27a4cf591e912ea60ac81868b2715342a887468b071a9404f8ba8820304042c182010b9a1744280859303f1235646a878689ef129428780fd0be203340e881eb09ee1fec3ff88570fa23fca7d9c77d0f153ea6017864b098238ce23f844e9c4338cc1c68e209f4705a48154bcf979e0e727c8c1a30eae2e3a34fc69f0d32366a759c8751e163aca6fcc32f201d15be3ff8df910f215bc27c4f8f8b1a1dca45cc7370b5e22e212bc09104ad160e10085829f1716648134aaf8b362aba0e2c5bb0389024e11080929d9317bc76445118a2240a27c4c51320993e0e2898fb69ef7166c7c84f258b3e3c92262c50d098915d62ba87869edf1a9424e4f6187261c8c3a34d3b8afe3dba27bc0fd1a7613da238c69908e2125a755c79f169522ae28b80fd0b4217ec23588931d5621d44554f5d835611da7a8c66f0e8d3d3e3aa87729e6b16341524f3380a2091a78dc6990ee5384633387469b5736ac0908e109e23255403d8aa69e1f154c2a8836c9e1b1e4c5844d958f2627ca574c79316f511d6254847483e316bc6ca41ef90ea3c2c07e81f103de15dc7c543b595d226fc1da89c697ff01345ff4ee38d5e0a9276fc53305fd2f3e8088398938b08945e7452f811e3bea281c1030a5e12a428143d387a6271222ec45d0acd3b4e42e88a49d6703f47e5857709f13ab6378852b895214ac7f64eab8ffe3c2c43c889320ae13d272ec4a501fa3f3a6fcc7ff1e1621e444990589bcb16240d08f328b0316047e9456182d215826ebc017004e061a25bc4b716a52a163348f1a87972a144d683cb137d2a161e683d51509269e028818e8ba7014c2e943c7878e0f441e989a682c305e40b040578b76060402b4db584760be25bec26f0631096612c8b7c90cf1a44252886680db) (ReplayFast.packedGroup 6 0x238e25281d50bfa02a43fd87ff16a621e4465891a8ae706542b944f983aa07a45e983df1252355c07e89251c86238c0ca851915be1ffc43c87d11dd213e2721c5f50b6a180c2a78029004a07843fc8dff8ea610644384d57924a16d42fa8dff1aae237a6ffc5f51e06082c47044f9922211ac03d84f90e0604b22bac80311b21ffc43c86e70aea13e26abc53b0c2535163bb893a99b31e5449d4cc3803e009400c802911ed23062228019005216bc2fb88c11b112f4e1fa88f2973f1c9c11648a5888a006401485d5114a244a2b5c5af0e7615aa4afc73b12bd21562f9885492bf16c44af4ae585363f4a304d08d2121069e3ab8609034e2e7a570c64315bb1914318863f0c72188256dc1d120963fe256acdff0ece381a568cad10ec21d8c7588e8505aa37ea568cad115aa1d9c74482d51bfd2b5674782d51c0d2b4675f87671d6929863378f6094370b943cb49bb8a5a1862436c1171a89131e43684c68d0b086433c868486a3065c1a88d5692bf060c2b548d7830641c2437c73b13f515de04f88d689eb03f419a84f70aee13d22d6c86f0995071e03d85a5032a121c3b38cc282b305643c68ad082b30564568841b1c9505665728a6102b22b6c56881590f2a2b4c50d81d10b5a071c2da85f51dd22934309907b15aa14244af89bb15ba2b0e23586e71dc526ee0ca89ba8bc301ec07e84871f4e1a3c3b9874b0b873e242bc85c315bd16b656881c715b61e542fa87a315a505660e381590bc22b4c50d85f112be41ec1058ac30be63e3481c8535038e3e342848ad115c22b5456e844d0b3616b4465872719b12b0e50d81c720f6082c2f98f8d207214d44dd8ae115aa131456e45e18f2a2b420acca1b02b206540e885e10ff63fe22f0c0cd09661fc47a18f4502c6059c0e38ae1158617cc39d8bd282b3044c5688e431c8a1e5456989bb038e14c428482090bc2058c50d8add03a205647a14e4595a2071c7bf8f8d1c8a0824725c79515a5391610684351129390e56a8113096603bc50d80cd1c8532fe07a8cbe9c872b443ca8ad3137612cc0e38209145e1dfc6e3844d15c139062d38f2e998703f40ca8527198639723bfc77f1f42070a71fc1951e4938de2fa87a29baf14d444d4dc98b822c62573c4390ca52b465688a1a90ff166c226850b08d621fa568cfff15ce2b4c2148ad099db05a403d8aaf19da41a26e2c0171bae31d26dfcf7f1226198c24686aa838f071c80e476d8eda0e6a6c0c0451f69071e0e3841d15a52b8e2f581d11fbe234254bd03b10ed29fe6c08ef2918700d453f48c18ace229639d818690e3007c01481ab173d206e3a985b90d3e1dca3dcc1eb112615c62b8860c8f6314e4275477f80a61182329c1d10b3e3e8a250c5ed1ee107c677280a883b3082c81f41c78f3e2b8a0b9c4d71899051e0d68082800b0b3c72386cd03b238dc0b9847903e2392432a81c70ca639441608dc1009a10cc16c8385048608fc7268e430c561d943bf8e130722391438e872b1176230c78987b310c6128471f8147089e001401a900f1aca0e845db41478d9a07c472482c11b820b6472184b30976051c725477f8866393401f88c08ca70b043378243009a37020e3c1f11c9205cc23c81d91c6e1b34160826305b2390c14b828f1aca38fc01a805d0ca6071c523839306e62a5a329c1d91c6e0b6472182991c9a0a3c71f867703e2392414b8d6502e6098c7288ef5070a21c43b28b068c9700fc3bf41f183b238dc160867103e2359417a87970c9507c672381d91c6e01541608671048e0dcc791826302e611e40f88e51148e0e4c7098e45006206bc16c81531c860a3c71f805d114907c60ec8e3705823c8c0f88e3f051e0a4c325cdbf1c8507c632981d91c6e0b04791826302e611e402e81f11c2600c40d780870f7e219416c8e43053239343b287b089fb054c7f041f18ca6076471b82c11e46098c02a8671048e05cc23c83911c8a0b641d18e43053239343b2867710363dd20b9c1d91c6e1b3416087b91aca37146e4826305320a3c7268e3f1c8e192c33b8e411c9219c402a8465048e15541b981731ca21d940f883911c8a0e8c39884fd0ad33c4c45d41f180aa0b04338824702e639443b2846515b217dc2b48e1303e206bc4f184811c96135c6e0417386e6015433884650aaa174c1c98e131c8a00c40d7815302e63f843ec4e419b8a076471b8dc9053239341478e3f0cee1ee46b2805d1c8e098c160803508fe39041b988711ca2291c1c98a979c2639140d78153114b021c7f087b690e30dcc23f864b0eca28d434b8e13114a0e444388a971c89390636681d91c6e1ee46e28dc9053239346b2847f1c8e071c72883850eca0aa457d4dc983b238dc36682c11b9239342198dc09b931ee46b281d91c6e0b047918e4908fe391c1458aa891833c8c7248655009a30b411f8e5106e6156c3bf8861118239943984dc585b2390a6dfc70b1c991ee60ec8e3705820bd472687b90e16390a3dcc1d91c6e0b0402386cd052e370409f87b89ad7028c613c01b01d11ee674180e883b31b3484641c785824194523866f16324014131802d00aa011c0e381d91ad6406414787b91c9e3864730908f1cc6309c720821b015e110c33b805d010e1edc78987a109fa054c1d08d691ca91ee61688e131c9239347238e3f08fe3ea40d7805d108a1efc04341c784c6))) (q (q (ReplayFast.packedGroup 6 0x1ef401e865d0cae196c3288cb71982332465e84dd1f3e2f345ca803900ba1184042808108f206bc2e98c22807b08bc1888267005a20343de803d196e01040b98bcd00c20e8c6588225045e34ac5ca805d049602dc2a883a10aa60dc412482270b1215ec656829d086e0b4c1508a8105f6136c075804b1846072420781af135908be0168061074632c42a883a10aa60dc41ef880b10a608bc656843705a61012117c267005a00f465b804117f608bc1898cc480c300b44028f1304ce0182150cb95196e16142bd8cb9093211f4093894e8497044c09a808508fa32e2030c24d049619e40308cc5064e2fea0b9c02d10161f7c1338403199205cc1d084390ec60f620b9cc4702e6089c20185530aa20a84658836d073e01142a68dde8807089c016817310160b741508cb110a615442a9839510ca308c1d081e506e20f7c21c840290cb089c133802d007a05cc40587df05ba0a8465880c70a9a0e5461181e510ca311c21c822707b20f5c3af81ad1dbe2252432c5510b96284417f86670e810e562a68553008a0e540c742a1849217742ed854d0aa6161c2c4834f07460ebc1f782a118460114407c1890e130704623435f808a3f2a150c55302c6079458a8a1c84bf15342a980451bbd05ce016803d196e010440687bd0972099c1248b9500ba11840428c47172a11f465c8461018e0104113854d05ba05cc0a7831113062fec2268f5882e70be41af403d901a1ef401e8bcd054215340b9825f172a3e7c2478fa1197a13543838cc084bf00e4133854d0aa60174230825f0102308c0d6818888c3045423042a184ce01240298b95184601740d7825f054211860908bfb062232b20b9c03d179a00e41338cb902e601240298b9518460174091825e82e732e45e6880d0f7a05cc3898cbc82e715347cf9021172a11e402e8bd2807b203c432880d0f7a099c2a6804f02e632e401e8cbd1f3e40845ca84790066017404388f7035a37446114173809e15340b984d7197a306c2308677199211e43b28696807b153426e8709198100b601682670a9a197432b8651196e330465e84dd179a40bc16086dd15be13546628701197100b6803802d006600f45ca8c231c2b37bc6234dff997a3e7c65b4d2b8086153c2a980b71a5537be2a685531bbf07040c44dd18a9a154c69f4d93972206bc60f4d57984a06bc5cc425f84d200cc1c381af04be401a27ec4fd0f6d35166a282e3059e377a6a2cdf5059a3a7a69ac2d505b631f268ac4c11a2933663338592998f0f3c5444cc3897e3462651cfc70ece344260ac79516f52f765a1844d16950e36829838c9593328c1c18381070a388a10bc4c1042d1dd62fa8ff686331adc18c8ac9055d0fb61f6877497a7048c0424bb382b606225cdcb9b1bdd2e365c68ebd0e0e3b025c6c6f70dfa3aea177c03f05dd13ee01a84fa8a2311ac28842178082085a150c02f05411d76162875c90ff17b443f472f8b4e1cba2afc59f0abd22f62d588bc8797154c1e5489d859222725a9c2ed1e312b7e35c8d8a8c97167c83c42598cb2192a0d4c1a904b123f647e81a68e330bc438c449185ee124245cc5f71171282650481a6925b0d145ee45118b3614421e5c58917190f1e1e383ca84b3024412c492b8be6331a494c41504f915ce2f5857291f3374c180815891ef06bc04348b58d6a06c643181b0842f19747fd8216913b02cc5d948739d0a1d8474442779d0a09dc734445d8bee11723fcc53f10e6150a3dccd910dee364a31ec62d0c791e8e11986aa8ebb1adc1f082ac8eb70ce469a416d831e00ac0d0889c819317bc064816d03cd1abe11986ae8af3066c2bc87fd15d51cbe2898fbe8acf36241cb8566834f069c207872f1231069e0d3890e8e5f069c397890e8ac3167c2f787fb1dee2e7c2b0472f885233620e6c74f039a2baa30fc0051ca515be2dc849c8a2f17dc39744178bd6074428b80fd0ade3acc3dc41a7834e24dc47b81a71252187c20b88f3088a1d6c2ea88c71efe058c4728203041614242d488f911c2065427b8fbf124a3ba448f475b803200a40c4878d0c8618c4472893b0e7e24ac2d4841f02d223e43ad820b11c21fdc3fc87631c791d6e70e87631c29105e32186390c6208242db8a2f0f461cfc2fa84170f1a23cc49288f912761d6c485819b09ee238472d88b50d4d17260668f44882f172420f84170eb924860ca8e2092373a6c1698e7284ab0d1c04e82548e3716ec38d48f7834e23dc48c475d833e1d7247bc79b126d23d62ea8a471225238e03d88e30b722442471c445088e01dc03d8f6f1221234e472807b123d15d607e87770a3215d23fcc1d518291e3e0ac878f1ba1179631f86310db10e36762838d070a3b122b9cfdf1ff1026e04c809b0d5513e627c8934834f069c57044f98bd623ca0d3cbd31232069c3d185f5124a069c20d86030e4a24a42fe84a509f210746a288f303a62d4c3fd8cc31f9a242a27cca2f1255069e452892b09f200640148025003e23dc4948bd3123215cc47985b5083e35140d384a50bfa074c5a988d31276242c373874f0f0d15ce5e9891907be24942fa8f030406390a27ccbd3125213e448c88e511c6180c2b981e9123515ce012802903d20f7c0f081d50a9e35143fc85e50ae62382471c8a503d2082c81c891b1a8a239447188f4923716d43018dfe91eb23d449684c51241) (ReplayFast.packedGroup 6 0x2e54623826d190a01a401580a1026e0312030cbcd0262308c0f28087195a0b5c056802d18d2087c659843715a60bf41198a01050e09b465e8c850d0208ac0304131979a1c240168c69015a021c65682d7196610dc5698233172a0a1455040ad805a31a42a68553134e154c2a885db0bba02b41f7836d081a04c45e68087195a32cc21b8c23070607945104131810e32b40168c69204633041a3802d18d201340438cad196610dc2a68553172a04c40c68c23035e0e0c4df41318a9a154c2c4857b209902b62a8855306de02b40988cb3179a32c4043802d18d2161c2c48375075e0a845ca804705223f5a098ccb1005a31a42c38589009a0d7c65983af06ea0e1c1498fce815b15442a9836f196202b42a8855306de32c41708bcd19660d7c5ca802d18d201340438cad050a0e247e7813087130d7c0168c69070e0a4c64283a315d90e1e5ca802d18d232f402d8afd06ef15342c2857b093a127c26b8c9286bf021c656802d18d2408c660834795ca1c2c65e43258ab62c0a170c5510aa60dbc6588087005a31a406382e1172a011c7eb8291190a32cc1d1837506be308c0f28a1c85c315442a9836f196202b4150c077005a31a42c4857b196608bc61181c903ca06bc4c7422f8a9a154c4d34131997a01dc0168c690b0a15ec7838cb7093a11fc54340ad86ea32ca043c02d18d215442a980ad172a021c1788bcd02620a3c1a38233190a32cc117836f079632c41ba83a308c22582117c0ad172a00b46348131051e321402e8299197a021c119826305e22f3401782f3198217742ed85510a9a154c1f7846106da0e847ba8813103221743de8fa9010a32dc23c88a6826300b4634808705e633041788bcd015a2e542ec85cb026211844ab8c47029e32e427584bf155904c60168c69026232cc0568b950b0e15ec139828b190a32f43408665170d04c665980ad172a00b4634808705e22f3401782c10b1215ec6458c2303920e0c0f281af131e340c1c98273196232140b8830d0fae2fec3e38115045d021e0568b95005a31a42ee85db0b1215ec0438a470cde308c0988243185a41940088bcd072607941f78cb3039206bc4c6898b132209cc14583f3190a32f44c9841517d904c60568b95005a31a40438a47184600c4131828f053232146598cbd00ba19dc0988cb708fe23dc3db8f1304a20e841d18d69196104c602e802d18d2291c61180310a9a229c7be847906e60e4c47b84fd1961021e056802d18d215342c285870af63324098821704c60a3c14c8c85196632f43b8864d0eca021c64988a7093e135426b8cc1179a0b8c0ac4087997a19dc5ca805d005a31a42c2857b196e127401a847f0d2e228c4548f130f7a094404383b307462bec10cc3911961085e0168c6900a233245ca85850b0e15ec7918243196e32cc3328cbd0ee212743b2828b054104c665980ad172a308c018802d18d215342c4857b035e07240988263051e0a646428cbd00ba19dc3268765146a32dc4538479208104c60568b95035e00b4634854d1e4632dc2ad89af04e6085a056c311196600b463482970bba176c2c3857b015a322c66482190f2e292417a862b072232f43b883ef0eca2ae459f815904ea0fcc6428131169d08660168c69052e02b46458cc91966011c10f85dd0bb2153c2a685530b960bc417980c500560e1403482e1190a33045e68cb3005a31a42ec85870b12172c65b84ed09822bfc1c883af19620e8c59040ad97f632cc0168c69008e0a5c10f85dd0bb2153c2a685530b0e1624611832505820bc41798bcd018a3304056803703ca00ac02c8069190a08641bb8bf907260ebc65883a302a627f447487a704ea1f1465e80d71f3e130465b43778a9a33245068a5304ea156c6ff4325984632cc0168c69052e15342c3857b0f2e0bd4791866f197a32dc66487710ab61d945598275042d0b8664988a7091e13aa14ac677178d08be0568fb6844319ec115405b8a9a016a01ec55b09822b5a019c47f09f500b6659802d190a08bc656843705a609e4019803d100e20b41108336845715442a7865f20010886656804917f60c94030c7031989012608981170236047c5e68b951972010c034829504a500f61178cad04f20b4c01e82290456012432b8cc0806708bc65682d3044e00cc17d8158806701240198c46809315340208039196e13745e64033805a32140198b9500d208bc6568279007a0b4c65e86510456203425c82210a9e15342a982e1009201842478a8509ba00ac65c84b3179a02ac09280d485c300cc5ca822f195a0b4c65e8227196e0b84185c2f902b10b860168c8500d208bc6568279007a0b4c328822b10161f7c021813d1bde308c1708479014606b412542e1845e32b413c803d05a61944115880d10c600b464282210aa2153c37f8259198a33243439002806732f41178cad04f20b4c113854d00ee0a94540803305f211fc26e8cb680b711e423f8481196e344c65c4033806600f413c8229101a1ef40168c850dfe016c662832517f5016e02d811b01090186024854d08ca19a403042a188fe2a9a125c767087a0f72117c02d042f0c2c64240618e16330201ec373070e0e241bb8c23199232c401e8cbd050205cc5e6855308160e5465b8061172905ce0258fca80c33364660803d197a11fc1708216807b19842c9402d8702099c2a6802d101a)) (q (ReplayFast.packedGroup 6 0xf8474940ad81aa044c05380a503820194625811717e1021e01d80af1876309435b82af1046209c42f84b9089e035423c8113022e02940328bee8103087c02d822105ea0b0414d86590076000405785dd0bb60e441f78b3707c233e435b82af1046209c42f84b9089e035423c8113014e01860e08c4e80b70bd414d800100c2016c26082c10cb21c9c01d85870af622d422784790ede1ab202dc0c70b96112c2ec84ed000217742ed854d0b0e162461b8d0907220fbc02d8cf7075e32841f083a316222c3c22684bd161a125469240618a9a156c0f28a5280b7199410f821c805b19bc3b98744800300b4634821f015a01840008391010e0bdc119823d0102085c02d8cbd043b1a041918540842f01840168c690002013470a4087805a31a40568001072e33246598763010e085c125815907f2295a043c217005a31a40568001072e3324030854d010e137465b865908860e44658871d043a0dcc10f85510a9e161c2bd875f0ee21634395829304421ac445d8c85198a19e43144087810e32b466082d902b1085e0168c69015a0004659839700c2021c6568491042e330416c8346849700b463480ad00020e446588cb30bb617741f785870b12092c1498f79190a0a261d18b168497098c0438cad005a31a40568001196610dc1cb8cc9072232c438e8061009a0dcc2a68553197a19343b2872b06ce212455f404987462b12000c00100c202b40438cad005a31a41258cc105b232cc21b8ad30466021c656802d18d2087c2a7855315420a1c1368285197a32145ca80691a5603845fd804912ed09462598c9280b72e540438cad005a31a4347828900b60ddc554424b80c200b46348491000202b40438cad0b0e1624659843704960e4c6588251052232141d783a3163909466118001010e32b465984370b1215ec5ca81c9035e277a125c087195a32cc21b80610a9a137465b802d18d2124417b8001184616242bd8cc90496156c32c89db06b20722000cc23005a31a403080ad0a9a16242bd8cb300020e4c664824b04a232dc2ad865905c20bdc2488359039227b21acc26300c202b41b9802d18d2087c69582f505222fec65e8c850eca0a542b4873085c3308c0168c69015a00041c98cc90496094465b855b010e32b42a68cc105b227b40ac8b97040a08cc4c18333156909460168c6900c2021c656854d1926137426b8cc10e2232e2125ccc9196601840438cad005a31a410f854d0b0e15ec0d78b95188e34ac09e8bfb049632dc4538f9f091e32f43b88cb90eca047c4c3424b988e01840d78b95027a06b4664802d18d201340568087195a15342ad824b19820b640ac823301422ad4034826d1909092e0438cad005a31a410f8061035e2e546958bfb188e04f42a6855b1306047c65c81ad015a0dcc17b84db05ea3e9465e84790eca0bba000cc2319620b840008263196610d403080ad06e600b4634821f035e2e54695829105362fec6428cbd07460a5440b87df0ece0f62000c2e104c60d7c6118cb102a632cc21a80ad06e6092c64283a307ae20fc4208f130f661f6c1ac81710c4a0004128424b85c2098c1af8cb1184632cc0568373010e32b40168c6905220a4c5ca8cbd006205c43d6884704950d7e170802d18d202b41198c230bb617741f78cb1196601842c4857b02b20fe41af83a3190a0a441498b95039232f41bb81af00b6273a1afc02d18d202b41198263196610d41b98087195a22243d9883f07b23bf43b381af197a0bd45ca42e1984632cc0568087195a15442a685870b1215ec5e78773010224a45ca81c9050a426a040ccb11966021c65685870b1232141d7826d212901860408061010e32b4659835f05c209b44948c8485c302042a6835f1f3e32dc65982e100c22f34056802d18d2161c2c4838918460794503855b19920e4c1c38cb0871300b46348081008e38521c3c929190a0ebc30e435f805a31a404080470a9a154c4078087195a32cc65e828705c22f342c3857b184607943b9876714150d1e0438cad005a31a417a8a81050e32f2170c081010e32b45e682d7015a00b463485870af608cc148829b196632f41708c2303ca0d1c1c98cc90ee21d9450c4347990a32cc2c3858919620ebc1d18a1285c332f46428cb3005a31a42c385890af60e5c1c88cc90ee232c41d7876507462b2a040c087195a2f3416b80ad005a31a4040813184660562040cbcd172a00bc0438cad0242018421a82d7015a00b4634854d0aa6161c2bd813105fa08ec6598285068e0e5c1c88cc91962020465e87710eca311c4aa8205031102060438cad050a00b4634823d06e6087c170875f044233140408c850d02021c656828505c21d7c38e86ab08f20d7c3db883f010a0f6402c83a117d90d7e3d984e9010a1ef44178336868f2e540438cad19660a145e682d7015a00b463485890af6308c0e481e5043306bc6814081810e32b40408f1316f9020602e8087195a0a141b9802d18d21edc41f808107b206bc1d1821918450b860438cad14a22b046628c851e4e2df2150cb7d04de3c9a098c087195a2a041428cb280c3021c6568bcd05ae02b40168c6900c208ec5698437196501862a6855300c20624098422b84da0e8c5474137826e30e2098c061010e32b45e682d7015a00b4634821f0bba17642a7855318460794659843715a6264c11981af1402) (ReplayFast.packedGroup 6 0x24153832b018e012417e82210e2a341201cc039006e3072056c05b044a00240568c31022e088438b8c32822f031c16382a706560aaa056c2c7054e0cac06380ad0555034e25e8cc2815b016c1128009058e0a9c2c3857b044202b469181e504c20e4c68087711a5a0a1c3b28a190466282a056c05b001207940578037024a0b1c06984b9105e031c0ac822504421ae4153832b0aa2153c17c823d0c8e1a1c38b8d05193a10dc136833680b7002412882c7054e0cac0638c2903ca016c67880ad02b20be410f82210e2e33ca056ccf1018e17642e58cf705fa13ac13d405b84a230a400481e5006e0b1c05782a70656031c0568fb70f8a0aac42f82a7022e016c25984d519de04dc67988c3173a052c6274137938a088202dc2a70656016c6798221043e0be436d405b902a3c741b9805b046231c202dc6b90aa2153c10f866b0c8e1a1c6468271052a016a08bc6b9065615442a7894311b60be4119823d0442191c4a08cf30d0e09c464640ad822e016e1938c0080130944004870319f10026157805b058e02bc153832b06e615341c98049046608ec0048c2b1a1a3244688803703ca1acc4118827102a12e45be8fb701ae2e8409284b3026e324c67e400980b60abc024823306e615442a98437001230ec65281e504da1f241708a008013016c1578393058e02bc153854d0d66209c25c86ff015a307c6548c9d006e0794004821701ad02b616382af086e02bc35986ff10462054024823b04660e4c15383730aa2154c33c826d16fa09347a58c7b0742044c092805906e20f7c3e48c3d186602b41298c3085c30f7c20a8370855f0b1c15382618656031c185405b84a2016c21b8c2b19d610dc68681e5006e10dc16380af054e0cac1b9854d0d66208c4138f1d09723edc36180d7024a048419784b3205e09841c98c931742344467e8291008e04da130c32117e9016e12882610d020abc02d8c3a855f0b841ef830f055e1bfc679430f8aa2154c18742e186e61f22130c25106e6098417083df0f910c3e6108cf885c3079401b82c7015e0abc67c86b3104e12e4361832118010abe2a885531841098612882c7015e15442a98c2918761acc445882b1842103c1288c2906ba0a9c163832b018e2b4c833823304c230ac190806917de2e241428d9884a30a9c2ee85db069e0f841f78251055e1c0c61d42af87c2177406385db054e0d3c1f78251185627141ce82c7015e0cac15786750cf61a1c6198c1f050e0e8c7ec42af849e0aae17e815884a30b1c153832b018e0dcc0f28a1505f208cc4ff82c7015e0aac3e48827065e2542127c5510a9e400a125c7dd02e1085e1288c9482ef1bec68441478bb63352043c23d02b1020611d815880b71bfc619403d8d020c3c2a0400980b6112c0638665000217642a685cb06560b1c00484ed010200f45d884c1010e090c56b80510ab62e22043c0c705f900f60638001058e0cac17e80c70b96112c2ec84ed0a9a090c5408051050a30ac01e8d08810300041198049858e0562004c001058e016c32c8443015e087c2a685890af608840048263052608cc040804902c6156c0e489b7035e364c5da8b8b0cf21acc44a88230772205412640498526098c00082c7015e012435b86b31052021c5c48b9107221a1438e8b9c810f0b1c0578121042d01261198293000217742ed85870b1230ec6528f7907220fbc67c83e1009102065d08d0d06323242004c21f04420004163805b0cb200ec22180af06e6199410d854d0aa602040438ba118563434090805107221adc3598ceb10460f8438e88350f7625741ad867500121aac23c81470311021e02d8001058e087c1108081015e021c056812102ee0e4461d8217886e3d2a0bbc05b043e08840008081058e021c0568121015e17742ed83ef086e199410f85510a9e161c2c48f4b19f20f8456386b10c8e1a041d78ca507462a32056c001058e02bc1b98bb517121adc3598391086e2b1c4118b9d022e20d41f0871d170a3ca41908b90810f087c11082c70cb202bc1b98665050a09b45da8b8917221acc1c8868110462e7435488bf0e3a1d7c39540818e4e156c2bd858902c6072416380af0a9a0e740f28a07132e02045d08d0d02421acc2618fb681031534142826d077a2e441d68a2c80b700040578373043e011c17a829b0582016c17982210102021c05684bd026f156c01d8001015e079409b884504b211e410b8fb70f8a1f043ee888b02ee1acc0d68d291042317a10bc11317d2029209bc0af0f961f8c41486c302ee1acc62f8c13035a04da056c03b015e114c42287cb03ca035a043c72700760794043905708a5021e2c3857b097a021c66b4081843e016c11082f505e60b0414d865908860004057821b010212cc25e80ad19c6309466b86b70722125466586ed07c21c7433a88a1056102b639380ad05ea0b0414d8047043e085c1c88c31092a31043764217800202bc06385dd0bb2153c2a9821700d200ac10ec3210189085e3598823102a20a435b821b042e189438e8ceb191a33c421b826d092a2b1c127811300b2029210bc95d0d0a19d464c84950dd902b610f82210536161c2bd8d29010f1dbc6434081843e016c11082f505e60b0414d80470cb200ec2258001015e031c1b985d90b96021c1c8808109ce12543768681015a1f143e0883511161acc6868cf9194a))))) (q (q (q (ReplayFast.packedGroup 6 0x14347c0482b96961e6c5b945ad8b5a294a1bec74f15b61ff41be83831e2d16b620785ac902708cc630880da09e0bea2f0c205113d16b62f08b61101a20ac4c18793019a16b45b88209102620b619d844090572cec40687770b5a08142f08b61105640e44168f8d118a14d45b48b57164a1b9c465874f11a920b63c2886490571e4c5b8480d883a2dd22d6c80d14a512b606685f1094a12b42d648278a62186a406c40f083620344f68b3b14e606542f08b61104e260c066852109ee2da420e8b75105602a43ff87d1082a2c940e686e30e06405c097807b16ad209e10583f9113e0562409c6dd01de33840ac45d78ea63abc2eb419187920642406c80d10262dc2406ca53167627b45b88827083e2032413cb71104e17845b0882f1e16224c28f8f768bc320b42f08e3716e117864f688390bc23f0c4238a73083e2192423c5e1107240dc4c185f50c3214b47e18ee9108e2d5a2f0c5e110723ba45ab484185521d443a345e18bc2210441c84c3082621965b9878d16e9178641c820314e620e42fa88651f3214242da820b13062da42f089ec90cb20e41018a7313da20e41058983108f211c5b4485d8aea341a2f0c1950b4e180423585e0909303f423585131fe9211e0e38b72908320e4105898304063ba420e8b3b13da29cc5ab8b7503aa0654293878d15862dcc2618b68907320b45b8483182ce3902417cb251f9a29ca416ceab083a2032415c77716e9209e20c880c904308dc04a829c903319943378770902f141c0d340e781ce36d2409c4131019203e36982b905f920363c98b749017135c18041c78a26071a403ca5f037120164e48839036d12be2578ab88fd31fa416f82e31bb11fa670282dd1d191f8e1358d788fc30c0417c8d8f1889159e56c85668fbf243447883f5122d1f6e2ea87c989ae3dfa1e2c2e115f10e260268fce866f0e2419b899287871f1c1e383c5078626c23e3c3c71382331c57b47bd92360b2c3de47c19d3a0b346f9406d85261a0403647bd92360b1473d44ff888e112427f81a68f6f05643d6c7ad0f6e0b1416c8e768f6f39fc1678e6e8f5b0b4c16f8bbe8e0b1c140ac47418afe3b5239bc0bb2049009e00b802703122712398c1d1032a29fc7a247258c9620c45d6470d9d460b5c1628dec8e131c343848e288e1b31ac384c38306ea389a382cd45058a0b6416b8de88db702ec27046778cee3fa2264c51b089a1322361c0051c9d1aa66e48d888d0f027c35282a48cf3008400a80e88cef004c82e465b8cde401232bc32b024e046c6d5415d803a057423b44b1870e2ea4258465187aa194a2b9c1950b4615ca314c07b14b5189670c8e1b0dea385a203c405080e01ca257c6911551063e463818e820f041c257461d8f1a2ae22d0c52915c514be0d0852e8ae317dc2d78d888ad305a43f48ef289fb41840e144fb9506070c0cf821289d31f343e88f0b113215c40f544c38b6a29320d8c655036210f225fc18b17660e6a25cc9fd07a228c2240c9131ed627ea230c1fd0e1910f632a803b089d103620689ad135226c2206c40d151e0f0454f440d877226a4548440b8cd60bcc3cb84d505e6229c7918299093d096e315825a880719947bd43d78b7212621e6c73d1b190eb629a8bf2872b039427542af99160aba1c4c16f02ce276a1c3c0131f550d9e2d7835f0e6e1daa19bc16b148108a619b8229083a290a1afc6630cc2362219bc41d066e08a43be835987ee2cca1a3c3f713a506de1e681b6866f08a420e8af8861f066c2d085230ae50bb63cf8b0485c32bc41fa8a26845308a4513877d07ea2bc216ac7530b6a08b4330877282ef181c7c8872502ed0b1e7c2820c855f3c1c3378740852b0be413dd03102b109e633586671591099611a82f905f61b5407542538f3e2c9a114c77d01a505de3bc877b0bb6181c0d185bd1eb6206c2c6867d2101034e1f88cf4815b16f4798405b81a63454692403980721bec3888d28807334e43828d24801310ec1b980090002016c0bb8253015a00e41328229100e20b46cc87030636304a132c0ad00b61c0c6404253815a002400082c11a6a094c32f87e084a702b402d82d519021bfc63c4231846234ba10ccc371a7a156c68c40ad843202b402d8253175d08c669e87651a11086611880ad818e094c128817700b60b5c13280ad01a6079413d8d1904320a6c13c4219976240b410c8d0884f7130437d8d1c84cb016c0bb825305ae031c2e585d904a213b413242798a9a281c260844d1a4a1254501426584ca079461d86fb186d09965028233142d094e004821796a600020bbc0090002094c0bb8261042e09941368c7282ef085c136805b02ee3432129c21704da0b6c68482c1042e09bc132826d04c631cc8378ba0842f0b5c10b82531942016c37d8ca484a7094c004800104c30bb40ac4253842e319413c8c9084a317642a685cb1926229c24684ea849b088c2a8854f0d7e19ac323423180b634ca10bc009062e000209bc2710529045e1368287193902b661b84c1185d016e004831d000101262a8854f2011002602d822500120b1c153832b018e012415582210e2a30ca024c2af018e045c056805b044a0024153832b0aa2153c2a68393009208cc11e82fd0d720884323868703ca04dc69b8c9d04da281c2ad8d1709aa324a09bc57b0b0e1dc41438a0b0eca328a08bc05b044a) (q (ReplayFast.packedGroup 6 0xd36160834c904f16cc41341f9833e07e2314c629134601f44cf462980f218a2249c59f092522663678a4a90db075465d484f9b5e371c2ad8dcc907301bc2f88b44905f1bcc33d82a28087010c6b5481f858212042d585f31efe231c44f8145029e1cb240ec04317b11cb6160872c902f36944f847df8d9e2d12396cdd32062363c39643ff86660ffa286c6e70a191f3e0668962846b08d40ac429f84660a7a2aec55d152e33ea3bacef70896157a1e9c3bb07a507e60fc8f3c8bcf360445e43c380f601f44da43878b5617cc82180eb070e24aa170c4350785069606982e081e703cc0d2443d898210f22afc5ef0abd05e62d68a40813302640bc458f8a322b0a29dc58f1bc912b66a98d67023621b2253c5f30b560c0417d80bb08b101be3cd806e89033df447a43678b56227a037c06f095a10a41b3445d8e7a116a1afc35f0d4d0ff60c2845c86cf01bc60a428d888e112440b406f8f2a01bc1b383fd085e39ac14643fd80de0d9c1fe8795085e1cec14643fd80de179c25383670eae16d421a89fb1226014c4638f7f0ed6083429d8c4c86cf179c0378367090217cc29583fd0f2a2c22375c5f31e6d12062f9852b0852213a1b3c5e700de129c3e787750be60d9c375843515d61ff476e8795058e2c244f981670fbd0d9e45285f30b6a10d43a982291e060d9c163878b041a227c6e284808fbf27cc72b8b5c8f9f1dd403785e7114a17cc2da84a7086a231c163820d113e37143ca8a790ea608a41b3878b0903038c240477580de179c253873b13f6061448985b5086a231c7bf820d113e34c2037c06f0f9e10a441c44638ea616d47578774838716f439d818311ae257c0e18b9308c51e962d7876a8f031cec3c045e78f3e1e942f380f30ea608a43c580f3126a24c42d780e31ea51e962f387a501e51e067a38780894f109c2188795094d1f3e3ca8b748f6f16bc39d8ba68f031cec3c0446388c61dc22f3c06f0bcd1e0646b818312be2a0c23182a88bef153445c85f70f023e723bfc54d1b1e3c823adc79f16c5179e21a8eab16e1143e28081a688e314e4238417d8d7a1b62037c79502fa01bc5bd448b8a3a33b204cc0991fa112262f3839a87ff147403e906881df134407742bb85760bf2097c1e5025d0fd618b829c82fb0fd4037817d0f2a2d020d1c0b7065105f6245850f034601bc3ca817c856b14842cd807d0d2a113483487cf091105f60be828d87fa2c220bec61b084e108453c85b516562bac3fd87f110ae0ffc0ac828d02fa2af2146caeb0ffe1f440cd8335051a148427b8ee120d22dbc07a8ef100fa2d72146cb67149a3ba45b7828d16ba03f46fc417d856a07440b0893b127217bc3ad833904661b3417c80c703ce058c7f5877f16ce039c0be477f890613245b7858316b9186e3ca89888bcf3d341cc45118a5a1d2227ac33918dd122e037848b00de1e5459584270c35134e2fa82ff09da13ac29b88a683471e540d1806f094f0fd45a043b98ede134c3b941a380de143c2da83b90a22068c78f8207094e072c40f8f3f00ee058c3ca8b67157a13d45ae451180de0ee4245c4230f2a27cc53c83fd16120d743298bad105e0f3c3fd8abd1dee122c2f343b98a1e16d4037889f0dd60ee41038dd720721e5428845798e9e17fc2bc45118aaa2d9c5b78b5d0a2211340b18fdd157a0edc3bf8e588dd71e5459543b98dd63fcc3ca8b6713e60ee45ae46eb8f2a186e4f98a7d14f10ee60cb83b91e49143e03780f289eb1a5453d406f80de10a425641dd8b360772256c3f5167d128636a8bf689171c9c32544878bea14b47b644838a1e12b21c4c2fb07120bf223bc01d033a11da100c2fb194e0bf204dc2fb0f6d01be10084830852213c214806f01350a362848519119a2d7a037c335045a1cd416a806f086a10bc44c848b1fb61f7c2de85cf0c2614243bd85db0ea61dcc347822d0e6a1c9c16a8607051a242c6cd858d103619f45498b1f032601f42cd848709422c8c5268b20851b2bac3fe828d07ea243a146c81d0b9e3c0c3bd85db0ea616f43b9868f045a1cd416a86071b36163440d867d033a06f41fa8439162a2a6459a822700fa0a32245c1d10dc61bc41a08909124e066c28c84f51e82248c774891c86831bc40d386ea813710a404d861a82ef05dc7ed409b8ea616f43b982d5045a081c79b90390b9e1d6404d86ab0386072c1cb908506820a72037c5bd0ea6181c0cf806f1da63cf42e58597091634ea450cd9b1fb5225619c8158909f10d41fe83c483f317440fc44838f3e10a445442018402120c4278431086a083478185cf1fb60c4c19386f1112a38344d2893f01fa27aa44ac335127d213e218884e8c370fd44b8448391421e7c45d8ae714e908062f78895117e10ac2da820102023fcc44f861b1e0614242e78fdb0dc6230c4f589e513d233ec235859b089a21dc45788590e0e120a461cf030b9e3f6c371816907ea2ce459a907f166d22fe44a88bb8f3e10ac454c3f51679228e11b8f3491431e7c4f7489f8a76233244ac84f08520fd44e9484f912a213c44cc3f514d1213e44a879f14ea10940b485ef14ca065c1dc8b9f109d22560e88a7d112a109412985611e5922563cf8bad07ea158459e43ad8de20eb42ef8fda90cb01ec289812c908f01ec28e906890730fd459d482f87fe0562163c2c71f7520ae2d6882a8a1b) (ReplayFast.packedGroup 6 0x15242f780c902aa1f54251800f00fa2d6406e8b630a8a033465f400f825a41a407c80f7001d293e209857c924310544168a6b0406082420e833b1336252c52c89f9146601e41de8333081e361c51c80a7015215d44908a4f196a16b253fc4c30bad29f62d68a7b8e761a2c15487551b7d29e63aa85b91e3529ce0ca87fd1dba20424c3d03d130d29b652f8a5494d7295420e8a5f8f262962528c4191219290620f891a946b1074486499d94ea0f5c4fc488f832a2a6c77281ec8bd317a4447499987ee2bf23f2cf3b0fc9223e28f888e83e326744cc419182ce07c40c84a3187ee25921fec97113a62bc458b816703221f947858aeb07f915a62d6856914e128b65bd8b2b13e6065c54d87e51e163f3420d8a78900f274c58b8b3f00f2201c1fec41b14d108ee11d80130b5617cc1fe845892e72cf41fb8b049063187455d480b89aa202a2e1c0fd0b85197632e89568f5f25cc53b47a39c3a07946e6445988b21f822f0d0590efd16466298a890d2a2bea2bec7990afa1e4c20e8b7a8afb1074282450b87ee2bfa282c57d07ae14143c085e08a0b17842c8841507ae1cec34583f909621d2c0ac8c7f0466349c30585051b2a21447e683bd0ffa352c41d81630a160e9a2d7c51f16cd16860ca88308b333a04003854d0b5e22e439d8565055212c47a3867d0f4631fa0ccc419123505560cc815482cb05943d743d7883a105451683d70b5a16642d08504945b271420e87249443011c022839e87af103c1eb47258f2629e21ebc41d07ae15f22f0c3f71e1916463c98a2087af0fe40ac860b0f26288448d860b07ae17844c643d78b5a16643058a2d0b7224740b48bad0ae6065439287fb0ffa14243938ef71dba1dbc2af81b50b22112c03b83d6945b1e4c6ca85730a462d72510c9c514f1283e78283dc938b106c0378431141d257e0c189c491af060c39d895f11ae3e1a50ec225043e0e6a406c80d060128661fc8970942f14a47b94a1580de0d641e249bd80de2d2a4cfc06f168523a60378b1c82ab05940aa481780de0fe4599450b869e0e7225cc50b097102e605c899e89a3098c268423f809a08fa2aac59b19c9075e2aa881682ab075c0aa43a987820ea2446c3cf11190ec64de83b0816f04d405b44718b7211c2278c29109e112c63a888e8830f3f2c258416d82da061a451c01711450ad619982b488ef154c23b48b58eaa3d52168c2d11169102e2058c92836313040d843bb80de0eea082c10f034e0412025c23b073e012c17c45058f262caa1a9cb5100de29620aac35302a9040e081850494171ce480549a19c5a3ae42ad8ec292933aac5a447a58e761e92441cb4d00de2952433c69510fd131603789a114e629b426289488bdb01bc57c8b4b02de01bc4f0907f168515765a58bdd16862d1c2f68866897311342cd846b0ab90eee25c83b70776282a2e2ca4b15fe0fdc59b44c791061714263489b8a7a226a509c06f1689232624682a880bb00c402e445f88be2324154461b8c3625da494c55500de05a44944a118f1a2c22503c06f14dd280e300819b0e9a3c247e645c388d61694300819b0e9a170c7d349fd933627de03789de93c7295c0378b4e93c3293c0378b4693b729bc03789f8838f2bf40e38b0090cb276c4f841ef81fa07bc3e68864910f01bc4a545fd80de2912279c5fd032e1d3c54e87e510ea13cc443490b921627823caca430f2a29624edc78d13e5273e0ca8e4092e71e3453c49538d2a357a46dc8db16a2236c3c68b4e916f2e3c4a988b69023167c0b481b48a331464408494792da01bc4a3494994d601bc4fb43b592e601bc4a443b1876a0ec2446c1ad111a0ef458d49c98c5a41121d4c74d0751049608f81251a81048e0918da893832234206497987aa032c398493d927a01e403e89e2927b25e403f893c93633c444d849b787862aaa4dac42f01e526be209891a9353165454149a392c622823cfc9770f3e26124cfc67903c1265e4e28d7a8a1f111c224850e931f006c566498d9312262e3c98984816f0bdc05b8fb092c7199c814490980de24224b0c011184d257620e891a92ab02ec17589b880d7046c845406780ce01aa2a1c04717f111d64bb807d1685019602388a9092a150c052806508e925463cb82f5128719bc1544941860a3702370c5cf0dc124ee1898fda9273173c7dc433d867a0562494c337137d249e18282fe84a7094c58e49238cca3c5248ecd9513dd246e48d8ae916ed246e3c6879916f1243e40e8b770f362d323c7c9170f3e24c216dc0af05b513461e382e10792277217fc2ff0f1d057626885e302ba07cc21481e0921b295c3c68a5892171e544ef490994aa23de3cf8a428eb71d6c5a2479d89820b6a07fc0ff083a1e72474c7330d11236e3cd8c148f3b290c52b879d14a9235633d86830ee508fe219823f04861ce4154481d8f3e417a152c81d054913c602384f0916f22dc1d745118a2215fc52647b1809a015427645d38f62174a042c02f010907e60fe81f881ff295c07f8a548e0b28f451d8a3f10fe05e217ec2fd0e09231609080d89187029405385bd203d22ee2da87728cbb01ec554447d80f62d6a02ec1af02e1010632e804104d2017423e8ddb18f5019603288ba9153125445448bf8cd60bcc3cb42db8076415c22740d980760b6c260843d1e56036245dc139014922a633d829b1ec9))) (q (q (ReplayFast.packedGroup 6 0x81451c89f9133617a4525402f800e20b41058205016a1d7c08982c1086a12cc06e8373025e04b4207841d14ea2cf45bc89ef03a202a43bb87fb0fe23bdc2cc85ad0a9217bc2cf865301923d14325855f08b200bc058865901aa1f14421885f089e01fc23d857907b104b609780dd000e03944168205016a0d242be83d70e7623043448755025904be003882d041629aa096c4cd117212c425082bb0c8d03fe2098007105a082c53640f788aa11c206ec007105a082c05a841d081e29b42828972819329cc5d640b5800e0d24220820b12b90236717838107060dd470f404b8caa1e72013c5c120860c02007c69516b5001e20a8007016a103c00781b704660d14013859907fd009e20780b5001e0d140038441040606dc0468a0b0b6a130c1198027025a012c83a90770e6a0bec7d680451dd206244068029025e1b5a05ac08d001e0d1407b8440811b001c3af80ff001e06dc1198373068a098c21a81ad0d0e16f446b85ad07ae15242f782f9164e2d644c2892f126602342cd8b3d03a6110450584c303f62674300819b11a21fec3fe87f110963bdc41d8155019212241a780dd16f21ddc3a785790faa0f9c1d3846d016a283a06ec93512621d4c3118d9b109222846bd86e916d502360038413001e06dc0b0841101fe08cc1a2868711ae16b42f7854907ae06b43af837304c610d45938b59133a24c44c28935125e24cc5bc859b03a2066c575874f0af21fec3fe846d0fe23bdc41d80c909120d3c1d383ab02ca0f74124883f10422eac3d0808d20a9001e20a80dd001e0d1400382030881001e00781b7081e066407f8345000e16b4132841d00961c9c4c387af0fee2192003c40f0332037400781b70466001c1a285ab0be606141ff823b079a057a0ccc00f068a0be406ec199001e0d140dc80dd088106e607f800f036e08cc0038345088207ec4d7857d167a2ddc5938a750e9a066c7e687fb0ffa3bdc41d81b90a9a16c40c18c8307322c5439e834f033a0eac7ea8249193e0a7a0dcc74d04660d142d685ef0b3a12241a783ab04920a7c5d581c10d5d03fe0db800f11e2103c07f81b9037e058c20a812c837f003c1a280ff03721104104899b040627e42078a39036e02a43fe8edd0ff63bdc0ca894b046639045228ee90d4a292c1ff82a90b5a1c9c24941b98372106453641b994aa03fc207894b036e003c1a28a3303721104107841f14bd06e651c8233068a1a1c46b8a450b5a149422081fb20d627e207fca5101fe295c2078a39001e06dc119834514661d340dc899b0b520f040cb8441040627e40ea80a920561ff40b1883b1e720e620dcc39b01fd06de0078345037e103c19d81b70882082410181b912ca107420a8af116121ddc53189c3175a200c46c85b515da1d3c3c386e316121ffc3e889c30aea1c0c5808a4d202e142c4238998837310540df800f068a1104101833b081e06e41fb8a688373003c1a281bf0882082419d840f03a2349c1a881ed0ffa3b740dc81670b422b6c2e28ee913322cd20dcc00f068a06fc22082090676103c1a341b7882a0d9419d840f037e003c1a281b713862bb4583896515e206e420d8a628373074c2d483c11f9a194c3fe902b0b5a3b7441d8163206a06e41d485d515fa01dc1248ce91efd06de0db8441040626945328a7714d2059c0cb8804836f349c1a88ff90ffa3b741d981670b422b6c0db83f48767272c4f8880113a50d461fb89708677103c0df800f068a252c5138a390676266c51a8441040627e40ca80a90ffa3b7441d8351082a28ca1a8c3b306a239743a586bb14890fd65b28ee916b50d961cd81bf881e29ac2be8972825f1afc0974185830a003c1a2844104063dfc2d5854d0466180c1ff8ee908ba202c4898233068a24b464f81bf18cd057e2a6823307322c54277815f193e24b217dc7350b6a08cc30183450d960a743b4831710e213d417d84a11dad04b62da84c314160d141198399162a0d9401080150052191c15c84f505f61284075404ba0ea003c1198345025a12fc1fa804a84cb08cc58a8a2b0d5e008400a8c9704c91166300886d01510ffe2f985ab07fe004c22c44c38d363d3a253c8410ee50ffe2f98603094e17843f043fd888e111424b40918122302208dc11b1dcd0e6e007833b868a0be61048440825b003c119839f073628847d6812d1765064600a8b14825f0be42509032825b003c119834518fe15946068812801f1054007882d141a255c549812d0412080c4d98a5d03a210742078abd1532187457583f70aea1fec5458ab10fe229ec26185ad0b922ab2096cab7149e2142007c415081e20b400782030412248420e812d06760ffc2a28079025e29945348333032e0ef41fb81d31b0e298c0538a7b1dd215a2097c079032a2eb43fe87ff1dba1f4440885ad14f63dfc1fe850903222bb41de8333025e06ca2a2c94d12e225ac5188c1114f90ffe3d78987100e06540e88bad145a223c3fe877716523b742ba83bd039a39745b686e3202e2d6a096c2030412219449f89d3139626944f98fcd0aea1ddc0e687ff13d61b8c3e884c3202e27a41ff89e4801f20b400780f78836083a06eca41041d003e20a841d131a246c41681fb1242103c2be8b3d16f22c9c53a892f1266074c3bb83330bfe2bac0e685750ff61ff43ff86e30dca1c045b587f10fa20fdc58287810b5a) (ReplayFast.packedGroup 6 0x134c0ac4345868a05620bec2c102f90e261c48158840308040ac425584aa056225fc80f02b1039e073815884b70b0412d44b7858223d2257c2c10cb5128616089b889270b0433c44898582362a23dc2c10b7d11c6160886888db0b0456f445d85823f2222cc2c10f2d11261608f7c888f0b043b6444585824062219c2c120c90b0e16082c2883f0b04802441985824092209c2c11f79100e1608b1887ff0b0460243fd858220f2070c0e102b10bd616082f487f70b042194093812605621fac2c11fdd0fa61608a4887cf0b0452343dd85823c8a1ecc2c10d910f36369815885ef0bdc0ac42f385e60562123c2c1048d0bae175815885e30bc40ac42e585ca056215cc2b902b10ade15b815881bf037c0ac424185820902121c2c104850afe16082be878f1b540ac40db81b605620c0cf7f118e244c4fd820d030234c21d9c31f0edd043e0878ef0875717fc3a781971b3a39021d4c72d0fc20562072c0e502b10e9e21580f286c31ab47748360873724f44d843819b6e36c46a180331b7104be09782d705b23804705855b1b750dd642782cd1c92384c2ad8e50825b04b4386412f93420b8c5cd412d825a04bc5cd43658d8a09a200cc019204d0d4600c88b6869f00644d143498032265a1a3c01911410d1600c84a0868700643db433b803217da19cc01911450c7e00c8d9e8603006427e416d803205b217dc0191035026600c809881c7006407140578032015a17cc0190a750b8600c869e81c3006407042bb803216320efc01903bd0a7e00c86a2851b00646bd427f8032202213dc0191b3509a600c86468057006401542678686082a007c4af0d26003a105c20b088109966b78e6704e639c2124c2e31d0e39b41398d76847b0b7c11e8d9104ce35fa11ec27f04d23a5211dc23b05be353c13f8dfc8477351c6e782731ba908ce1198e8d05963aa2119c2df059e39d2107c20f05a60b7c75d420f9d1a0b6473e4205800e1cda0ffc3fb148507ee1e382e1153d07b62de877083b3334c7b48c2483ab1a247ab818a839b0bc41478362837f006456786d90c821ae445041b59cf20b746f541b3800e05540ac41a78d9e2c82076c0070db9028605080e9922e01bc47840cf81d60bfa058c223043e133413d40a19206001c0ac840111e100a600c8f8e804b0b7473a401f80de289a00cc0a1126e00a405081a7088a006431f80250c7218c400f8ae10b563dfc2f98a4d0a6a14c41af88550dae2494470891f01d6028c46986911b2d00a60ea8919000e00a4570863f0c6202c2014c02911c203a448c800702b2190c05086310e7e18fc36f892501da033c47f8e0a805303a448c800715c2190c05086310e7e069c00c80290a6a375c0ec820b11e6143c0c485f51f361e8a074c919000e056457081a7003218fc31880e90a6a0764105850f09fe17d47cd831f0dbe3702074c8e11232001c0ac80a1126e2b8431f86310db2282447f892501da033c3b18dfc81631b6450440a195c223f40df88e5016203a405088f302c61114037816902ce24542b5890081d3237403788de814302c40df81a7088a006401486390c62007c0da80a101d223b447383cf00f206cc76e8897039a2294668818911de1aac4a941cd926a13e450b40e9803e00640df81b5014202c431f86430c8a18e4318806f11f601e407441b5816206fc0d386050032153c223801f039a01dc05185b90d4a0ff42848531126a13e42d1860d112e3b740da8193032e165c3ab88eb00de241a0e6c0b10c7e190c32286390c6223cc03788e301d3188405881bf034e111400c8029114a33440c489111ab6149c2fc852d1ab902c60038019004a03a431881cd03da0bf419f80b083db001c2f241cd803e00a400380250032103c27040b1848602c20dfc1bf039a07b40fd80070b7a069c31f86390c62185422086df104e02c44a884030b0242220fdc1ed000e05640e688f3126a0f5c0e18401120907b648c81d580de23ca0e6c1d5039a082457041cd839a084a058c15905fe02c46e941cd837e073431f86310dae069c0df81ed0a6216f400c8029004a18e400f81fb01620bfc20181ff040a343c3b982a90b2a0e5c0e44205803218c419c82a92112091c1cb89a883ff006400f8297014907ee0df82fd034e1124223831b063a141a0f6c1cd0c7e18c428784ff063e0c5436b82fc839b069c22284491e9106fe2de81a70032009407480eb000e07340df81d58c8607f456e41cd803200942de80eb034e185457041bf949a084a0dcc4db119906de7bf886f0e7641ca0c2c5f5137505963f6818500de05920ccce9704d236820c2ca0107e227fa0b2c3f715290586381870f1d9d057e0af8da705c6383a0afc2df05ba36b20aac15505be0b746e541559b7a0b8c71d412f858a36cc2ad8de2825b0b5c1668e250ab63a62081ce471c2606bc6b240ff8c3e0b1436140dd9d6e38ac2ad8ebe8193374c1f487ac816b3df435440b186120c1c146402f936e2562003c007069207fc05a8007105a0814105802f0162032453a8b6313de18040e88bad0ff6103c4b98b3d083a2de43bb80dd0b5a1cec74084b10d160aa45938c7f0eaa0734119823d0d561b8c373810316d5037677b87f11e8a12dc2af40d583a23f145d640c9816200bc003882d040a15f420987251b2a15cc3c985ae8163001c416820b14aa03fc0178007105a)) (q (ReplayFast.packedGroup 6 0x70427681f7093a22fc0f641f7843e176c2a685870b120bd411081ed05320d345a985ad0f1600041668525177a323c5368a8302d224720f6c035042d070600181cd0a72136c0e083fb053207b20e0c1cd09b6039c001853908f216142bd849d038207b64aa856483830dcc64d81c1059e0c1400041c19a3234f411882ef186d039e00181cd0a7216142bd80e70382136c2b28719093a097c00241c181ce00041c8800307ce17642c285cb0af613b401a866b117e10d424e40e78aa601442a681890006073429c85d90b0a172c2bd895509da15d4126809f0d3a127206bc035000101962c38589075e2fac5eb8bd117aa2f245f083a30eca0cb44b44035859a0b145e840338ee2243a001c033045e17642e5800309da15342a880331c2200d41308001039a14dc259854d178231546318c19015e035a019c0350bb2172c00184ed05e6087c2a8834504c2001c0e685370a7211e42c285890af6039c032890f1ae61a64019849c80cb15342a985870b1215ec0c48397039601940f6890e806b17642e5800309da087c2a88345000e073429b85390b0a15ec01a81c1093a1a644874035839a14e40038537042617642e5800309da0bcc130803503ee289c21380d3148507de03789c5169900d60038213042a087c2ee85d90aa6039c297802b03ee0312001c4b308f2087c2a9858900320b4c0478efb000e0bac00082f105ee15342a985850b0e16242bd905b072204c416d80031d962e9401a8cfc8007195400142db99be34245d88035850a1342001c6b50a1622b4458888b10be113c001803505620f845ce42d385d6000417b8007039a14dc29c84b308f215342a982151a7e00cc62e8c5518322e2c32a8031089e218c459850a8067085462a84b3043e15342a9804700ca062462d8c190c9e00fc227885b111600cc16982f712aa0bc46958c5d0002312c44e8bf085a7315425985d90b9613b45e082610002079416d4033800a00ca0e6c5d90b0a172c2bd84e509ce126424b82f505ed010600f89be806715342c2857b17820b8c16682d718ba0004625866b0816286c1838b8b17e204540198299069900ce5c58c550b0a15ec62d849d08fe0ed2002c54d1b8612cc0208955000a000426e866b18aa0b146258719117e073462d8b8b0066310a020cc3f0b5e165c00082d30082312a2d7c5af000b25540028c5c8083370c26d854d09ba12cc2ee85db0bb2172c05d8309060606ec5c58c5918aa30fc62f80411885170e52b8a330782266a2a2c5451bcd16fe2df85c1858a37ac37f8de68b7f37cc37e8df68b7b2f441698bc48b73160416e88730ec61d9c747456d852a001c2b6805500a204b42d641b5836a0b341658ddc8b631ef4389907c8b5f317416f8c3e8b5336841678d828b430e4463b441398aa30642ad8c6284cb342413a8ca0847b104c2f140758b1216142a980748247048c11e85a104ca09cc1678e6c8b47168c16782df1ce5168e75382cb1d1516866b782cf1aed166630480068b2f0b2c61f45758cd6014412143fd9a12343437a8d04804b0094166859884b7001c2cb825b0416370a12dc597000e02c447c829504b60ff435f82690cbe15d22cece0905ba3a422cbc267000e3be42cb4599859637622cbc0071b86249a2c6cdc302a916062c08e070ec637ea2c0c76115a9144e28982e3059a2e8a2bac66715a115161628df28a27144c6f082cf1bf9144e28982cf0ece3812289c7671bcd00960128de684931afc20c423b847608f412441c79386259453181c7160d13265578f950991111e3bd854486f3144c2e141ff880207fa02ec37900b908fe11f800681ef088c07b40b7809a02da20cc419000d0a6e4af80a0844b0894391826883df144c0f7416d814205b2032c29b00c910d650e844687a301bc21a89e307a228322b5c5f30baa24ac63a8ad91ba6009a2b2c0010a9f0b141678cde87ab10dc268854f07aa278a268c4371541103620683bb138222344ee4365933e291203ac0750055056e5318a8b138625944bc8b06824b2b241c6818b02b64122091c1231ce20b7c752412385960b3c743411d823a31b416c8c7c823b0b4c16f8cde82332d1428e8b428017047400581250232355208ec11d024507ee0fd87c686ab001c5e18aa0801b222c3d9835506ae003431382b085671adc05982b2824b049432b800a86772e045c185e2824b195c09240f78cf60d9202bc0f70aca015c19d41fb86e613440fd45198a321f3478588751f05151630386c11fb5114e21480f28383070410a4119823e04646a4411d823a1512091cdab024e048a06bc03b000e114c2ad88450f96035c037894889b3136446745658e6615922b4c0471032091a2a7c9f71325102650f806f15dd1016204806f0809151632b8dab022a37c229dc665088a107c17e45258cd60daa287c38f07890d8640b836082eb19ac0ba450b8caa1ea21f2c3e509ce19ac255836a86c30d8452143f387f22cf21b0c3f314710b06160836082eb0b040ba41bf858206fa282c2c120c50e5616086da82b30e540ac4027804e056205ac2c10169032616080c8803300640ac44ff901a0562003c00702b1010e160804289fb0b0456741bb858206ea27cc2c112c10b9e16082e686c70b041b140b9858202e2077c2c101dd13d61608f32847f0b0411f44e185823eba240c2c10901134e6418158899b) (ReplayFast.packedGroup 6 0x13c401581ad01f6345c6828cf31816110c01f843707c202244b640fb81f6041e3858cf681f7001c2c285870b1215ec1f0894701f233f45aa8443007e022207cc437050e2a52044c1530156001c10d901b104620d43ee87a7111205c407c80fb074201bc5338b2f0112041a0a6c2c505ed04fe2ed85dd000a007c1c980f107de0004073804700120cac00185d90aa6161c2c48bd517ae0bf401a83e1086e03b40988a95031a0d4410e83ae81e3039c0028009003e19bc00185850b0e03840788be5049a098471882e7052204e622e868c81e315442c2857b01e2125c07b86fb17cd03c624a870b17c1039e0028009000617742ed85d90b12172c77d80e701c22f5c5de833b050a10dc0d78d7d17ca0b6400381311359039e2ed85dd000a007c1c983ef0002162477d80090bb2172c162813101ce2f545eb8bbd06760f8414281af1355039e0028001058a0bdc09882c5000e0cac020c70f05b5007e0738041003e03840008ce7000a0b140988007187a16240788bb91df6344414281af086e26b2078c0e70082347c00f80e10002339c16282f71a7a195461e803f08f2087c6958c17113a208c42f844f097634b424a870b1a6d039e00f80030b0a15ec38c82f1093a04fc6e14041803e0384002800308f201040ec8c2519a6096401f88450f7e039c2b28dc30922044c08d8263013a04d45cc836917f9039e0038c2506e615345a5879b05dd010600f80e10002001410f82c5000e04c402080e7179603c41998aa08237087c2a985850af6126424b82f5011503c64ab833112ed039e2a985850af6022c24c81450825038600180f08083001409880408117022c0704041800e15344de8178803f007c2a685ad137a294a00fc57b0b0a046c24e8665000a000c23c80e7008211e400180050af6161408d849d0cca126409c81d90296007c10c82e5000205cc35a814f036230bc5d281e5129604541888c0681cf04e40ec8beb0296007c073821882970ba417982cd000104e6195814c8237001409c88bf0296046c0ec814d829a00245f5414b800a04e445f800301da15340a5814d137906360048bd7050e09b45f0827d179105360ec8009008104e600280030a9a007c003813900de052c5a58b45008215340378b4b00120764066805b029a25da0b2cbe503ca30da09cc54d14a6001400f84790432039c02080030432292c02d84c1092a1c1c68b40e79a3e2fac21e86550982002416881d905ca000200fc01f0236086407382e317d5046e2a68a52803f15340a580e70b5a007a073c21905c601065de855b17b5007e2a689bc800b15342c3857b000a046c1178041008e007c20183ff0ad20632016c5dd0bb2154c0458139018a00aa00fc04115ca15442a685870af600b4002822f000e01045728047000615342c3857b01ce312404f809d0ee2007c4158165144e2bcc49487cf1779007e0b2801e81cf001408d8041008e087c2a982fd01ce023c0f6414b987a07945f540e78236001417e822f039a001c2c2857b00822b9424b8047043e154c2c381c102961dac073847303db0adc01540e78a9a039c0fd8d10838308bc0208ae50382001408d81cd0e163172020c1ed000e15ec2c2849d0cca164c11780410a9a059400f841315e901060f68007008107b62bd8585093a1994117811b000a000c2a8854d08e200d435280010e8a35f40c6c12f105501062bd8585093a19942c9822f0082289c0b2c165187a0e0c6884165870a0e3c6154041800a046c11781cd0af6161424c85891df6059423c854d0b0e01bc020818d0ede2eea020c06f045e162477d857b0b0a12742a68261000207b402082930d4a0f2c1d88bbb1a2107b62ee85db0aa2154c1f7842306d90596108853d0419010603785510a9a154c1b7816503da010457a840902d20f8461441ed80de15341fb8337139a0f2461541799a1605e20e6c54d184a2f440ec8ce7071e0794511418d987a2ee468f8beb1a7a0794462411b8a9a154c4d380050b0a15ec08d849d09321994222829905ca0bcc0008173205a001c0a785510a9a161c2bd820d084e1d1c3b781fb1856143c688417388f2012e5e08c5d18aa306405781e50095046e00284790b0a15ec0238ae5117e0fa414b8497000e0b942a18245029a0004324817302362f0462e8c55183202bc0f2879c8237161c2bd820d0ee60c4c216811a82e7011c00285dd07d20b9410f85d90aa6023c01583110189046e2a68ed107fa0eec5dd40058b0a15ec0b980050e320bc41f4849c800b000c2c2857b000a001c282841f0cca127404e8dc2800b408c0268003043e16142bd818d093a12647f3866505261a9420f8005026a036c03a4005a0a215342a88745000a1c3c2a68d3d181e046c5d8418da046000c2c2857b15ca125c0a08dc3039a08d42c9854d0b0e15ec0e080050ee206345dd83351dcd07362c2857b15ca125c0a08ca7000a408c65381c1031a15342c3857b0ee6039a002c54d184a076400241c18a9a30cc69b8d17071e0c920c6c70b1a79039e5e58bba800b339c1c78b028007087c2a685530b0a15ec0e685390a6e000c07381c1009a408c2578505083e199424e847307d2027c015818d017600040f685ad042a00120f6c219059207620e0c0e7000617642c285cb0af613b41ff8047093a11140f640e78006073429b85390bb216142e5857b01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x16142bd803b00b212746208bb680b3087c2a8868100da09f413486b1086e01ac1f0805880d72e74600828500d50166156882510a6101201dc21f0006001400f8397072200c4098803d01160a9c155837308f2339c6698ccb17a21c7401d83e1013a08840368bed04fa338c5fe8059173204541598823106a1eec1ab8085077a020a04ec005007a007c1c88ccb07c20e5c01881310bb6177415383ef000e161c2bd877107762cca045c0070b0e15ec0458771013a0eec0558117154102762ed85dd054e0fbc6678d0519d632441f082711531022e15382ab000e088402f849501162f5c67e8d1119d6324468680af0886196438e86b70d0a20a4359408b8156022c04e8bc88157176c2ee82a707de332c64483e111d228a204ec5db0bba0a9c1f784370116323464a8c9907c212f4596408b84da134202fc05f01132f5c6678c9117423434057826f0631017e003808900be2f52044c5db0bba0a9c1f783e1011201bc21b8c891451022654a8b0b19120e8c1428b9080bf332c5ce8c8d19f2048421b82a0807b001401880870262007c1c8800308f2087c2ee85db0b0e162417882e505e600041f7805f007a0ebc0448d0919ee2f9465083e107462c3c546805b04e612545d840898b0e16241d780890156022c5ea809d179102ae6778c95013b0f84144408997ae022c67e40738776278c031caa1077e2c7202fc005003e0e5c2ed803105e617741c882e507de0004178847900e6017c03140738b0a15ec24e801f0062177417282f100a2087c2ec855300d200ac18680c480bf161c2bd877100be022c5f58bd517ae2f841f08765167d017e2c38589075e15ec3b88d1f19fa33bc64a8d17006f0e8c3b28b288063001400f8391072e16142bd803700ca127445f805f05c6001400f8397072200dc032803100c600fc181800080cb199421a4063800a007c684839119ee32841d185870b120ebc1cb85850af612743b882311a5e0a5c1328a9080bf001400f803700620e4400185870b122f545eb8be5007e000418183af17920e8c0d340378062007c01b857500bb012c5f282d917a100de2c3857b000a007c1cb80370ee2161424e8031006a00041c88003047202741488065009604e4126404b85ae0b8c66f40378062007c028821f0aa20bd4332824305260a7c01a8001006e0af403a4037806a0c6c0004031803e0144001821f0b0a15ec01880370aca2ffc05d811b026a050403a849d05260fea01bc0030b0a15ec38c849d092e05046e14031803e16142bd857500620a6445f849c8063007c00185850af600c424e849704be05045ff8d1a8063007c2ba8003043e16142bd82f504420a4c24c8d7d016e0ca200fc005000617742ed85850b0e16242bd801f0cde0e4c0448037093a3bec018804b01c21c641b1800107de15946678ccb05261a940768d5707c20ebc4e883d31399012e01880890006012c5e8803505c600046be8cde809700c400f80370af6161424c849d0cde000c14c804b069a053c5e082e302963172025c031000603b421f8940807f0b3c1668be4806300140988007003e162401b8efb01120e4c1b985dd0bb600c40708c2d00020fbc6678c2519962e646ab83e1139a26ac03783b701ce0172018c589006e3bec044800300620b941308ccf184a334c66f8bd11aae13040f289948063172c2ee80050262001c00f8589006e3bec044839306e611e42ed85d900020fbc01f82f301f22f545eb8bbd06760f8401881af13ee03c201fcccf184a332c5e88d5707c207944c840378112001400f839306e617742ed8037117e333c6128cd3199600fc025813104c20bdc00083ef17a20f840f280f08097007c01b88bf0cde000c10f85850b0e0b9c17a829108ba1a341268001006a34ac19440378112007c337803708b2337c2b282e301c22f4201bc089000a007c1c98373000611e400381310096000417280e1199e30946698ccb19be2f440f28037098210f45028a3d10c20f3c3eb8170809711e4002801f011204c402383930e4e0dcc001821f0bba176c2a3821b054e0fbc0258c2d1a56333c6128b7f19a6332c66f8bfd02a600fc22183e10caa02cc0398823106a217c3d3888906b61144227806300be0e9438f85590aae12d42e381e301e1012e2ed85dd054e0fbc003837308f20bf407c8bd517ae2ef45ed8be507c200fc078806f03c62cb402580ab0292251a055c54d000e01bc59885531d922734047802b0156101a078c00701e103e62ee85db054e0fbc0038373015e03e46178d1919fa33bc0f280370d6a0f841588a3713fe208c1e7824a81f317742ed82a707de001c1b9803b0116059461b8d0919ee0f84078ca3713fe0f3c1db817101cf00343ec408b8caa1304168843c8113001400f839306e6087c2ee85db0aa60cac07380f100020fbc09f8d2b029a153c098808b0112125400280010656153c0038393000603e41f08cef19ee30046788ceb0976047c21b897481f30014000832b0a9e04c400385db0bba0e4c1f7800301f210dc67e8d011806342425d896e81f32a54199896c81130cac0a6854f000e02246198c2b18520f8407c4089843e34ac04480fb020e33ca07dc0070b0a161c2c4857b07c203ec60580f916a903ee1f080072036208c41a8815111203ec07c8137192103ee68283a319390226003821f1a56011c2a9858500d2) (ReplayFast.packedGroup 6 0xc64985850b0e15ec20584d5093e00341ee80350522093418e868c801b15340018c93000e15ec00285870ee23ba44874005801200142a680031926087c2a885530b0a15ec7cf800d0b420dbc7b1803b081613741108055000e04c401b8345003e0004340869907aa022202ac5850a9a15ec001840b07ba00d434e824c8077154c0028009001a000c02a858904a200ec17583dd072a0c6c12b403b8006094438c85cb0af6154c0028551001200341b7854d1f3e16847b1848d192617642b280070262056416d801f0e2210b41068c56803f333c6ab89fc801b000c246854d1926161c2bd835d08923c1c003895b119a243a004c0050a9a000c2c285890af63c3c1c8800d1f3e3bec00f80070262002402c840b05e20942004c54d0006324c09880070b123e7c77d821f0aa2002401d84dd068a2f5c34c840c8077000c01b854d192604c42468f9f00aa19c410f825101be00ea02ccccf1aae26cc4e583b713bd00ee01d86990a820c9c19180748077001c2068d010e22342201bc2eb04c2094200fc0051e1e0e442c480030a9a00347cf8efb091a154c2a883710ce2161c1ee895b0d3a0a6401b803b006a093400f40358a9a00042b284dd006900ee6ab89f11956103c01c4037806e333a006c0051e1e0e44001854d0b0a161c2c4857b0ee200341ee8fd50076341401b8ccf08161c1c68440378a9a0b6401b84dd1a11012e2c2857b0a7232ba01dc0030a9a324c2e1882b0076278c1eb8ee916ed00ee001854d192632ac01c83d7007605a477489ee807730f43b28c3280732c741e089de801b161c2bd8771000a3c3c003813113c600341e88062801b15340018c930af6001478783910b0a0034667840b05e2012a006c54d065600245eb84dd09ae2a8a002c54d0006324c006832b0072001426a803b00b2016c68287171a01016e2c2857b00061534649800509aa003419580390076016424f85870ee2001c03980070262027c1d8405984c200042a680031926087c2a88345079a13747cf8221053e1a0402f403b8a9a000c6498039000a087c2a883450b0e162412e83ae800b00ec2ed8039000e1774675804b05d6001400083ef00de01a2025cd09000609443838d04807715340018c930072001c2ec85870b9615ec01d825109d61dc401ec537121d00ee2a680031926176c01c8007001a01542ee855309ae0bac072800107de10dc4bb8a4316660fdc1f083c519e20e74093818900c22e7201cc00d007200b616c802c8073000c224839d07ba003419580550a9a324c2a985850af6137426a80350002093434e849f013e062201bc2d717ad00b600183dd065601542a68c930ce2087c2a885530af615940258be509ae02ec0158091003f03dc01c400d800615342c285870b1215ec00f800d08920f744ad802d081601941478d0919ee08c41d7803b194100b6001801f001a0f74131844906e611e42a68ce7199e332c66f871d09ba00d4000824d0cea1a7466d87650c9a1a5c76c872a801b17742ed8007005a339c6678ccb19be0e14130800107de0f845788b33080a04c44268a99076e0032016c54d0bb617742c285870af6102c17882e519ee094400083ef0ee208c41f08b3e803f15340018c930bb2161c2bd86cd005a333c01b8007003d00de001867108920b8c032845906ee2f5a016c0030ce2161c2c4802d08920f744ad803300ca11641478377075e0b8c5f58bd517c200dc5e4403b87462ca2019c00307ba1b3402a854d192619c410f85510aa615ec2b2804b17a2135c05d8cd70056024407b86f919c500b63668439000e176c00185dd005a332c018825105d600041f780688063339c2c3857b0ee2336c3b28b4e805b001c2a68003192617642c3857b003f0bc41728251099a00ca002c5dd0bb60bac00083ef07c228e2001c4790bba176c001800506e6007c1c88031000e04c401e802d00b200ec6698ccb00b613045e882eb00020fbc1f08b33153210141db800d1099016e5a2806f149500ee23c8003000a0dcc00f8391006204c401e802d00b2001c02d82eb000200ec035caa100de283201dc007050e0a1421b8b45007633bc6798b9d09761254678405b886e1b345a28aa1050e0a140358bdb1a2e2e9424a805a80d712ec2608bdf17c212545c04059800e333c67e8ceb007600041758bd709822d14556806f065e036201dc3e1080a0f6c426402d805a0004002801f072200ec2c38589062e0eba016c5870b12001400f839100760ebc1d0803d006204c41cb805106e6087c153806b00b234446848ceb0e3a0bdc1f0802d06ae088441b8d0d104a1d72035cccb07c20034426840480b3176c2ee8005003e0e4415383ef007600c4098800700a2087c21b805919ee0bdc0358cf3050e2a82035c2a70b0e16241d785dd0bb2154c1108cf906421adc062835100d5016621b800700d100ee01e80050062001c00f83910bba176c02c800107de00ec17b8cdf1a1233dc21b806987c22cca02cc03d000a00c40438131000e007c1c8805104c2337c6848cf7086e01641158ca080b315442a98092807700f400280310262007c1c8839700a2000c10f85850b0e16242bd82a70556022c01d8cfd1a2233ac32c802d00da2d541f1875f06fd00b62c2857b093a125c01680690a96314201dc21f0006001400f8397072200c4098803d01160a9c155808706e6)) (q (ReplayFast.packedGroup 6 0xb1a030c06f11b61cec1fb8af880bf1f0c3ed405b819a1b9c241870f19990166575819b06f901567748f5f0a5a3dfc7f2404d8c9622047a2404b86620ccc4bb4049843e088c04d404189b63be201fc7df00de226201ec5df0b9e174c49c402f805e00f44be807913cd00f601783c300fe24fa01bc757117500d6332894280670b7c019830303320a0c1358d7e80670b7c165822704660a0c6c2402d89262c52014c275051635b2013cdc3000d003e00785a8802f38dc6e14001883a0004013822d002e16d449d85cf0bb6177c3bc822900123c0c309873b0e720d341a0843106220c140198c2d05e6133401a40098ea61de43bd8028800308b400b80010b9e3f6c004801f8e6a1ce41a040098002173c7ed801f045a00b40048433063a0802004c001003e173c7ed8009063a0bf2005c00b0c1e12b2004c5b50ea61dcc00085f5004e00b411685f314c2173c2e8895507de3f6c371841d0d4a1bc401b806f0bda0022016c01f0002173c01e8fda8003000400f802d007b0c7404d4001805a000478185b5083a009c11680171fb610c4019403b971a1c540b040359fb6177c01380170ea616d416a877305f60d1c33f901280671dec3a98fb30c0e08a4146803f116900b62da87530ee608b433780011e0616d4309801f004e005c3a98607005a1a6c352834704f60c7417e804d1db600cc0ae853e80672934075402d805a08b43378017003e0abc21983890c6e0c741a3402d845a19bc00b80010b6a184c781801f083a009c39d8735072e00b413487590cf619fc53c85df114e00cc18d85070a7e25542764033845a005c33787350b6a009c20e801f1e06184c0008397005a09a433d84310c0e19f434082fd009a08340d0819d034600aa016c6350ef6111c1a381f3115203dc17e804d041a0be40e44001803e08b400b8551028e3d9c330804901ee164c011856502620004491401f806600b42da801e806716d453f402d805a00ec18580330b6a00f43098f030ea6107401380170c0e1dcc01a853f099e0c741f68fdb069e19f40fa803f845208340bb819d037a2c5201ac0170b6a1d4c3b982e1006900ee01985b5007a3c0c01687531d5e1074013822d002e181c3b9803b0ef21dec13d82fb057619f41578c8b032607d404088c3041a3d8c01f8aa112ee0ccc02089f5147e28ec03e85188083267c03e8d5903ca352201fc06f1796221c506806f007e0edc519403f9b0e01f41b2403b807a16d43a987730c263f6c454803d1e06005c2da87530ee61d641168fdb0d720a3421480e30862184c01986071d5e175c26c86771dd2073c11286e3083a009c01f83c50b6a1c2401d843b041a07245378b4703263d0201fc41d004e25940698976807b173c2318fda80772d0c1f88b34806716d41168017028e2354127402d8b6a1d4c01640318b7a0b5c16e8c6c805b3abc0df40278062009c105802c804f16d444f85d7006208b430385f31efe1cec7c28f37006614d4114881f0ad60bf47ed80270d8a061a016c4310b6a227c2eb8031005a23e404d80330b9e00d618e8fda806716d478181450c2500b61d685b5113e08b439380170ea6181c3378033063a3f6c0a383470b9e3e1479b8773116a130c3478193006a01bc016403593c2292c529887f06c900ce116866f085e16d444f85d70062005c3a9860705fa00cc39a83410ee63f6c0a383470d3601c42e783291e0604ec3094033809a0eb411687530b6a181c7a88ca7095e18dc06d8033040e226c7ee847702d900ce21480350a7a00cc01bc1a5148500d61168ca70b6a227c6498429075a1c9c3a98f8d027a126c01987730d1e00da019c42f075a16d444f806f006600d40cd8195138d00de0d28704806b01bc7fc89f70ac22d2a016c02d00663fe42b089bc8067131453840318b6a00cc01886128067053c78180318b9e24ea016c9ed135a275c4ea886713b1008e36286b9013500663148d610dee358a00bc5b5043e088c00c8ee90bae0bfc04d8017028640e200cc223043e16d400c80b10136007e0dc85d6803316d400c80e8802f088c10f80170046175c067401981421904111821f004618ec3198753000e3d4c0df83b906920bfc1a584e0801b253c52d80fd154900265098a3c800b276c5a58a43168e0d944ef81690e5d000e00187850c35000e3c28003000a261a001c003127d001600380051296104450c4005931600142da894b12ca25340048f7f1d021cec284896b12260aa4575844b036e115434787fd149a25ec42c89810b4e33fa004c94b0b6a260c2a4859f00122934774898112f611ac2bc8f9312d500264a5898302d217bc003908701a9001600384011295000e0018a2f1315000e0018007130a082471b80ed1b86421c670897e80070f5c4a540018a9a000c6498671043e15442c4800100123e7c246800d000e00143a3873f072e04c434c8a83068a010400f400d80060f7402a8299005a00cc66f40098002153400186710aa2161c2bd87730e7d00162a68c930bb216142e5857b08160bc427540018a9a000c64985850b0e15ec0028771001a00040038009007a127a004c009000a00342e58001000e15340018c93043e17642a9848f09d634ac17880190352023c2c3857b0ee22a8c1ea83d100610006001854d192619c41ee804b006a00042b2845906ee00fa01ac955060a0172006c0050a9a) (ReplayFast.packedGroup 6 0x16e45834033803203b4333845b1c6e3ba4133820303160dec019852d12c6071a019c43f003203b42fa865f0c2615ec003860300da16c200cc62f0c5a18ac20e8267000e00cc3318661122616b404082030412062c04280c70926370c7748f5f00861bcc04388330d420db41bd8a27138605a404580890031022e0018966811317bc0b480d4810f16b420e82670f5e21944c3890d0fee1cc43b18125160d02160408083887e23e2040c267000e16342fa86170af60202019c62d083a001c13380871b8618ac04280550de6020c1048ee90086124c3e1866d006608cc107833f060610546ba9083011a2a2a019c0070e2a1bf43838b8d1d9a38d47488da308fe00cc1c5833f150d02160038673010a099c003804f1b86032478084d70b461c4c119408384ce001c0418673010e370c26f84d70c31021e04280068107001c04180858fd20bfc47c800706121bf4383859c8107231c13380071b863f0c3a14081800e180c036860880ff16440ad80dd065a251203ec7b9121a1d8c2008b0680f708243a181250b5a080c1338007091216e40ad8a2480f312ac3d840738dde1442038c3ed047901b631684190182030c1f685e3083a1e0a032c54505ae1f02031c2d70b81018628b85710e761f0a025c013049215b2014cd75050200a2022cb4d0a522d340898a43138a276c10981d1033615cc36889df03862d2a004cb4d0a52290c4e289db03a217ac074800913c203f420b86e30dce0d4c0228b1d033607ac4558f0b103a0d9444984290ea63f6c170900d142a1e945a54045801227845218b4d138a276c20b86e7085e0d4a004c009136a2c72004cb4d148617ac0048b430bf6224c78589c515d6276a004c0f300c2277c2dd846f169a14a452189c513b607442f580e90de23ab45a280cd008a141c07a84e902560ccc550881d00123f6a022c06113be11bc5218b4d138a276c2ec871b163a01143f78f0b1f9a114c599404588de3ab45a286f10212290c5a689c513b607440898f4302c601140258af8808b290c5a689c504260714074879913c641b402284fa80c32d342948a4300b727142b989da80a700044f180530ebe236a029caf91486012e2148358808b025c015403f81e6001603788db0b6a014c5a5800512ee227c5a2803f113614f47f9890b140e07440ca804b01ea2eb43fd87fd0fe23b747a28811018e0344022404b80de00144bb88db0b6a227c01f804b1fe6281c44d890b168a3e5c3ff887916a214344f0404b9f0a1734589403f80de236c2da800512ee227c5a2805316962d0c2cd844d007e375c29a81011216281c0b4855f03a2065443e888511223c2c3d580c701a23e5c40880f5008b01dc19e8150807f01bc0298b4b11b616d40028977113e2d142f78353089a146c4f088cb08d61b9c43b88af10b21c1c2aa400580de014c5a5854911b616d401f890b02d2167c1a98045168601845a28a4d000a278423583ab085a2c72022c35300de014c5a5803f1216044c46d8ee9168a148402289e100b6281c02587271d92074c2138b328097278425281690bde01bc02580631022065c4198b1c80c7033429087e70fd6215c3e884cb0e1e41a2025c06f00ee01e455086a50e8238cc031856e808b209c087820c807f0d4c46d806f00a62d2c03681130b6a03a4025803f03fa3cf42308ed303f23f442fa80450ff2026408680a4807f01bc0258b430a4e03a446d8053169601b408985b500ca2d1422f80cd089a01a415a81631542130c01f83550262134c038872717c6026a01fcef9007e370c700407189a60ae4146406580de281c46d85b5149a0192025c0e900de014c5a5806d0226236c2da8ee900e22d142e6852100e6281c02d89e10b063bac298846f202e2a847fe83150096411a039c5b503fa11840fc8fd120da0114082406d80de2be40368b431dd22d14066852102de17bc08988db0b6a2d4403981fd033e07e4087857701ea2784550850d009621ec3e9812900ee3f42039c0710b9a01bc5a88ee9168a0334290811311b6281c0e8805b03ce27843fa85831dd61f4455080f5009604aa038c06f16a23ba45a285211e7a3374503805b13c101b60b788db0b6a01bc0368b450bea293479e8a0716a201964f0806510ba2cca036c52700d303342f881dd155e11342634061819a122c38784c880b306d437e802480a717cc46d85b500b236247bf88c700a63e1444f814f028a2b641d4405391b616d42f980591b1a36240298f7f00c22934698406180de231c46d805900c2281c0fe890b12ee17cc2da8d891b1a058c7bf8063889614242da89e100c623241b2406380de169c03d846b090a1dbc43587570f562c740cb8e4080c317cc2da8d891b1a3dfc463854d0c0601bc0f4820d030202b414d852b15f205ec0de8ee91172135c0ea84b1116a0aa41b6831f0d560e3414c80b5097d01662f9806f11b61cec57c80611666018c79e8f3712ee0d4c4ed8065168a108402c8b1c80cb074446d85b500de3ba45268b4313c2163c0cd806480c70d4c03788db0e762be4485816700c22ccc0508f7f0be6231c2da860300c6278466e8535149a2d0c4bb820d168a0e1c2f3807b03b603343bf8d431a9e158c37b87071b2e354433d827e80c7236c39d806f121601845998af91efe142437380631686169c23584f300cb108458e406380de018459985f3084e))) (q (q (ReplayFast.packedGroup 6 0x18400e800f0006001c3358243002a004c27e852501da006c30182030b6a17d477483b90b0e1af420781e0803b003c001823f003610fc17e400f8036001c00183dd12ba082400e849107f625542508dc3009e02f42fa84e50a6e00bc007401d92ba001c00183dd096e16b400e802307ba0bf42ba82c302590076001800707ba257425b801b04122d4c21f85ad000e0f7400e80070cde30d412180130041008e21f801a8043106417e401d825e0bf40289077048618b420c401b8036005c003800307ba37042ba8061000e370407684b71f8616b4161837480370c14220401792aa001c00d801700c1006e0308003000e0fec11f8491005e009c77480a7001d000e011833f003603b417e831d000e10748438003065a37d437b8df680170bf41ec860303c201c400580028037008c207804b003208dc11c833f08820824301841d0836105400385f51dd201d4021861100ee019c03183170546008400d801d03c20122010c40f0096107477485f50032180c20d821f000e2d4c02e84ed114e00ac01082bf06862722015c02b03560af464f80410765018e003840f067e106c20e804b0c0611041048019046e008c2fa8ee900ea010c308807700ce08e406b82fd00f20194010811100c60c8c35c882e80cb0cfc17e800701ae08dc11c821f005605f405f817500c70ca414980650b7e018c37e82cd1d4101e600d801d03c205f2033c98f014600740f0807101ae0bf45f480670d7a1a0c379407188f601740384077899e0f6417e404380963ba42fa8019046e08e40038f7f08ca0f92011c40f0096006411b8239067e11041048603083a106c20a800701720fd425084f90926370c05e81ab0bea3ba4021807708ca008c46684e50af605f2011cdc30bea2554301861109b614b42b28079052619f4011832880f30a8c191803a80ef1f2425b40758bea293429684a90b56042a030c40f009701840258a3880c3107400383f914d901261118071063601d2011c4f900923bfc37980b903be01e401140558c26051430b404b800e15f41f94037878a0694025402f806e00bc0138ee900a900de00b8006805f001c6e1841d1dd200bc01b8061037100de20e8ee9005e00dc030c5b500c100de003849309f21074774802f00ee00dc030c78d00fd00de46684d71dd20064301823f00c234fc1cf873901021dcc01b80290b2a161c2334081800e1aac31a8681040a048a03fc0271c6e3ba41cd401f81e61e3c48788831fb623dc50a801f00fb220c47b807b01e6243c3a9807d0ae63d5c4fb407d9106243c07985231dde0d9203dc8f7138a281a02fc0f300be1df41b0405f921e03cc3a9878b063a0d84079890f0856017c3a98f57042203fa02fc90f127603ca02ac65d1365013e80881ba805300a46ba804f0fc635c2027c28304ed00fe01f879480970d64521404785da2be2020c2bf0e420f643da40038006262201ac66700650066133803500823f0c00c80071b8603b40d94019806a01047e180ed0b6a231c00c800709ea012c29d84a68083010420e807a8083001c2008041008e38dc12d8a56808f010401a88c70032062c0929015011901060038401006a231c00c841d014213d41238241083e004c00a80470b5a012c18081f102d6040c1668dae806b001c01a84810032013c0208033087e0a52020c0350be6001c24085ab04ce10fc020404f806a082413380070926017c6e140418192410c47c40358412062c01a80410097012c00c8007048e004c31e8418809700640038241048e004c20f84490b5a0cfc0038249025d010600c8007006a0904123841f089208242d6841d04ce01042fa83e50c22012c2b682fd0c7a1492025c41f089212cc12380470482062c222828f094e21944c3890d02d2032c1c0404181da0cfc17e4035887e0064003804b0082012c0768ee9006a001c0dc84db0b6a3fc42c585b0809700d410482030032099c0038603023a032447c8011002a370c02a8ee90e8e1d0c31b87510b6a10547ae40358412062c1018267000e00d406488f9009e370c2fa8f5f1dd2012c7cc8ac9038d012e003826711f2370c2fa80c9002a004c04d811d0406180c077804b0d8e178c1f581e0809723e4102809a806b006400380ed006a136c020c033052900d60768ee90bea082413380071f3200d414a85b100860b043538681053900d600380338d7e0daa00cc0070032120401980350412062a01ac007003212040198051031e11040ab83e9031616dc0e5403380660064337866b0cca001c224848104ce01042d68dc300690106020841d00660064337866b0cca001c22484810c5a18ac7af8e370de63b442d6804b00f72844583404b83ae05ac3124041883a00cc00c866f0cd619940038449090218b43158267040608242d6804b1b863d7c77486f300860102025c007003212042d6820904061074019866f0cd61994224862d0c56099c09783e9006a3d7c77486f300833b44773807d038e075c394847c806b00d458390870b0100d609780350e52144c1848ed0806b100452b4033806a006600c89630032199c076845b0c5e197c3348e370082062c2d6820300663ba42fa862d04ce001c13c804b067e105403d849306d9012e003807f17b20a940254041803203b43338e37024a0102019c0190cce00cc71c8041803203b42fa86670cbe186400380411f86) (ReplayFast.packedGroup 5 0x273c01d40478862000a021c887008500262f98f85001100fe06484fe801f002c011800f0035000e001803e808b000c0294043800625da020c003023100f60018a128077000c4fb40398006205a01bc003137900d6001855c8067000c4f040318006276a017c00308e900b600188388057000c01b402980062c72013c003169900960018b4a8047000c5a24021800629ba007c51d001d007e29a85f509520614466857f0a0203d40998f9709ce1dd43fd401d8006278a00dc00313bd00660018b32802f182c00340138bfa000c5a14009800616ac2f988c7041a0d9c2b380088023000c01c400f82d201a2002c00300090036001806a801316ac2f98f7f118e01540a783a8800f000c4878003001e001c00480f30ea60d847d9846d001a017a007c0070552003639c800e800f000c00481ff000d0026001807d001a00241e3800f8006003c229800304a6005c00580f3001a007c01b888316661e2439d807b008a074c4a4819b0f3e1b44281851513c1003e0018017001603cc3c78425003e220c3c4827b02ee29e40088523133d002600780030f3e005c004400f8006005c005872701e60034072801300321cec00d85090a72003c00f80110f1224e40bb8fe3114e064200dc003001a03943708453003d00660018017001603cc0068007006e0e9c2128b4d13b6094c1878aeb06ca1fec2778ef708ae2522009c003001a039400b800b0e4e03cc303878f02c600f400f83a7084a094c5a689db061e2bac1b287fb00ae3bdc7c58948801b000c3ad800d002e147c5a6400d802e003400940178006242200ac00317b9004e0058011800627dc02d8882801b000c079800f001a000c0088949001e1d6c48780f302ee094c441851f00f641ac59940118006003c4878781006d003e0018452801b1e2400f400b8006290a003c0470007018413380610016000c003809b087e002c0018599000f000c0058007001a370c0aa800b001a000c0038dc30105003600680bb0032000c00384e1081e1054016400d9dd238dc0058003000e23e4243832b06060cfc183841b014e057c11d800d1366255c55881ef14b9002e001800f00c2180c07685f50022001c27e841d1dd238dc19f86ed0016009402c87130d721bcc296879080173ba427e86ed014e1afc01a8303001616e401488308023001c018829500da00ca007c06101da000c26d84e3000e006471b8f991efe14cc2498d3e8017258c1b54003803610fc2078003000e003c33282430026006c030820300220f7417a801d083218d43558cd10222092420e801507f6002a007c01d001e000c00b8b53000e0aa4337824300260084362803a803b)) (q (ReplayFast.packedGroup 4 0x400e85a50016010c01280150022006c6eb8033006a1bdc25c401180de00940d68e3f0abe004443e84251e1602a400c400f801a10c4001806f0016010c0098001003a011421780290e9a00c4001806f1e3e006c0ca85a5001200942a4801f1f821f94019400d8016010c2d9889f0016010c7f9800300de002c0218001003a011444d800d000600c4037801b03a2002401287310ec60132006c00300de008c06880310016010c000801d008a006c00780250ca6194400882550019003e001806f0016010c00480448017002c774800300de008c066802d001616cc2188031085e00a40cd81d1022613dc29080330de214c42378eed1fda03d47fe84a303d6380c3fd87ff10ae1f4426586fb0255002e001806f0226002c214800f0031002e001806f086210bc014803100020074009837900661bc434885270b4a17d4039852d0e9215fc23484290032280c2a48d2106be20aa001c00700161e6c00e80010005003e02183df007a0334015803900de004c0208047004200ec0178037001e0ad400683550262134c1cc87270e463b1c366809b007e0ae40bf8095067100be02183df007a00ac009806f008e008401d80cd007216ac2f9856710de24ac45e801d07521a441aa8895005e1ab46a6403b83a601bc0b18f4303ba1fcc0128edd0306) (ReplayFast.packedGroup 1 0x601bc00b8027000a001c218800b0086000c037804500021bac0044001800601bc0068013001e008c28d84310062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27653 : (runProg 6 (evenMask 217) (s27653,get4 s27653 0) p27653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,(R Z5078 u78 78),Z812,Z812⟩,⟨(R u30 Z1536 30),Z6126,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7018,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z162,Z3710,Z162,Z162⟩,⟨Z1004,(R (R Z5325 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1856,Z6338,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7434 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z4432,Z335,Z335⟩,⟨(R Z1147 u94 94),(R (R Z5636 u62 62) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2044,(R Z6546 u92 92),Z2044,Z2044⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z500,(R (R Z4887 u62 62) u126 126),Z500,Z500⟩,⟨(R u30 Z1318 30),Z5954,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2229 107),Z6812,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 (R u87 Z1609 87) 95),Z6180,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u49 Z2494 49),(R Z7192 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z188,Z3774,Z188,Z188⟩,⟨Z1038,(R (R Z5380 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1889,Z6386,Z1889,Z1889⟩,⟨Z2669,Z7575,Z2669,Z2669⟩⟩,⟨⟨Z365,Z4620,Z365,Z365⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R Z5685 u62 62) u126 126),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u56 Z2065 56),Z6653,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z547 107),Z4927,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,(R Z5990 u92 92),Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,(R Z5151 u78 78),Z931,Z931⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z6236 u16 16),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2517 113),(R Z7316 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5435,Z1095,Z1095⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7682,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z392,(R Z4752 u78 78),Z392,Z392⟩,⟨(R u87 Z1233 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2099 u120 120),Z6713,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z2994 u126 126)⟩,⟨⟨Z602,Z4988,Z602,Z602⟩,⟨Z1423,(R Z6038 u16 16),Z1423,Z1423⟩,⟨(R u45 Z2306 45),(R Z6919 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R (R Z5220 u62 62) u126 126),Z986,Z986⟩,⟨Z1779,(R Z6284 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z7379 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,(R (R Z4044 u62 62) u126 126),Z285,Z285⟩,⟨Z1114,(R (R Z5497 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1988,Z6480,Z1988,Z1988⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z455,Z4826,Z455,Z455⟩,⟨Z1286,(R (R Z5826 u62 62) u126 126),Z1286,Z1286⟩,⟨Z2178,Z6760,Z2178,Z2178⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z665 u78 78),Z5020,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1471 30),Z6082,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2326 109),(R Z6961 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,(R Z5083 u78 78),Z822,Z822⟩,⟨(R (R u30 Z1544 30) u62 62),Z6148,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7031,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z1008,Z5349,Z1008,Z1008⟩,⟨Z1863,Z6354,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z7451 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4506 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1178 87),(R (R Z5652 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2049,(R Z6554 u92 92),Z2049,Z2049⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z507 u78 78),(R (R Z4903 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z6823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u95 Z3252 95)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,(R Z5127 u78 78),Z904,Z904⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6190,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u49 Z2505 49),(R Z7228 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3799,Z193,Z193⟩,⟨Z1062,(R (R Z5388 u62 62) u126 126),Z1062,Z1062⟩,⟨(R u109 Z1918 109),Z6394,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u120 120),Z7623,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z376,(R (R Z4668 u62 62) u126 126),Z376,Z376⟩,⟨(R u87 Z1197 87),(R (R Z5705 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2069 56),Z6662,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2962⟩,⟨⟨(R u107 Z558 107),Z4940,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1385 u31 31),Z6006,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2252 43),Z6889,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3587,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5169 u78 78),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6244 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z7325 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z258,Z3861,Z258,Z258⟩,⟨Z1099,Z5446,Z1099,Z1099⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R Z7755 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z396,(R Z4759 u78 78),Z396,Z396⟩,⟨Z1241,Z5774,Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6719,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z615 u92 92),Z4999,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1427,Z6046,Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z6927 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5266 u62 62) u126 126),Z992,Z992⟩,⟨Z1784,Z6298,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z7401 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4143 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1125,Z5588,Z1125,Z1125⟩,⟨Z1992,Z6488,Z1992,Z1992⟩,Z2827⟩,⟨⟨Z472,Z4846,Z472,Z472⟩,⟨Z1301,(R (R Z5841 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2204,(R Z6773 u16 16),Z2204,Z2204⟩,Z3080⟩,⟨⟨Z724,(R (R Z5034 u62 62) u126 126),Z724,Z724⟩,⟨(R u95 Z1503 95),Z6092,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2331 45),Z6967,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),(R Z5089 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1601 95),Z6156,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2479,Z7112,Z2479,Z2479⟩⟩,⟨⟨Z177,Z3756,Z177,Z177⟩,⟨Z1018,Z5360,Z1018,Z1018⟩,⟨Z1879,(R Z6362 u92 92),Z1879,Z1879⟩,⟨(R u56 Z2645 56),Z7483,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z348,Z4556,Z348,Z348⟩,⟨(R u95 (R u87 Z1182 87) 95),Z5657,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨(R u56 Z2055 56),(R Z6562 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z511 u78 78),(R Z4910 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,Z5974,Z1341,Z1341⟩,⟨(R u107 Z2238 107),(R Z6844 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z5135 u78 78),Z908,Z908⟩,⟨(R u95 (R u87 Z1618 87) 95),Z6210,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u113 Z2509 113),Z7246,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1067,(R (R Z5401 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨Z2681,(R Z7647 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z380,(R (R Z4702 u62 62) u126 126),Z380,Z380⟩,⟨(R u56 Z1219 56),Z5711,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2080,Z6676,Z2080,Z2080⟩,(R Z2972 u62 62)⟩,⟨⟨Z581,Z4949,Z581,Z581⟩,⟨Z1414,Z6014,Z1414,Z1414⟩,⟨(R u107 Z2272 107),Z6903,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5180 u78 78),Z960,Z960⟩,⟨Z1755,(R (R Z6254 u16 16) u92 92),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7330 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1105,(R (R Z5462 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1973,(R Z6456 u92 92),Z1973,Z1973⟩,⟨(R Z2759 u62 62),Z7844,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z402,Z4792,Z402,Z402⟩,⟨Z1255,(R (R Z5788 u62 62) u126 126),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6728,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u45 Z622 45),Z5009,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1431,Z6054,Z1431,Z1431⟩,⟨(R u109 Z2317 109),Z6933,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,(R (R Z5290 u62 62) u126 126),Z996,Z996⟩,⟨(R u107 Z1818 107),Z6306,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7413 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1133,(R (R Z5606 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1997,Z6510,Z1997,Z1997⟩,(R u87 Z2833 87)⟩,⟨⟨Z480,(R (R Z4857 u62 62) u126 126),Z480,Z480⟩,⟨Z1306,(R (R Z5855 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u43 Z2214 43),(R Z6783 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z5054 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u30 Z1520 30),(R Z6106 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2338 45),Z6976,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1605 95),(R Z6170 u16 16),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2485 u128 128),(R Z7184 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z184,Z3761,Z184,Z184⟩,⟨Z1028,(R (R Z5371 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1885,Z6378,Z1885,Z1885⟩,⟨Z2662,Z7571,Z2662,Z2662⟩⟩,⟨⟨Z357,(R (R Z4584 u62 62) u126 126),Z357,Z357⟩,⟨(R u87 Z1187 87),Z5662,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),Z6638,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R u43 Z528 43),(R Z4918 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5982,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),Z6869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R (R (R Z5146 u62 62) u78 78) u126 126),Z924,Z924⟩,⟨(R u64 (R u30 Z1638 30) 64),Z6220,(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨(R u113 Z2513 113),(R Z7296 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1072 87),(R (R Z5415 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1953,Z6426,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z7669,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,(R (R Z4730 u62 62) u126 126),Z386,Z386⟩,⟨(R u87 Z1228 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2088,Z6690,Z2088,Z2088⟩,Z2987⟩,⟨⟨(R Z590 u16 16),Z4961,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,Z6022,Z1419,Z1419⟩,⟨(R u107 Z2276 107),Z6912,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z970,(R (R (R Z5192 u62 62) u78 78) u126 126),Z970,Z970⟩,⟨Z1772,(R Z6272 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z273,Z3886,Z273,Z273⟩,⟨(R u30 Z1110 30),Z5485,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1983,Z6472,Z1983,Z1983⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u65 Z437 65),Z4798,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1278,(R (R Z5809 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2173,Z6752,Z2173,Z2173⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z659 109),Z5014,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1435,(R Z6064 u92 92),Z1435,Z1435⟩,⟨(R u109 Z2322 109),Z6941,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3412⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z1000,(R (R Z5312 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1837,Z6330,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,(R (R Z4248 u62 62) u126 126),Z305,Z305⟩,⟨(R Z1142 u94 94),(R (R Z5615 u62 62) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2021,Z6522,Z2021,Z2021⟩,(R u56 Z2843 56)⟩,⟨⟨Z488,Z4873,Z488,Z488⟩,⟨Z1310,(R (R Z5868 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u43 Z2225 43),(R Z6796 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z772,(R (R (R Z5071 u62 62) u78 78) u126 126),Z772,Z772⟩,⟨(R u30 Z1527 30),Z6116,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨Z2382,Z6980,Z2382,Z2382⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z813,(R Z5079 u78 78),Z813,Z813⟩,⟨(R u30 Z1540 30),(R Z6130 u92 92),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7024,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z163,Z3712,Z163,Z163⟩,⟨Z1005,Z5341,Z1005,Z1005⟩,⟨Z1858,Z6340,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z7442,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4462 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),(R (R Z5641 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2046,(R Z6548 u92 92),Z2046,Z2046⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z501,(R (R Z4892 u62 62) u126 126),Z501,Z501⟩,⟨(R u30 Z1319 30),Z5956,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2230 107),Z6813,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1610 95),Z6182,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u49 Z2495 49),Z7200,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3793,Z189,Z189⟩,⟨(R Z1040 u92 92),Z5381,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1890,Z6388,Z1890,Z1890⟩,⟨Z2670,Z7576,Z2670,Z2670⟩⟩,⟨⟨Z366,(R (R Z4642 u62 62) u126 126),Z366,Z366⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R Z5691 u62 62) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R u56 Z2066 56),Z6654,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z548 107),Z4928,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1362,(R Z5992 u92 92),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z6878,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3583,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R (R (R Z5155 u62 62) u78 78) u126 126),Z932,Z932⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6238 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7320 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R (R Z5441 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1963,Z6436,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z7683,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z393,(R Z4753 u78 78),Z393,Z393⟩,⟨(R u87 Z1235 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2100 u120 120),Z6714,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z2995 u126 126)⟩,⟨⟨(R Z612 u92 92),(R (R Z4989 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1424,(R Z6040 u16 16),Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R Z6920 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R (R Z5245 u62 62) u126 126),Z989,Z989⟩,⟨Z1780,(R Z6286 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z7388 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,⟨(R u30 Z1115 30),(R (R Z5501 u62 62) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1989,Z6482,Z1989,Z1989⟩,Z2787⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1287,(R (R Z5830 u62 62) u126 126),Z1287,Z1287⟩,⟨Z2201,Z6761,Z2201,Z2201⟩,(R u64 Z3065 64)⟩,⟨⟨(R u30 Z677 30),Z5026,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1474 30),Z6084,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2328 109),Z6964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,(R Z5085 u78 78),Z823,Z823⟩,⟨(R (R u30 Z1545 30) u62 62),Z6150,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨Z2435,Z7032,Z2435,Z2435⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1009,(R (R Z5350 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1869,Z6356,Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z7475,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4508 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u95 (R u87 Z1179 87) 95),Z5653,(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2050,(R Z6556 u92 92),Z2050,Z2050⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z508 u78 78),(R Z4905 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1324 30),(R Z5966 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2235 107),Z6833,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R Z5130 u78 78),Z905,Z905⟩,⟨(R u95 Z1614 95),(R Z6194 u92 92),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u113 Z2506 113),Z7233,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R Z1063 u23 23),Z5389,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1924 109),Z6396,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),Z7628,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4688 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z5707 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2076,Z6664,Z2076,Z2076⟩,(R Z2968 u62 62)⟩,⟨⟨Z559,Z4941,Z559,Z559⟩,⟨(R Z1386 u31 31),Z6007,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2269 107),Z6895,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z957 u23 23),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1731,(R Z6246 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z7326 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R u30 Z1100 30),Z5451,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨Z2731,(R Z7759 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z397,(R (R (R Z4766 u62 62) u78 78) u126 126),Z397,Z397⟩,⟨Z1244,(R (R Z5777 u62 62) u126 126),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6725,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2999⟩,⟨⟨(R Z616 u92 92),(R (R Z5000 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1428,Z6048,Z1428,Z1428⟩,⟨(R u109 Z2314 109),(R Z6928 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5268,Z993,Z993⟩,⟨(R u43 Z1789 43),Z6300,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4144 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,Z5595,Z1127,Z1127⟩,⟨Z1993,(R Z6494 u92 92),Z1993,Z1993⟩,(R u87 Z2828 87)⟩,⟨⟨Z475,(R (R Z4847 u62 62) u126 126),Z475,Z475⟩,⟨Z1302,(R (R Z5845 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2205,(R Z6775 u16 16),Z2205,Z2205⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5040 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1506 95),Z6094,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2333 45),Z6968,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),(R Z5090 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 Z1602 95),Z6158,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R Z2482 u128 128),(R Z7175 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z178,Z3758,Z178,Z178⟩,⟨Z1019,(R (R Z5361 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1880,(R Z6364 u92 92),Z1880,Z1880⟩,⟨(R u56 Z2646 56),(R Z7526 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z353,Z4560,Z353,Z353⟩,⟨(R u95 (R u87 Z1183 87) 95),Z5658,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2056,(R Z6564 u92 92),Z2056,Z2056⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z512,(R Z4911 u78 78),Z512,Z512⟩,⟨Z1342,Z5976,Z1342,Z1342⟩,⟨(R u107 Z2239 107),(R Z6845 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R (R Z5136 u62 62) u78 78) u126 126),Z920,Z920⟩,⟨(R u95 Z1621 95),Z6214,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u113 Z2510 113),(R Z7255 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),Z5405,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,(R Z6410 u92 92),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7648 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z381,(R (R Z4703 u62 62) u126 126),Z381,Z381⟩,⟨(R u56 Z1220 56),(R (R Z5715 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2082,Z6678,Z2082,Z2082⟩,Z2975⟩,⟨⟨(R Z586 u16 16),(R (R Z4950 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z6016,Z1416,Z1416⟩,⟨(R u107 Z2273 107),Z6904,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z962 u23 23),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1756,(R (R Z6256 u16 16) u92 92),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z7339 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R u30 Z1106 30),(R (R Z5471 u62 62) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1975,Z6466,Z1975,Z1975⟩,⟨Z2770,Z7846,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1266,Z5789,Z1266,Z1266⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z628 45),(R (R Z5010 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1432,Z6056,Z1432,Z1432⟩,⟨(R u109 Z2319 109),Z6934,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R (R Z5301 u62 62) u126 126),Z997,Z997⟩,⟨(R u107 Z1819 107),(R Z6310 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z7417,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1134,Z5609,Z1134,Z1134⟩,⟨Z2017,Z6514,Z2017,Z2017⟩,(R Z2834 u120 120)⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨Z1307,(R (R Z5860 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u43 Z2216 43),Z6787,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u95 Z753 95),(R (R Z5056 u62 62) u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u30 Z1521 30),(R Z6108 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2356 109),Z6977,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z6172 u16 16),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R Z2486 u128 128),(R Z7185 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨Z1031,Z5372,Z1031,Z1031⟩,⟨Z1886,Z6380,Z1886,Z1886⟩,⟨Z2663,Z7572,Z2663,Z2663⟩⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨(R u95 (R u87 Z1188 87) 95),Z5669,(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u56 Z2061 56),Z6640,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2893⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5984,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),Z6870,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5148 u78 78),Z926,Z926⟩,⟨(R u64 (R u30 Z1640 30) 64),Z6222,(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨(R u113 Z2514 113),(R Z7303 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,Z5416,Z1077,Z1077⟩,⟨Z1955,Z6428,Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7678,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,(R (R Z4732 u62 62) u126 126),Z388,Z388⟩,⟨(R u87 Z1229 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2090,Z6692,Z2090,Z2090⟩,Z2988⟩,⟨⟨(R Z591 u16 16),(R (R Z4964 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1420,Z6032,Z1420,Z1420⟩,⟨(R u107 Z2277 107),Z6913,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z979 87),Z5199,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1774,(R Z6274 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,(R Z3978 u78 78),Z276,Z276⟩,⟨Z1111,(R (R Z5486 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1985,Z6474,Z1985,Z1985⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1279,(R (R Z5814 u62 62) u126 126),Z1279,Z1279⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z660 109),Z5015,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1438,Z6074,Z1438,Z1438⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3413⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨Z1001,Z5316,Z1001,Z1001⟩,⟨Z1841,Z6332,Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z7428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z307,Z4276,Z307,Z307⟩,⟨(R Z1143 u94 94),Z5622,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,Z6524,Z2032,Z2032⟩,(R u56 Z2844 56)⟩,⟨⟨Z489,(R (R Z4874 u62 62) u126 126),Z489,Z489⟩,⟨(R u30 Z1312 30),(R (R Z5872 u62 62) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z809,(R Z5075 u78 78),Z809,Z809⟩,⟨(R u30 Z1530 30),Z6118,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6996 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R Z5080 u78 78),Z820,Z820⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6132 u92 92),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7027,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z164,Z3715,Z164,Z164⟩,⟨Z1006,Z5342,Z1006,Z1006⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z7448 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4464 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R Z5645 u62 62) u126 126),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z2047,(R Z6550 u92 92),Z2047,Z2047⟩,(R u56 Z2850 56)⟩,⟨⟨Z505,(R (R Z4896 u62 62) u126 126),Z505,Z505⟩,⟨(R u30 Z1320 30),Z5958,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2232 107),Z6814,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1611 95),Z6186,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2496 49),Z7215,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3794,Z190,Z190⟩,⟨(R Z1041 u92 92),Z5383,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 Z1892 45),Z6390,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,(R Z7593 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z369,(R (R Z4644 u62 62) u126 126),Z369,Z369⟩,⟨(R u87 Z1193 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,Z6658,Z2067,Z2067⟩,Z2942⟩,⟨⟨(R u107 Z554 107),(R (R Z4935 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1364,Z6002,Z1364,Z1364⟩,⟨(R u43 Z2250 43),(R Z6885 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R (R (R Z5163 u62 62) u78 78) u126 126),Z933,Z933⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6240 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7321 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R u30 Z1097 30),Z5443,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z7695 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z394,(R Z4755 u78 78),Z394,Z394⟩,⟨Z1238,(R (R Z5766 u62 62) u126 126),Z1238,Z1238⟩,⟨(R Z2101 u120 120),(R Z6715 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z2996⟩,⟨⟨Z613,Z4991,Z613,Z613⟩,⟨Z1425,Z6042,Z1425,Z1425⟩,⟨(R u45 Z2310 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R (R Z5256 u62 62) u126 126),Z990,Z990⟩,⟨Z1781,Z6294,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7390 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,(R (R Z4116 u62 62) u126 126),Z289,Z289⟩,⟨Z1122,(R (R Z5506 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1990,Z6484,Z1990,Z1990⟩,(R u56 Z2789 56)⟩,⟨⟨Z466,(R (R Z4836 u62 62) u126 126),Z466,Z466⟩,⟨Z1290,(R (R Z5835 u62 62) u126 126),Z1290,Z1290⟩,⟨Z2202,(R Z6766 u16 16),Z2202,Z2202⟩,Z3067⟩,⟨⟨(R u30 Z688 30),(R (R Z5027 u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1475 30),Z6086,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2329,Z6965,Z2329,Z2329⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),(R (R (R Z5086 u62 62) u78 78) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1599 95),Z6152,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R Z2457 u16 16),(R Z7056 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z175,Z3735,Z175,Z175⟩,⟨Z1015,Z5352,Z1015,Z1015⟩,⟨Z1875,Z6358,Z1875,Z1875⟩,⟨Z2626,Z7479,Z2626,Z2626⟩⟩,⟨⟨Z344,(R (R Z4546 u62 62) u126 126),Z344,Z344⟩,⟨(R u87 Z1180 87),Z5654,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2052 56),(R Z6558 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z509,(R Z4906 u78 78),Z509,Z509⟩,⟨(R u30 Z1325 30),(R Z5968 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2236 107),(R Z6842 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z906,(R Z5132 u78 78),Z906,Z906⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z6196 u92 92),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u113 Z2507 113),Z7234,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1064 u23 23),(R (R Z5395 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1925 109),Z6402,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u120 120),(R Z7633 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4692,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z5709,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2077,Z6666,Z2077,Z2077⟩,Z2970⟩,⟨⟨Z565,Z4942,Z565,Z565⟩,⟨(R u95 Z1397 95),Z6008,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2270 107),Z6897,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z958 u23 23),(R Z5171 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1742,(R Z6248 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z7327 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨(R u30 Z1103 30),(R (R Z5452 u62 62) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1969,Z6452,Z1969,Z1969⟩,⟨Z2734,Z7827,Z2734,Z2734⟩⟩,⟨⟨Z398,(R (R Z4782 u62 62) u126 126),Z398,Z398⟩,⟨(R Z1253 u120 120),(R (R Z5781 u62 62) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z617 u92 92),Z5002,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1429,Z6050,Z1429,Z1429⟩,⟨(R u109 Z2315 109),(R Z6930 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,Z5270,Z994,Z994⟩,⟨(R u43 Z1793 43),Z6302,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z7407,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,(R Z4152 u78 78),Z296,Z296⟩,⟨Z1128,(R (R Z5596 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1994,(R Z6496 u92 92),Z1994,Z1994⟩,(R u87 Z2831 87)⟩,⟨⟨Z477,Z4849,Z477,Z477⟩,⟨Z1304,(R (R Z5850 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2206,Z6779,Z2206,Z2206⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5045 u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1507 95),Z6096,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2334 45),Z6969,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u78 78),(R Z5091 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 (R u87 Z1603 87) 95),Z6160,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨Z2483,(R (R Z7178 u16 16) u92 92),Z2483,Z2483⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1882,Z6374,Z1882,Z1882⟩,⟨(R u56 Z2647 56),(R Z7527 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z354,Z4568,Z354,Z354⟩,⟨(R u87 Z1184 87),Z5660,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2057 56),Z6630,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R u43 Z519 43),(R Z4913 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1343,Z5978,Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z6863,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5137 u78 78),Z922,Z922⟩,⟨Z1625,Z6216,Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z7287,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1070 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1949,(R Z6412 u92 92),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7650 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z383,(R (R Z4704 u62 62) u126 126),Z383,Z383⟩,⟨(R u56 Z1221 56),(R (R Z5723 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2084,Z6680,Z2084,Z2084⟩,Z2976⟩,⟨⟨(R Z587 u16 16),Z4951,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1417,Z6018,Z1417,Z1417⟩,⟨(R u107 Z2274 107),Z6905,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z967 87),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1768,(R Z6266 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z7349 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1107,(R (R Z5479 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1981,Z6468,Z1981,Z1981⟩,⟨Z2779,Z7849,Z2779,Z2779⟩⟩,⟨⟨Z429,Z4796,Z429,Z429⟩,⟨Z1275,Z5791,Z1275,Z1275⟩,⟨Z2155,Z6736,Z2155,Z2155⟩,(R u107 Z3033 107)⟩,⟨⟨(R u45 Z634 45),Z5012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1433,Z6058,Z1433,Z1433⟩,⟨(R u109 Z2320 109),(R Z6936 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3403⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨Z998,(R (R Z5305 u62 62) u126 126),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z6312 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z7418,Z2575,Z2575⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨Z1137,Z5611,Z1137,Z1137⟩,⟨Z2018,Z6516,Z2018,Z2018⟩,(R u56 Z2841 56)⟩,⟨⟨Z484,Z4860,Z484,Z484⟩,⟨(R u30 Z1308 30),(R (R Z5862 u62 62) u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2222 43),Z6788,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u95 Z756 95),(R Z5063 u78 78),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u30 Z1522 30),Z6110,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2357 109),Z6978,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5115 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 (R u87 Z1607 87) 95),Z6174,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u49 Z2490 49),(R Z7186 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨(R Z1036 u92 92),Z5377,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1887,Z6382,Z1887,Z1887⟩,⟨Z2664,Z7573,Z2664,Z2664⟩⟩,⟨⟨Z360,(R (R Z4614 u62 62) u126 126),Z360,Z360⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z5670 u62 62) u126 126),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2062,Z6642,Z2062,Z2062⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z542 107),(R Z4920 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5986,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2245 43),Z6871,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R Z5149 u78 78),Z927,Z927⟩,⟨(R u64 Z1643 64),Z6226,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2515 113),(R Z7305 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1084 87),(R (R Z5417 u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1956,Z6430,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7679,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z390,Z4748,Z390,Z390⟩,⟨(R u87 Z1230 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,Z6694,Z2093,Z2093⟩,Z2992⟩,⟨⟨Z592,Z4979,Z592,Z592⟩,⟨Z1421,Z6034,Z1421,Z1421⟩,⟨(R u107 Z2278 107),(R Z6917 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z980 87),(R (R Z5206 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1775,(R Z6278 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,(R Z3980 u78 78),Z277,Z277⟩,⟨(R u30 Z1112 30),(R (R Z5492 u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1986,Z6476,Z1986,Z1986⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u65 Z443 65),Z4805,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1281,(R (R Z5816 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2176,Z6758,Z2176,Z2176⟩,Z3047⟩,⟨⟨(R u109 Z663 109),Z5018,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1439,Z6076,Z1439,Z1439⟩,⟨(R u109 Z2324 109),Z6943,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3415⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,⟨Z1002,Z5317,Z1002,Z1002⟩,⟨Z1850,Z6334,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7429,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z4312,Z309,Z309⟩,⟨(R Z1145 u94 94),(R (R Z5623 u62 62) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2041,(R Z6542 u92 92),Z2041,Z2041⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z495,Z4875,Z495,Z495⟩,⟨(R u30 Z1313 30),Z5906,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2227 107),Z6801,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z810,(R Z5076 u78 78),Z810,Z810⟩,⟨(R u30 Z1531 30),Z6122,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R Z5082 u78 78),Z821,Z821⟩,⟨(R (R u30 Z1542 30) u62 62),Z6142,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7029,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z165,Z3716,Z165,Z165⟩,⟨Z1007,Z5343,Z1007,Z1007⟩,⟨Z1862,Z6352,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z7449 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4476,Z341,Z341⟩,⟨(R u87 Z1177 87),(R (R Z5650 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2048,(R Z6552 u92 92),Z2048,Z2048⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z4901 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,Z5960,Z1321,Z1321⟩,⟨(R u107 Z2233 107),(R Z6819 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R (R Z5125 u62 62) u78 78) u126 126),Z883,Z883⟩,⟨(R u95 (R u87 Z1612 87) 95),Z6188,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u49 Z2499 49),Z7227,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z192,Z3797,Z192,Z192⟩,⟨Z1042,Z5387,Z1042,Z1042⟩,⟨Z1913,Z6392,Z1913,Z1913⟩,⟨(R Z2675 u120 120),Z7619,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z372,(R (R Z4666 u62 62) u126 126),Z372,Z372⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R Z5700 u62 62) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u56 Z2068 56),Z6660,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2946⟩,⟨⟨(R u107 Z557 107),Z4939,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u31 31),Z6005,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2251 43),Z6886,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R Z5167 u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1098,Z5444,Z1098,Z1098⟩,⟨Z1965,Z6440,Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R Z7754 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z395,(R Z4757 u78 78),Z395,Z395⟩,⟨Z1239,(R (R Z5772 u62 62) u126 126),Z1239,Z1239⟩,⟨Z2102,Z6716,Z2102,Z2102⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z614 u92 92),Z4992,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1426,Z6044,Z1426,Z1426⟩,⟨(R u45 Z2312 45),(R Z6925 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5258,Z991,Z991⟩,⟨Z1782,Z6296,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z7398,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,(R Z4128 u78 78),Z292,Z292⟩,⟨Z1124,(R (R Z5508 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1991,Z6486,Z1991,Z1991⟩,(R u56 Z2795 56)⟩,⟨⟨Z471,Z4837,Z471,Z471⟩,⟨Z1293,(R (R Z5837 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2203,(R Z6767 u16 16),Z2203,Z2203⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z693 u16 16),Z5028,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1492 u31 31),Z6090,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2330 45),Z6966,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),(R Z5087 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6154,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨Z2476,Z7078,Z2476,Z2476⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨Z1016,Z5353,Z1016,Z1016⟩,⟨Z1876,Z6360,Z1876,Z1876⟩,⟨Z2628,Z7481,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4548 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1181 87),Z5655,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,(R Z6560 u92 92),Z2053,Z2053⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R Z510 u78 78),(R Z4908 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1326 30),Z5972,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2237 107),(R Z6843 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5133 u78 78),Z907,Z907⟩,⟨(R u95 (R u87 Z1616 87) 95),Z6206,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u113 Z2508 113),(R Z7238 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1065 u23 23),Z5398,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),Z6404,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u120 120),(R Z7646 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4701 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1218,Z5710,Z1218,Z1218⟩,⟨Z2079,Z6674,Z2079,Z2079⟩,(R Z2971 u62 62)⟩,⟨⟨Z579,Z4946,Z579,Z579⟩,⟨(R Z1410 u92 92),Z6012,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6901 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3599,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u23 23),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1754,(R Z6250 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z7328 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u30 Z1104 30),Z5454,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1972,(R Z6454 u92 92),Z1972,Z1972⟩,⟨(R u56 Z2750 56),Z7843,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z399,Z4790,Z399,Z399⟩,⟨Z1254,(R (R Z5786 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6727,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z618,Z5003,Z618,Z618⟩,⟨Z1430,Z6052,Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6932,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R (R Z5275 u62 62) u126 126),Z995,Z995⟩,⟨(R u107 Z1815 107),Z6304,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7411,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4156 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,Z5598,Z1131,Z1131⟩,⟨Z1995,Z6506,Z1995,Z1995⟩,(R u87 Z2832 87)⟩,⟨⟨Z478,Z4851,Z478,Z478⟩,⟨Z1305,(R (R Z5852 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u43 Z2212 43),Z6780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z5049 u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1517 u94 94),Z6102,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),Z6975,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1604 95),Z6162,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R Z2484 u128 128),(R Z7183 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1027,Z5368,Z1027,Z1027⟩,⟨Z1884,Z6376,Z1884,Z1884⟩,⟨Z2652,Z7557,Z2652,Z2652⟩⟩,⟨⟨Z356,(R (R Z4582 u62 62) u126 126),Z356,Z356⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R Z5661 u62 62) u126 126),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2058,Z6634,Z2058,Z2058⟩,(R u56 Z2859 56)⟩,⟨⟨(R u43 Z522 43),(R Z4915 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1353,Z5980,Z1353,Z1353⟩,⟨(R u107 Z2241 107),Z6864,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,(R Z5138 u78 78),Z923,Z923⟩,⟨(R u30 Z1636 30),Z6218,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2512 113),(R Z7294 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1071 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,Z6422,Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z7668,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,(R (R Z4724 u62 62) u126 126),Z384,Z384⟩,⟨(R Z1222 u23 23),(R (R Z5730 u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2086,Z6682,Z2086,Z2086⟩,Z2986⟩,⟨⟨(R Z588 u16 16),Z4960,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1418,Z6020,Z1418,Z1418⟩,⟨(R u107 Z2275 107),Z6910,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨(R u87 Z968 87),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1770,(R Z6270 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z7351 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z272,Z3885,Z272,Z272⟩,⟨(R u30 Z1109 30),Z5482,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4797 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1276,(R (R Z5805 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2170,Z6742,Z2170,Z2170⟩,(R u107 Z3035 107)⟩,⟨⟨(R u45 Z637 45),Z5013,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1434,(R Z6062 u92 92),Z1434,Z1434⟩,⟨(R u109 Z2321 109),Z6940,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3405⟩⟩,⟨⟨⟨Z141,Z3683,Z141,Z141⟩,⟨Z999,(R (R Z5310 u62 62) u126 126),Z999,Z999⟩,⟨Z1833,Z6324,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7419,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,(R (R Z4246 u62 62) u126 126),Z302,Z302⟩,⟨Z1140,Z5614,Z1140,Z1140⟩,⟨Z2020,Z6518,Z2020,Z2020⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z485,(R (R Z4866 u62 62) u126 126),Z485,Z485⟩,⟨Z1309,(R (R Z5866 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u43 Z2223 43),Z6789,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u95 Z758 95),(R Z5064 u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u30 Z1525 30),Z6112,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2360 109),Z6979,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1608 95),Z6178,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u49 Z2491 49),Z7191,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3769,Z187,Z187⟩,⟨(R Z1037 u92 92),Z5379,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1888,Z6384,Z1888,Z1888⟩,⟨Z2668,Z7574,Z2668,Z2668⟩⟩,⟨⟨Z363,(R (R Z4616 u62 62) u126 126),Z363,Z363⟩,⟨(R u87 Z1190 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),Z6646,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u107 Z545 107),Z4921,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5988,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2246 43),Z6872,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,(R Z5150 u78 78),Z930,Z930⟩,⟨(R u95 Z1659 95),(R Z6234 u16 16),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u113 Z2516 113),(R Z7307 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3845,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1093,Z5433,Z1093,Z1093⟩,⟨Z1959,Z6432,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7680,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,(R (R Z4749 u62 62) u126 126),Z391,Z391⟩,⟨(R u87 Z1232 87),(R (R Z5750 u62 62) u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2098 u120 120),Z6696,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z2993 u126 126)⟩,⟨⟨Z593,Z4981,Z593,Z593⟩,⟨Z1422,Z6036,Z1422,Z1422⟩,⟨(R u45 Z2299 45),(R Z6918 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z981 87),Z5217,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1778,(R Z6282 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z4012,Z283,Z283⟩,⟨(R u30 Z1113 30),Z5494,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1987,Z6478,Z1987,Z1987⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4811 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R (R Z5821 u62 62) u126 126),Z1283,Z1283⟩,⟨Z2177,Z6759,Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u109 Z664 109),(R (R Z5019 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z6078,Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z6959,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨Z1003,Z5319,Z1003,Z1003⟩,⟨Z1853,Z6336,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z7430,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4364 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1146 u94 94),(R (R Z5630 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2043,(R Z6544 u92 92),Z2043,Z2043⟩,(R u56 Z2847 56)⟩,⟨⟨Z499,(R (R Z4881 u62 62) u126 126),Z499,Z499⟩,⟨(R u30 Z1314 30),Z5907,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2228 107),Z6802,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z811,(R Z5077 u78 78),Z811,Z811⟩,⟨(R u30 Z1533 30),Z6124,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6999 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27653 ok27653)
