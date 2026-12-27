import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 303139) (lf 9372062965723380514840) (lf 303139) (lf 303139)) (node (lf 860289795624386718) (lf 122606285029384) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 104465417142308) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 107213926793244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1117004865827602460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 1062972118746890278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718439)) (node (node (lf 96217938911367) (lf 1008913531397734458) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 1116985074887098408) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777863) (lf 8707628889501600137224) (lf 1777863) (lf 1777863)) (lf 16712130793)) (node (node (lf 3691192343) (lf 9150395787665754980368) (lf 3691192343) (lf 3691192343)) (node (lf 16577388723) (lf 9371954894725486215220) (lf 16577388723) (lf 16577388723)) (node (lf 8389369941) (lf 801728704132038670) (lf 8389369941) (lf 8389369941)) (lf 3359007))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 92367298560028) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 950357387305697292) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 1044931881714122790) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 136352529055772) (lf 1006739467) (lf 1006739467)) (node (lf 3020251173) (lf 6641584558137745408030) (lf 3020251173) (lf 3020251173)) (node (lf 100948774286038799349235726) (lf 127558315540584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130857723297968)) (node (node (lf 1225023080250851340) (lf 113262784905294) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11879653521) (lf 9150422824656682041388) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 9003074032256896827400) (lf 8120901717) (lf 8120901717)) (lf 8389566573)) (node (node (lf 1261056275853262856) (lf 9150539902853831098384) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16711491737) (lf 1144014369366966326) (lf 16711491737) (lf 16711491737)) (node (lf 1826975) (lf 765699907515662356) (lf 1826975) (lf 1826975)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 95665833492508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 950352989393338382) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 107763951337540) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 89620801880094) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 900806795214782494) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 129756532932688) (lf 53331750412305) (lf 53331750412305)) (lf 112434676557187077582258228)) (node (node (lf 792721505079378056) (lf 139648916504700) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8929043885775664726162) (lf 1144008871808827436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564270233) (lf 1062937482385784844) (lf 14564270233) (lf 14564270233)) (lf 1024121)) (node (node (lf 10671579275) (lf 954846689523630104) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 954873080487510088) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 1144021517400522768) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1144014369366392860) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 14966718624) (lf 1663051) (lf 1663051)) (lf 13429720636300764741676)) (node (node (lf 43431850270731) (lf 878304193998700596) (lf 43431850270731) (lf 43431850270731)) (node (lf 1360147563759878158) (lf 7600869298665473605672) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 134704470204565) (lf 96767761776648) (lf 134704470204565) (lf 134704470204565)) (lf 8121147447)) (node (node (lf 83417800140907063963435012) (lf 7822131135164449013776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 1144009971320455214) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1098975075497836556) (lf 1827019) (lf 1827019)) (lf 3375377)) (node (node (lf 87421577519247) (lf 8264952076524132401176) (lf 87421577519247) (lf 87421577519247)) (node (lf 434205) (lf 1008919574550937678) (lf 434205) (lf 434205)) (node (lf 7315693637) (lf 11812470864) (lf 7315693637) (lf 7315693637)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 819741997224149020) (lf 1351843) (lf 1351843)) (node (lf 1144019320927797406) (lf 116007604191240) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6912794663) (lf 1098975077108449316) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 107214597963804) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082665643) (lf 1117005965339246620) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 122608298573866) (lf 121509793800333) (lf 121509793800333)) (lf 17114718383)) (node (node (lf 6420178585566483398790) (lf 918844288233209928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 6715425585324827770924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2023635) (lf 801715505831755784) (lf 2023635) (lf 2023635)) (lf 8389615675)) (node (node (lf 10268893319) (lf 7822257235954015617040) (lf 10268893319) (lf 10268893319)) (node (lf 12282290327) (lf 8264979114614571089974) (lf 12282290327) (lf 12282290327)) (node (lf 8389369885) (lf 8707601871202370748430) (lf 8389369885) (lf 8389369885)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 837764092583575580) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 950367282910494732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 104465417191466) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 13087244316) (lf 10403029131) (lf 10403029131)) (node (lf 7315234859) (lf 9150359766565317345310) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717199) (lf 134154580000884) (lf 131405532717199) (lf 131405532717199)) (lf 1990771)) (node (node (lf 88520417992845) (lf 1117015863829921888) (lf 88520417992845) (lf 88520417992845)) (node (lf 92484965266054652776169490) (lf 900814491796176940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288921) (lf 855762003921321996) (lf 6510288921) (lf 6510288921)) (lf 140204578824383)) (node (node (lf 88520954912905) (lf 1008885489690476560) (lf 88520954912905) (lf 88520954912905)) (node (lf 136351657033880) (lf 8265096210403906191418) (lf 136351657033880) (lf 136351657033880)) (node (lf 123709958095064) (lf 882793497827508244) (lf 123709958095064) (lf 123709958095064)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 900818886352863260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485877828) (lf 1099000914155307022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 8707908145663846449220) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 107213659013160) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 9371873817837565493278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 720652915320127496) (lf 53331750363153) (lf 53331750363153)) (lf 134706483601589)) (node (node (lf 3422773267) (lf 7822104113566684741648) (lf 3422773267) (lf 3422773267)) (node (lf 3557187621) (lf 837765196524503086) (lf 3557187621) (lf 3557187621)) (node (lf 761883) (lf 8560027917512914272268) (lf 761883) (lf 761883)) (lf 3227907)) (node (node (lf 1946329101) (lf 1143997876691763224) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998013082) (lf 9372062992111659581512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 96768164626470) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 954865381221548060) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 14966587472) (lf 13758980235) (lf 13758980235)) (lf 15906726061)) (node (node (lf 43433863553039) (lf 1144021519816441908) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 7527109343968265453608) (lf 97318524510351) (lf 97318524510351)) (node (lf 9002984002601856041108) (lf 1044923083607834632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114800375)) (node (node (lf 117110136283283) (lf 6862945479326081286160) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154581) (lf 9150422829054728552500) (lf 16443154581) (lf 16443154581)) (node (lf 2056403) (lf 8560172032700990390284) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 7822320290746845429784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1024029) (lf 1008922873085821012) (lf 1024029) (lf 1024029)) (node (lf 6778560549) (lf 107762877595716) (lf 6778560549) (lf 6778560549)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 86869740339228) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 950340894631034892) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1044925280483409956) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 112161125400604) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167055019) (lf 116556554731548) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1062965521945559082) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203773255855)) (node (node (lf 7600842271574581174406) (lf 109962102538312) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524526761) (lf 9150395803058917769260) (lf 97318524526761) (lf 97318524526761)) (node (lf 1826967) (lf 882780299124572168) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 10671546503) (lf 900799098633388048) (lf 10671546503) (lf 10671546503)) (node (lf 12282405017) (lf 918834387863830582) (lf 12282405017) (lf 12282405017)) (node (lf 123160135106764) (lf 104465416962062) (lf 123160135106764) (lf 123160135106764)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 94566321848348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302198343) (lf 1062972117002059788) (lf 5302198343) (lf 5302198343)) (node (lf 16712016101) (lf 1062953977073467434) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624270987) (lf 878297595452440606) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 9150368773764572102686) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998050958) (lf 1098994319501459506) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880243)) (node (node (lf 97317584773263) (lf 123153624596547) (lf 97317584773263) (lf 97317584773263)) (node (lf 133602945179827) (lf 8265096202707324796972) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101272277) (lf 7231790286609372577804) (lf 15101272277) (lf 15101272277)) (lf 1148555359906676926)) (node (node (lf 14563942553) (lf 1143993478646038544) (lf 14563942553) (lf 14563942553)) (node (lf 3959840795) (lf 9371954898024021098554) (lf 3959840795) (lf 3959840795)) (node (lf 123709958062240) (lf 104465417011220) (lf 123709958062240) (lf 123709958062240)) (lf 3522863))) (node (node (node (lf 13221666949) (lf 878288798419763216) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1008905279020367900) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 122607358869524) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819)) (node (node (lf 774698310208405636) (lf 94568939749420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9371954882630858309662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 8559919828922833928200) (lf 1728707) (lf 1728707)) (lf 134705544077493)) (node (node (lf 7748434236364146507923) (lf 810727101253779472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 927837189072076846) (lf 3557072917) (lf 3557072917)) (node (lf 614427) (lf 855777397084340236) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 1288081172555055126) (lf 7822176175558769311768) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 483373) (lf 9150593979034708475980) (lf 483373) (lf 483373)) (node (lf 1990851) (lf 801734202898137130) (lf 1990851) (lf 1990851)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 918841536568459288) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 1144016568389681180) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 134155385176180) (lf 1679437) (lf 1679437)) (lf 1067481769849749676)) (node (node (lf 87420906365063) (lf 954870335600754742) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155279) (lf 9371783751342576058408) (lf 105015240155279) (lf 105015240155279)) (node (lf 680007) (lf 738665111048454152) (lf 680007) (lf 680007)) (lf 16577880247)) (node (node (lf 810731505810817156) (lf 756683910557270032) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1396146124410372118) (lf 9150503893848021368884) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 2056347) (lf 8781695091172493295628) (lf 2056347) (lf 2056347)) (lf 3375385)) (node (node (lf 123705863954577) (lf 927825094444171288) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911309471) (lf 1144030862041382996) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 129753110380624) (lf 15638241445) (lf 15638241445)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 837761893560287260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 1004393985764278284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 792727004045983782) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 116561319460892) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 1144037459110920220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097415308) (lf 14966833328) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040927409)) (node (node (lf 44531361898509) (lf 954875284275494988) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702697) (lf 9150404810258172526636) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002143725928598) (lf 1062924286098538504) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 1253401) (lf 7822347307946563190800) (lf 1253401) (lf 1253401)) (node (lf 16711606425) (lf 1008906380411404342) (lf 16711606425) (lf 16711606425)) (node (lf 778271) (lf 1071961174449176590) (lf 778271) (lf 778271)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 918829986595848220) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 1004384090293698574) (lf 15503843527) (lf 15503843527)) (node (lf 16712016041) (lf 104465551458354) (lf 16712016041) (lf 16712016041))) (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 9150395795362336374814) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 116011630723140) (lf 53331750412365) (lf 53331750412365)) (lf 64329148440629)) (node (node (lf 97317584773257) (lf 136350381604984) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213631667) (lf 1008900882853265452) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272265) (lf 765699906978791436) (lf 15101272265) (lf 15101272265)) (lf 1040509)) (node (node (lf 1946378259) (lf 837753097467166744) (lf 1946378259) (lf 1946378259)) (node (lf 105015911276699) (lf 7822338331533634011208) (lf 105015911276699) (lf 105015911276699)) (node (lf 942147) (lf 765702107344224292) (lf 942147) (lf 942147)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 1006706695) (lf 1006706695)) (node (lf 1333088032240467976) (lf 837769590141796380) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1044945627757707400) (lf 122606553661476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224444023324234301610)) (node (node (lf 918828891447050372) (lf 900827139535339566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810471) (lf 774711503206318120) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 666607517010395144) (lf 64327135043605) (lf 64327135043605)) (lf 1103514964915290292)) (node (node (lf 29139004497941) (lf 1008885487810871312) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170917) (lf 9150593962542034059310) (lf 12148170917) (lf 12148170917)) (node (lf 1810643) (lf 104465416945676) (lf 1810643) (lf 1810643)) (lf 3178765)) (node (node (lf 88521357615247) (lf 774702707113295896) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091381) (lf 1144026463994871884) (lf 8389091381) (lf 8389091381)) (node (lf 7315726437) (lf 1062942981286101034) (lf 7315726437) (lf 7315726437)) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 107212585271320) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815465) (lf 109959484866588) (lf 15637815465) (lf 15637815465)) (node (lf 59928551661581) (lf 1062972118612672548) (lf 59928551661581) (lf 59928551661581)) (lf 69826438094895)) (node (node (lf 113811198713999) (lf 1144021519950659638) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 927833890537193512) (lf 96218744414351) (lf 96218744414351)) (node (lf 974871) (lf 792727002032717832) (lf 974871) (lf 974871)) (lf 2039929)) (node (node (lf 954862087049461892) (lf 6862972500923845558288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396180759362191382) (lf 927840487606960180) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510321741) (lf 666610815545278478) (lf 6510321741) (lf 6510321741)) (lf 3490073)) (node (node (lf 123156108132504) (lf 9150593950447406153752) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200551866527) (lf 1144050653250683000) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 792727003911766052) (lf 16443547845) (lf 16443547845)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 319523) (lf 1143997876692549656) (lf 319523) (lf 319523)) (node (lf 1144019321196298414) (lf 950352988990685192) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7449944167) (lf 96768029753380) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 107214061027356) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532267570048622626) (lf 112158508154908) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130305886871749) (lf 116010289283114) (lf 130305886871749) (lf 130305886871749)) (lf 16040911055)) (node (node (lf 113810124955783) (lf 102265521143866) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458746023) (lf 1144006672785571880) (lf 131404458746023) (lf 131404458746023)) (node (lf 2023641) (lf 104465416912904) (lf 2023641) (lf 2023641)) (lf 16712114409)) (node (node (lf 3691241495) (lf 810727106085814288) (lf 3691241495) (lf 3691241495)) (node (lf 12819292327) (lf 1116991671956865076) (lf 12819292327) (lf 12819292327)) (node (lf 6241820701) (lf 87970460336142) (lf 6241820701) (lf 6241820701)) (lf 3408159))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 1144006672784883740) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 1004400582834143244) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004648) (lf 1071953479478394918) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885787659) (lf 8321785884) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 6862945487022662680606) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 129756533489772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15973843120)) (node (node (lf 1225023080250851336) (lf 116559172304980) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 797232803100295312) (lf 837764097012875308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973385241) (lf 5460875833932270125068) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 1261056275853246472) (lf 954842294161932304) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 100067639099544) (lf 900822188377571386) (lf 100067639099544) (lf 100067639099544)) (node (lf 1843297) (lf 96767761874964) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 1144009971319816220) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 122607358820366) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 107764890861636) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 107212987924510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 918821193724297246) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1062977070374420584) (lf 53331750395977) (lf 53331750395977)) (lf 112434676543674628493180980)) (node (node (lf 792721505079361672) (lf 139646433460291) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8929061900174174208146) (lf 810743598760230958) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711884953) (lf 6272631652368769122316) (lf 16711884953) (lf 16711884953)) (lf 1024097)) (node (node (lf 12550660251) (lf 1008889885857382424) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 9150593976835685220424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163)) (lf 3244349))) (node (node (node (lf 10134560903) (lf 107212584484888) (lf 10134560903) (lf 10134560903)) (node (lf 11879653543) (lf 900822184887795740) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 122607493185586) (lf 5302231115) (lf 5302231115)) (lf 110016824868412175078228012)) (node (node (lf 43431850270727) (lf 954870335466537012) (lf 43431850270727) (lf 43431850270727)) (node (lf 1360147563759845390) (lf 810740300225347624) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 9003002018649834406084) (lf 104464343171080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986896951)) (node (node (lf 83418980840614172431630340) (lf 9150296708473952649232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 819754096549871668) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 8560090967907697573900) (lf 2056415) (lf 2056415)) (lf 3408145)) (node (node (lf 8191075032088930599054) (lf 810731504132325400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1024053) (lf 1117005965608026190) (lf 1024053) (lf 1024053)) (node (lf 7315693605) (lf 129754184548460) (lf 7315693605) (lf 7315693605)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 918821190502694940) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 122604673957896) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 102265520603164) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361732267) (lf 113258019799068) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 950367284923760682) (lf 130305886822541) (lf 130305886822541)) (lf 16040714415)) (node (node (lf 7600770206283894702214) (lf 927851487487967304) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 6862999537914772619308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728663) (lf 882809989696618504) (lf 1728663) (lf 1728663)) (lf 8523833459)) (node (node (lf 12282175639) (lf 837748703850086416) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 837769594571014198) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 792724803412082702) (lf 15101305045) (lf 15101305045)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 954857684640038940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1004410478438940684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 96768432406570) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 139648916504604) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 774706005648179230) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 134155385307252) (lf 131405532684431) (lf 131405532684431)) (lf 7852679219)) (node (node (lf 97316511015053) (lf 1117015865977405536) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319406406334308386) (lf 918828890305691692) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120901705) (lf 8559928838321111941132) (lf 8120901705) (lf 8120901705)) (lf 140204310388927)) (node (node (lf 10805780629) (lf 9371954874934276915216) (lf 10805780629) (lf 10805780629)) (node (lf 136351522816152) (lf 954865383906115642) (lf 136351522816152) (lf 136351522816152)) (node (lf 1013431976714764448) (lf 6567779561946705330196) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440943))) (node (node (node (lf 11074117765) (lf 878285499884830736) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 918833285130780700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 122606285127700) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 1062977062656868432) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743109) (lf 1144021519011135528) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 954849990743326750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396576851988690042896) (lf 792710509358055432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905641205973)) (node (node (lf 12013707411) (lf 684626316519211024) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 900815591307804718) (lf 3557187605) (lf 3557187605)) (node (lf 778267) (lf 8707601870102859120652) (lf 778267) (lf 778267)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 6420178589958019465240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126002723126591642) (lf 1144024264971616328) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 104464746020902) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 878301993096364056) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 1008908577555300380) (lf 11879653541) (lf 11879653541)) (node (lf 15772278987) (lf 127558315409512) (lf 15772278987) (lf 15772278987)) (lf 15906676941)) (node (node (lf 43433863667727) (lf 878304194132918326) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221931) (lf 7600896320263237877800) (lf 131403519221931) (lf 131403519221931)) (node (lf 9003002017000365523092) (lf 1098966279136378888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130791)) (node (node (lf 99516071190661) (lf 7600815242275805528080) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 837768495059386420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1044912086343876620) (lf 1728667) (lf 1728667)) (lf 3178773)) (node (node (lf 8191210140077751713934) (lf 8265042148516679974936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3557138461) (lf 9371954912317672259668) (lf 3557138461) (lf 3557138461)) (node (lf 15906709733) (lf 1044942876427747396) (lf 15906709733) (lf 15906709733)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1144001175226662940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1004384090159480844) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1062939679261327396) (lf 16577847527) (lf 16577847527))) (node (node (lf 6198790635083801870468) (lf 112163272884252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022219) (lf 1144030862041055260) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062962225558880396) (lf 1071972721200316458) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9372022478413690945710)) (node (node (lf 7600842271574514024582) (lf 109964250021960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524526737) (lf 810742499248603180) (lf 97318524526737) (lf 97318524526737)) (node (lf 2023623) (lf 8560172030501967134728) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 12282224791) (lf 7822338300747308433424) (lf 12282224791) (lf 12282224791)) (node (lf 16711606453) (lf 927841587118587958) (lf 16711606453) (lf 16711606453)) (node (lf 794719) (lf 96766553358350) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1144008871808172060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 1071979316256817164) (lf 13893181639) (lf 13893181639)) (node (lf 15638241481) (lf 8560172049193664806954) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 783713204902936606) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998018190) (lf 127558315655272) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9224480056519836713138)) (node (node (lf 88520417976457) (lf 123158389555296) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816485367955) (lf 954857687324721196) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564368585) (lf 8559955859918876213260) (lf 14564368585) (lf 14564368585)) (lf 1148553160883421374)) (node (node (lf 14563877001) (lf 756688302966538264) (lf 14563877001) (lf 14563877001)) (node (lf 8254873651) (lf 1116994970491748410) (lf 8254873651) (lf 8254873651)) (node (lf 843877) (lf 9002812830075578630164) (lf 843877) (lf 843877)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1116991671687872540) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 1062965520469164052) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787)) (node (node (lf 918813498284261508) (lf 107213927448620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 1116979577328959518) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1990867) (lf 792711608869699592) (lf 1990867) (lf 1990867)) (lf 1117027414004498644)) (node (node (lf 1220629) (lf 837748699420655632) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 9371873826633658515502) (lf 7852171301) (lf 7852171301)) (node (lf 1007643) (lf 765688907835981836) (lf 1007643) (lf 1007643)) (lf 3514795)) (node (node (lf 1288081172555055118) (lf 756688308603781144) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 483357) (lf 1008918475039309900) (lf 483357) (lf 483357)) (node (lf 1990819) (lf 882798996190953514) (lf 1990819) (lf 1990819)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 954870333587488792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749925) (lf 954873077803057180) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162629) (lf 950352990869733412) (lf 59928820162629) (lf 59928820162629)) (lf 1957999)) (node (node (lf 113809185431687) (lf 1008906383028650038) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458762415) (lf 7822320299542938452008) (lf 131404458762415) (lf 131404458762415)) (node (lf 679959) (lf 8707601867903835865096) (lf 679959) (lf 679959)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 6420241635954756255760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1396180759362289702) (lf 918833288352202804) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956932425629850) (lf 9003056020057410568204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408153)) (node (node (lf 123705863905425) (lf 8265096191712208519192) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866551) (lf 1117015861212676192) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443613413) (lf 1062977066146562152) (lf 16443613413) (lf 16443613413)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 900812289282998300) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 950352989259120652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 801737501835673638) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 123156241842204) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 136347764326428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 116011631509572) (lf 1695823) (lf 1695823)) (lf 15906709681)) (node (node (lf 44531361898505) (lf 112163273277516) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702673) (lf 819749698503360556) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1071931485487497224) (lf 1777753) (lf 1777753)) (lf 8389566573)) (node (node (lf 1261021641035644936) (lf 9150512881256066826256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148088985) (lf 9371954895824997842998) (lf 12148088985) (lf 12148088985)) (node (lf 1843423) (lf 882783597659455502) (lf 1843423) (lf 1843423)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 927837185984806940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 107764891648068) (lf 15638012073) (lf 15638012073))) (node (node (lf 42332338626565) (lf 918841536971112478) (lf 42332338626565) (lf 42332338626565)) (node (lf 95119232770189) (lf 810734802667208734) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 1062965523690389572) (lf 44535523155985) (lf 44535523155985)) (lf 66528305913909)) (node (node (lf 720655664502898824) (lf 136347764326467) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 9371954890327439704108) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950553) (lf 96767761809420) (lf 16711950553) (lf 16711950553)) (lf 8523817057)) (node (node (lf 1946378251) (lf 900803493189877784) (lf 1946378251) (lf 1946378251)) (node (lf 138001528610995) (lf 918844283468480584) (lf 138001528610995) (lf 138001528610995)) (node (lf 106994141370981130044981282) (lf 96768030408740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 1008895936393117712) (lf 2617319431) (lf 2617319431)) (node (lf 1333122667058085896) (lf 1008906378532012060) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8560262138234951729288) (lf 122606687879206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613)) (node (node (lf 918828891648401540) (lf 918841538044854318) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049810447) (lf 783718702461075496) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 738678308946083848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1117027413064843444)) (node (node (lf 46731190542357) (lf 1116971880478375952) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170901) (lf 1008901982364893230) (lf 12148170901) (lf 12148170901)) (node (lf 1810635) (lf 96766419140620) (lf 1810635) (lf 1810635)) (lf 3244301)) (node (node (lf 105014166282395) (lf 9371720692151699734552) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389091373) (lf 9150539936938691559502) (lf 8389091373) (lf 8389091373)) (node (lf 7852597349) (lf 1098971778305130538) (lf 7852597349) (lf 7852597349)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 1144021517937393688) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749897) (lf 1144024264971190300) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947140) (lf 950352991003951142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718443)) (node (node (lf 96217938911371) (lf 900827140340645946) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 954855488301465640) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038938879508502) (lf 7231889363602151653384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147509)) (node (node (lf 954862087250813060) (lf 7822203192758487072784) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 954862085371232308) (lf 12819292339) (lf 12819292339)) (node (lf 8389402717) (lf 738678309348737038) (lf 8389402717) (lf 8389402717)) (lf 3522841)) (node (node (lf 123156108132496) (lf 1008889887736987672) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551833775) (lf 630578720192692232) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547813) (lf 765702101975515172) (lf 16443547813) (lf 16443547813)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 352291) (lf 783713199668314140) (lf 352291) (lf 352291)) (node (lf 1144019321196298398) (lf 122607358771208) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7047274535) (lf 1044931881579905060) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 98966985670684) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 1144026463994478620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 122607359049770) (lf 130305886871693) (lf 130305886871693)) (lf 16040911023)) (node (node (lf 113811198697607) (lf 107214866972730) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458745999) (lf 7600842279266732589100) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777815) (lf 96766150705160) (lf 1777815) (lf 1777815)) (lf 16712114393)) (node (node (lf 10268893331) (lf 7822239221555506102288) (lf 10268893331) (lf 10268893331)) (node (lf 12819292311) (lf 9372062981116543303732) (lf 12819292311) (lf 12819292311)) (node (lf 8389369933) (lf 1071944681774759950) (lf 8389369933) (lf 8389369933)) (lf 3440927))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 783720896249823260) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 116011228561420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 1098975077242667046) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 10939760668) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 756691607138664478) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929432590) (lf 129757338796140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15973810352)) (node (node (lf 1225023080250834952) (lf 116561319788628) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 6051171644292049518604) (lf 6510288969) (lf 6510288969)) (lf 8523833455)) (node (node (lf 10805780631) (lf 9371900831738748370960) (lf 10805780631) (lf 10805780631)) (node (lf 136351657132200) (lf 918836586887086138) (lf 136351657132200) (lf 136351657132200)) (node (lf 12986944728738600517712) (lf 801728704534691860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 819754091852234780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 1004400582968360974) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1044942878441013316) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017453136196747268) (lf 1144021518340046878) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 9150512888952648220702) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388905489) (lf 1099008065611399276) (lf 44535388905489) (lf 44535388905489)) (lf 136905641320661)) (node (node (lf 1204243) (lf 139651063988348) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 819750798014988334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9150593986187708924056) (lf 792723703766220812) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 991329)) (node (node (lf 12550627475) (lf 1116976278524887064) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 1008916276016054344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 1071946882005975076) (lf 1876131) (lf 1876131)) (lf 3277117))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 918836583665713180) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 14966833312) (lf 13893214411) (lf 13893214411)) (lf 13429788191944442740780)) (node (node (lf 25840603766799) (lf 98966986260532) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 9371756729744811786280) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117540287063797563540) (lf 882793497022201864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800631)) (node (node (lf 83418980840616371454885892) (lf 711647914283483152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148056213) (lf 7527109350565335220276) (lf 12148056213) (lf 12148056213)) (node (lf 1826971) (lf 1044939576550686732) (lf 1826971) (lf 1826971)) (lf 3440913)) (node (node (lf 8191210140627843104918) (lf 819738703387082776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 368669) (lf 1144027563506499662) (lf 368669) (lf 368669)) (node (lf 7852564549) (lf 130853696176238) (lf 7852564549) (lf 7852564549)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 927828389891653660) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1062972116733624328) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1062953976670814244) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 107214866432028) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 1144027563506122780) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960629901) (lf 116009885892650) (lf 130306960629901) (lf 130306960629901)) (lf 140203773485231)) (node (node (lf 7600842263877932630150) (lf 954873085252239432) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 7822230229749414133804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827015) (lf 104462732099592) (lf 1827015) (lf 1827015)) (lf 8523833451)) (node (node (lf 10671546515) (lf 7527172381168909221904) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 855775198195269646) (lf 15101305037) (lf 15101305037)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1008900880973791260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 1044957718492545036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257833) (lf 1044931881982558250) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 139651063988252) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 9371720695450234617886) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998051014) (lf 950367285460631602) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16443662515)) (node (node (lf 88520417992841) (lf 123153624596515) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319405306755432466) (lf 8265069181109560524844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973286937) (lf 8707502790911056789516) (lf 5973286937) (lf 5973286937)) (lf 1148555360443678942)) (node (node (lf 10268876937) (lf 1116971880747565072) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 9002749779680795328532) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 89619861569552) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 927840484519739420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 950352989795991572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 810742501865848876) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 9150593953745941037086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 7231754255613330292744) (lf 696403) (lf 696403)) (lf 136905641205941)) (node (node (lf 12013723795) (lf 756683904920027152) (lf 12013723795) (lf 12013723795)) (node (lf 7852171315) (lf 918829989817319470) (lf 7852171315) (lf 7852171315)) (node (lf 680011) (lf 8560036924712169029644) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 1302559) (lf 7600770210677578252312) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 927853681746493516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 91270203179046) (lf 1990891) (lf 1990891)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 878304192119652376) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 1116994970222805020) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 129757338665068) (lf 13893197963) (lf 13893197963)) (lf 15906676909)) (node (node (lf 87420906365067) (lf 900827140072210486) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 8264979106917989695528) (lf 105015240155303) (lf 105015240155303)) (node (lf 729159) (lf 6272631650169745866760) (lf 729159) (lf 729159)) (lf 16712130743)) (node (node (lf 117110136316053) (lf 7822176171160722800656) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 900818889842688052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 1062926485121794060) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 88521357598865) (lf 900803496679899160) (lf 88521357598865) (lf 88521357598865)) (node (lf 11658900732827557789724) (lf 1117009264142909524) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16443580645) (lf 1062957274937262148) (lf 16443580645) (lf 16443580645)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 774711497837576220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 122606285062156) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 8707908128071660404772) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 113262784528412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6862972516324592599178) (lf 1117015860944044060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464460) (lf 1098994318964588586) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16040960233)) (node (node (lf 1187857) (lf 1144024269602144328) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9371756731943835041836) (lf 11879702701) (lf 11879702701)) (node (lf 1630359) (lf 8707745983091911983112) (lf 1630359) (lf 1630359)) (lf 17114816699)) (node (node (lf 12282159239) (lf 918813497142902800) (lf 12282159239) (lf 12282159239)) (node (lf 12282306713) (lf 954863184882860086) (lf 12282306713) (lf 12282306713)) (node (lf 778319) (lf 104463134752782) (lf 778319) (lf 778319)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 810743593928343580) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1098994316951322636) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 1062942977796210730) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 9371729702649489375262) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 129757338910828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 97316510998665) (lf 1144037463741677664) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213615283) (lf 9371900847131911159852) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885013) (lf 738678309214519308) (lf 16711885013) (lf 16711885013)) (lf 9408965512754617893054)) (node (node (lf 7969714099905612644488) (lf 774702701744455704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8254873643) (lf 9372062984415078187066) (lf 8254873643) (lf 8254873643)) (node (lf 876645) (lf 104463537405972) (lf 876645) (lf 876645)) (lf 3195187))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 98964368424988) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 1062972117538930708) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16846250155)) (node (node (lf 7527046280383705464964) (lf 878301994572759086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 9372062969021915398174) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 639585919246123016) (lf 1728659) (lf 1728659)) (lf 1117027414004498612)) (node (node (lf 46730922074131) (lf 900799095143366672) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852171285) (lf 9150539919346505515054) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608356753915930) (lf 8560054939110678544396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 1288081172555022350) (lf 6641602569237720039448) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1024059) (lf 1117004866096398412) (lf 1024059) (lf 1024059)) (node (lf 8929278100447367282850) (lf 93469226434602) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375433))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1008916274136809500) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 122607359000612) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324303)) (node (node (lf 96217938927759) (lf 100066497888310) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 918826691282436136) (lf 131403519221903) (lf 131403519221903)) (node (lf 974919) (lf 792724803009429512) (lf 974919) (lf 974919)) (lf 17114783927)) (node (node (lf 954862087250813074) (lf 7600833256674315042832) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1396180759362289686) (lf 9371864822732938641460) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 88521290481808) (lf 9150539907251877609496) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 9372063005305799114848) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906676933) (lf 792724804888477732) (lf 15906676933) (lf 15906676933)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 1008898681950502940) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 1004396184787566604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 104465417158694) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 123158389325852) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8633913991695749628042) (lf 1144050653250650140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806735) (lf 122608701276228) (lf 61028331806735) (lf 61028331806735)) (lf 15973843176)) (node (node (lf 44531361882121) (lf 1144026468625399884) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686313) (lf 9371765739143089799212) (lf 11879686313) (lf 11879686313)) (node (lf 6510288981) (lf 1098953083654373384) (lf 6510288981) (lf 6510288981)) (lf 1024117)) (node (node (lf 10330573011789929414664) (lf 927820696397660176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711590057) (lf 1116992771468492854) (lf 16711590057) (lf 16711590057)) (node (lf 1827023) (lf 1062927584633421838) (lf 1827023) (lf 1827023)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1008901980485435420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 1004392886386851854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 12752126032) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143965709) (lf 954870333990141982) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 819742001921966110) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1062972120760156228) (lf 53331750412361) (lf 53331750412361)) (lf 68727329169461)) (node (node (lf 792713258540826760) (lf 136352529088632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6863008549520194945170) (lf 1116987273910353964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272217) (lf 882793497290637324) (lf 15101272217) (lf 15101272217)) (lf 1040505)) (node (node (lf 3959676955) (lf 918817891967795224) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 9371864833728054919240) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 801730904363253796) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 89619862355984) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 1116992771199516700) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296258696) (lf 116009886548010) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68726792233005)) (node (node (lf 1171471) (lf 107214061666350) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 6862999535715749363752) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 747685508200841224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 46732801155093) (lf 79173158928400) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 9371954891426951331886) (lf 16443154611) (lf 16443154611)) (node (lf 2056413) (lf 1044931879969292300) (lf 2056413) (lf 2056413)) (lf 3293453)) (node (node (lf 105014166282391) (lf 7600842268271616311320) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389091357) (lf 954876379022393422) (lf 8389091357) (lf 8389091357)) (node (lf 7047258149) (lf 12752126112) (lf 7047258149) (lf 7047258149)) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 107212987154460) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 927853678659469340) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344237589254090412032012) (lf 122607359016998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943823)) (node (node (lf 113810124955787) (lf 918841538850160698) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746027) (lf 1008898683830009896) (lf 131404458746027) (lf 131404458746027)) (node (lf 1777875) (lf 765686708812726280) (lf 1777875) (lf 1777875)) (lf 8121131113)) (node (node (lf 1237015) (lf 9150368766067990708240) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 9150593965840568942644) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 747685508603494414) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 1008894837821472912) (lf 9371954879332323426328) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833759) (lf 1004379691844468744) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 8560054952304818077732) (lf 15369543845) (lf 15369543845)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 417827) (lf 810734797835190300) (lf 417827) (lf 417827)) (node (lf 1144019321196232862) (lf 122608298295304) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7449927719) (lf 1062946280089419812) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499207) (lf 100066497314844) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 954876376337989660) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 950357389318963242) (lf 130306960629957) (lf 130306960629957)) (lf 17114718415)) (node (node (lf 113811198828687) (lf 1144021520219095098) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 783720901484331052) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728711) (lf 1044931879700856840) (lf 1728711) (lf 1728711)) (lf 1121531563521933528)) (node (node (lf 10671562903) (lf 819734305340571664) (lf 10671562903) (lf 10671562903)) (node (lf 16577454263) (lf 1144013269855338548) (lf 16577454263) (lf 16577454263)) (node (lf 6241755165) (lf 855774098683625486) (lf 6241755165) (lf 6241755165)) (lf 3473695))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 810742494416699420) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 122608298328076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 1044926379995037734) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 8322048028) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 8264916051025648255006) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 130856850423918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 15839592624)) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 8265042159511796252716) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967257) (lf 792711609138135052) (lf 8120967257) (lf 8120967257)) (lf 14093884496544902529118)) (node (node (lf 10268893321) (lf 9150593946049359642640) (lf 10268893321) (lf 10268893321)) (node (lf 136351657132184) (lf 927843786141843514) (lf 136351657132184) (lf 136351657132184)) (node (lf 123709890961569) (lf 104464343269396) (lf 123709890961569) (lf 123709890961569)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 837768490630152220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 122608298344462) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 127556100358224) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 878304193193394216) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 927828392979054622) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 1099008066416705644) (lf 53331750395921) (lf 53331750395921)) (lf 136905641320629)) (node (node (lf 3422724115) (lf 684626310076760080) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 7600896323561772761134) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 855774098549407756) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 12550627467) (lf 83571205439512) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 1117002667073142856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 765703206855852070) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 927843783054671900) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 122608701145156) (lf 15772262603) (lf 15772262603)) (lf 15906726093)) (node (node (lf 43432789811215) (lf 107214464319540) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 819747499480105000) (lf 105015240155307) (lf 105015240155307)) (node (lf 9003002018649834406036) (lf 87970057682952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130803)) (node (node (lf 99516071190675) (lf 6641584550441164013584) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154597) (lf 8264979113515059462196) (lf 16443154597) (lf 16443154597)) (node (lf 1728715) (lf 1062953975060201484) (lf 1728715) (lf 1728715)) (lf 3457297)) (node (node (lf 8191210140627843104910) (lf 837753101896597528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1024045) (lf 9150593983432754987092) (lf 1024045) (lf 1024045)) (node (lf 7852564517) (lf 134152231059572) (lf 7852564517) (lf 7852564517)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 1116979577059786780) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1004380791624548364) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8560172045895129923620) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 109964249595932) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 1117009263874179100) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464516) (lf 1044951123436044330) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140203773452463)) (node (node (lf 7600842271574581174410) (lf 1008916278633300040) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715618958) (lf 8264952087519248678956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2023647) (lf 1044939576282251272) (lf 2023647) (lf 2023647)) (lf 8523833403)) (node (node (lf 12282159251) (lf 7822320286348798918672) (lf 12282159251) (lf 12282159251)) (node (lf 12282405033) (lf 900819989354315830) (lf 12282405033) (lf 12282405033)) (node (lf 14832804045) (lf 855777397218557966) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 1116987273641295900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1062965519932293132) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1062946280492073002) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 878294296917508126) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 6862972508620426952734) (lf 7315234853) (lf 7315234853)) (node (lf 999912930287337614) (lf 1062965522482430002) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846348531)) (node (node (lf 97316511015049) (lf 123156242071648) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816619602099) (lf 927836089560449068) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901657) (lf 720657313635139596) (lf 8120901657) (lf 8120901657)) (lf 1148555360443547838)) (node (node (lf 10805780617) (lf 9372062961325334003728) (lf 10805780617) (lf 10805780617)) (node (lf 3959840811) (lf 1008908579434659898) (lf 3959840811) (lf 3959840811)) (node (lf 123709958095008) (lf 792724803814735892) (lf 123709958095008) (lf 123709958095008)) (lf 3506479))) (node (node (node (lf 11074183301) (lf 107212047613968) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 954862082686615580) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 116010289102868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846282987)) (node (node (lf 112711552868493) (lf 878304193461829676) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 1008893186271871006) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1745107) (lf 630578719991365640) (lf 1745107) (lf 1745107)) (lf 136905641074869)) (node (node (lf 12013756563) (lf 783705503086903312) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 9150512897748741242926) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 792727002301153292) (lf 1007691) (lf 1007691)) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 711652312329994264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 483381) (lf 954875279510765644) (lf 483381) (lf 483381)) (node (lf 1925315) (lf 96768433061930) (lf 1925315) (lf 1925315)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 900827138058944536) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289445) (lf 102262903357468) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 130856850292846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301)) (node (node (lf 113809185431691) (lf 918841538581725238) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524477583) (lf 837761897989619752) (lf 97318524477583) (lf 97318524477583)) (node (lf 729111) (lf 792723703497785352) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 117110136283269) (lf 8264898028930557345808) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9371846808334429126708) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 8707908114877520871436) (lf 1663131) (lf 1663131)) (lf 3293461)) (node (node (lf 123705863954585) (lf 918817895189413912) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309487) (lf 9372062998708729348180) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638241477) (lf 127554087092304) (lf 15638241477) (lf 15638241477)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 810740295393411100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 1004392886252634124) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 9003074047650059616292) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 116559171977244) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913991695816810658) (lf 123153624596508) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8707854107422429315212) (lf 122607493316658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960177)) (node (node (lf 9346855575561) (lf 927853686511222860) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524493969) (lf 8264961094718503436332) (lf 97318524493969) (lf 97318524493969)) (node (lf 2023575) (lf 1044909887320621064) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 6715326495144419672198) (lf 9371864802941729341456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711606441) (lf 9150593966940080570422) (lf 16711606441) (lf 16711606441)) (node (lf 1040479) (lf 1062953975194419214) (lf 1040479) (lf 1040479)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 837765192095219740) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 1099000914021089292) (lf 13490512007) (lf 13490512007)) (node (lf 16712016073) (lf 8707908131370195288106) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 878304192522305566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 6862999530218191224862) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 130856850538606) (lf 44535523156041) (lf 44535523156041)) (lf 66528306159701)) (node (node (lf 97317584773261) (lf 136347764326435) (lf 97317584773261) (lf 97317584773261)) (node (lf 133602810945683) (lf 9150593961442522431532) (lf 133602810945683) (lf 133602810945683)) (node (lf 14564368537) (lf 747685508469276684) (lf 14564368537) (lf 14564368537)) (lf 8523849825)) (node (node (lf 2080612379) (lf 810731499300290584) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 1144016568390221882) (lf 105015911276715) (lf 105015911276715)) (node (lf 876647) (lf 882786896194338836) (lf 876647) (lf 876647)) (lf 3227955))) (node (node (node (lf 1105927) (lf 900827137522073616) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 1144013269854748700) (lf 57727112224777) (lf 57727112224777)) (node (lf 972888033719779464) (lf 1098994317488193556) (lf 972888033719779464) (lf 972888033719779464)) (lf 15772246187)) (node (node (lf 918828891648401546) (lf 878304193596047406) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 1144001175227432990) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 720657313366704136) (lf 1744981) (lf 1744981)) (lf 1117027414004367540)) (node (node (lf 46732801122323) (lf 927820693310242832) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987297813) (lf 954858786836348974) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 8707628891700623392780) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 88521357615255) (lf 8264916047727113371672) (lf 88521357615255) (lf 88521357615255)) (node (lf 3959857181) (lf 9372062994310682837068) (lf 3959857181) (lf 3959857181)) (node (lf 1876069) (lf 1044928582776586282) (lf 1876069) (lf 1876069)) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 89620399226904) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 1117002666804314140) (lf 11879653513) (lf 11879653513)) (node (lf 59928820162573) (lf 122608298524708) (lf 59928820162573) (lf 59928820162573)) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 107214598537270) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 9371864816135868874792) (lf 105015105904807) (lf 105015105904807)) (node (lf 581655) (lf 747672310303211528) (lf 581655) (lf 581655)) (lf 16577781943)) (node (node (lf 7822230218758660702340) (lf 774698309066784784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 9150512901047276126260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321749) (lf 720657313769357326) (lf 6510321749) (lf 6510321749)) (lf 3473689)) (node (node (lf 1008894837821472912) (lf 954846692208443416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866543) (lf 1144037459111149664) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676901) (lf 747687703466000420) (lf 15906676901) (lf 15906676901)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 1116985074618007580) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 122607358803980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 96768163971110) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 136350381572124) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 139646433460252) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 14966718544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130857723297968)) (node (node (lf 1224988445433233416) (lf 113260637421646) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11879686289) (lf 8264979109117012951084) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (lf 1024109)) (node (node (lf 1261056275853262868) (lf 8265096187314162008080) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711590041) (lf 9372062982216054931510) (lf 16711590041) (lf 16711590041)) (node (lf 2089183) (lf 738678309751390228) (lf 2089183) (lf 2089183)) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 1116988373152940060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1004393985898496014) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 129755124203628) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 1008895937332641822) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 837756400431480862) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 1098994320709419076) (lf 44535523123217) (lf 44535523123217)) (lf 112434676557187077582389300)) (node (node (lf 792721505079378060) (lf 139646433460259) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8929061901273753084066) (lf 9372062976718496792620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16711885001) (lf 1044923083876270092) (lf 16711885001) (lf 16711885001)) (lf 1040481)) (node (node (lf 10671579283) (lf 927825091356753944) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 927851482723237960) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 90170691551268) (lf 1925349) (lf 1925349)) (lf 3473719))) (node (node (node (lf 4765048839) (lf 107212048400400) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 100063880069148) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 122606956314666) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13429788191944845590572)) (node (node (lf 25839664226315) (lf 1144021519413788718) (lf 25839664226315) (lf 25839664226315)) (node (lf 1360147563759878182) (lf 7527082322370501181480) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 102762974726248130400632852) (lf 765699906710355976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817079)) (node (node (lf 46732801187861) (lf 1143993478645252112) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1116988373421981742) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 1062946278478807052) (lf 1810587) (lf 1810587)) (lf 3326221)) (node (node (lf 105014166282383) (lf 783709906368053272) (lf 105014166282383) (lf 105014166282383)) (node (lf 434221) (lf 9150593980134220103758) (lf 434221) (lf 434221)) (node (lf 7852630117) (lf 107763951992900) (lf 7852630117) (lf 7852630117)) (lf 3375437))) (node (node (node (lf 79790579942186610048679940) (lf 94568939094044) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 954875276826345500) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 122608298541094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943791)) (node (node (lf 113811198697611) (lf 954870335869190202) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384971407) (lf 9371954888128416448552) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827033) (lf 8560054936911655288840) (lf 1827033) (lf 1827033)) (lf 13872496543863466164312)) (node (node (lf 2080579607) (lf 783705508321542160) (lf 2080579607) (lf 2080579607)) (node (lf 12282388631) (lf 1008905280899776564) (lf 12282388631) (lf 12282388631)) (node (lf 6241820749) (lf 96767761825806) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 123156108083344) (lf 1116976278794076184) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551768223) (lf 1004380791356112904) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041038983332) (lf 8707628904894762926116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p25757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd6c66c81c91dc608a4678820106ba34742f38347007608643c888350eb620843c6883b0f3234142ed863f0f3a1814754cec91a2d1e76107822919e208043ce829d004202bc1a28cd506de017411f479d845233c410082d505d21e7231fcccf0f4208a4678820119fa028c06181150c7e3aa4142463f99fa08a416a82d91a360c8c34b82d08bb7333c005835b19b20724771822919e208041ae8d1d0bce0d1c01d82190f2620a43b68791106a1d6c410878d10761e843cc8d050c7e176c2388ecd018604547738cfd050a0b5416c8d1b0c920b441914ee78c7e08a467885e70c9a3464390865e9d9b173c2df822919e200ec1078201000a0024051816519fa135c26c86531a22346c2168607002608fc1b783448bb718fc1148cf10bce03140518cfd0c9a3b32005c35b19b20724771822919e208041ae8d1d0bce0d1c01d82190f2620a43b68791106a1d6c3c7883d10361e3441d88151a0a083c127827904c60e3c68b8cf7068a18140098029028a059426b84d91a22176c2df863f085a10ac238843f018a189c00586b70b75176e26c8d1109ae18140e4822919e208042f3803b04321e4441a875b0f1e20f440d878d10761e6477380c508e2109c21f85da9dcf08a46788201013e0014051823d19fa0b5414e4ee5856e0a6a771cd05068e0d6c66c835d1a3a3b7c1148cf10402179c01d82190f2220d44108ec90dfa345a770c43700553b7e354822919e208042f3803b04321e4c41488310e3a1afa764c22919e2179c34c869b1d913b7620584d908353b6e10085e706a6085276ccd191daf1c8472d4ec99d92346468d86410cbd3b56243842c9da719a42ea4ed180e2092a73ac0511ce934261a3820b045233c4746834906a6342468e837d0d5a3942767c1c7038a00aa766cd191d971c843314ec98e423462763c1c5078d3b163568d1c9d87077c6734ec189ae13646888ebf881a122c2164487890e120c2b947b390761eca3bdc1a10eab1d543bd48338d8605943a7c74f10653af632086030cbe16ec40f883b10293aee206842c9d73102c20e86c30f9e3ade41488309d6b01ac12448278bf608241b3822c8ea31d444134eb390761e62758c7b5050d3abe10480530bfa08c23cec23d00ba33523a5c74b0f393ab6207806d0956185421e47478c860a0a114cd050e8e08a2755c14706513aa632386431a361a5c68c4ea7881a014c2fe84289d4b103402985fd08553a8e29a84e89d43058c3a7c74f0edd3a5641687b590761e823aec83d0f69126609b8ce6892712642ad84928e8f082416182c1056a34646678cfd1d423a5468885fd0e8e09ac11847479d2a34442fe82c31a320b0466782b519fa3a84321829f068e0d9466c874706b234223acc8090eb91d1e01a81c9081a028c10283af028e0a1c3d087470eb21dac062816508e2135c2164e958582333c15a8cfd01460b0c68c8643040a0a7c2f0847900723a547518d09075e0a1c3d087470eb2207c062866303921c8466c836b1a393a8e01c840b06be0d8466c8d1d03921364062841d0eb61f3641a87cc9d2b0b0466780390586346423c85e108160ad467e8ea10146190c102829f041209ac11885c10bf634743908663103e20843a3874b0f421f34143841d075a0ebc26c8d091d2a3362750c0a30c86081414f8209002600b40298225009e344466c840b0bc211e40e480c50eb21d6c3a3874b0f421f34143841d075a0ebc26c8d091a3a1ab41a1422984d6082474f8d111d420044016804b009e333c66c8229045a0d1c1ac83671a12347410381470d5613640e481650ed61d1c3d9832d075a0ebc67e8d0d05ce0a52114c04f19b2012c667802d0026004420582090b7e17042eb85f10bee17ec1148d171a32347423c84d9083a1f2c3e687470e961e6440a875b1d4633f405182ab03920312751c29905aa0bac17482e51a36335467b86410c06017410185bb04821aac1b783411a113a861358e9f1a220824115822f068e0d941ac83670b7e175c2fb8cd91a12347468c814709b2081c35587210d8620b43a387b3065a0eb41d78cfd1a1a0b9c14b4e9f8412014c2fe822e9d3b208474dc8350f213a662f1803b04313a5e32b80b505353a560a583429d271e8441d881e9d23162c29885aa9d1f1d84088c8430f01043e087801902213a36678835119b13a2e057864d05393a2630b86490d253a1e2cd872d0ada12b23edc82b0fb53a162cd853b0b5939b62cd8e6c9d0702ac15b80d0993b327464d8518984b309461385189d03195414c4e7f8b3e102463b4e7d879639ee38c87170ba939e672c81eb1cef0704015445f886a10dc126445988be140422c4e75881a13842fc842c8bb7176c37e862693970b5407289ca939b194432785729397272c07489cc9ce72034738c83f0fe91fde2c184dd03961fdc3bfc8390efd1fb6231847c8ea71d4c3f64e6f8a72166c735855b0b5139b623284ae9cd710cc2cd84ae9cd31c543984e678b3616342d44e6588ca123a731c653053939862cc852f02fe075472fc1a11cbb1e04421877090931bd420343c58f12204c42443c3878a15c41e14e5b8c86197a72cc18d037e07aa516ce5914d60f445164e5987a60f9458f4e578b3206dc7294e5583860792193c32706e9394e0c181d0815b164c2ca8bde815302a405685729ca3052c1a04e4f8402085a726c04901a5) (q (ReplayFast.packedGroup 6 0x1dd268dc6bd0f39346637586e70ba92fee05e852d00f210c45fd81a109f61dc442187fc907b1a1c2564781907a1e02684c7130e221752682c4d30e221aca67ec5930986169267bc4cf1d45339e07b84ae99b3133c2c784e699ab133c27344e3883e138a667c0750341332626784e295b339740cf47c382fe1f0a04ec59f07fe1a24399409b8136003c04e47918c621e4250aca1507d22b62347c68d0d1e1752605c6c70d9a1752604c5ed0db12b7619783c2942f19ec420c6810ba920f6421880a9063070407681e28f3b148c266879c905f193414c481b9086210240bc6370d4d204e1f881931ca91f4631b86a48b6f0fcc2db47c5886611723e1c599037a07423d1c0bd00f233223d0c83f0fad1e7626f819f0f331fd441f87728f231ba42cf86290baa1c4c33d872c8f13204c3c4477d907e1df23bcc1871ca91dbe2cd8e908eb714a42d24217807e085a31fc58f083e1392313c52f0341186e2368e6a8c33186c30c85188b6f1c542dac6f50e5d0eee1dd86ad005217522d9c20b0c363b42145c28b0ba912664098778890f02ac06840db8c9a02ac15f829a81af035c00880da8773191c16d80a50509099e177861104ce3ad21abc05d05ae08041dc823d0b6616dc10a8357029d0ee610087990f3620ec41e878d0f4608542da814e80d304240348518874b14042818e86850720a43e2414f814a0b5c1424145841e0bb41c58246805b162c273400b815e0a0a001c63f045233c40018d19055e08a467883a5199e00dc0018d19028a0eec68e85e700160eb41078201029e1c8410c87910f2620d441487c310620fb40e4802d19b2135c1ad8e510d521b0a1d2c0031a3208a46788145077634742f3800b075a341410083b9056e33f40a787210c860e9410c878d0f2220ec41a87a110421d1c143866305aa027c05284711a1a335409580d3001e3b0c08443a58006346468283b9056e33f4321814507763474390814f045233c42f3800b075a083c100800100760a1c66c87a506b6394441a86a90f2220bc10a86bf049e1be41d243b9800634640a283bb1a3a08a467883b9007633641ad814f0e422c4a1dcc145029e08a46788145077634742f3800b040208643ce8791106a20840018d19045233c40a283bb1a3a179c76b43578f6a1e32001c00b06ae000c1dc8d0c885b003c08443bb841e0d74356834086af002c1dd8d0c80070514682820f045233c46048c0b000611c424381651a22333c2f4803f06ae12642168499045233c401f85e908160514100814f005a086426b8795083a180e40487d0893308a41568cf0885b08a46788201018a1d6c41a8791029e08621abc09f0146028467e8cd505721934141c2e9053100b60e48cd919ce0d6c0d581748007002c1d68d05005a000a0a7c20f045233c41a383531d8a0d02016c2b919fa0b1466780a3045233c401b829f04021a6c34b8d171a36053c3238eb10f19000e0058627045233c467e82a1000600b40078cfd00160eb4682820f045233c4100869b0d2e345c68d814f0c8e1e3441d87a105060b5416c8356878317042e6867080070f0404f8cfd00160eb4682820f045233c410082a10d361a5c68b8d1b0bba191c30182870f4a20d43c88817029e000c01d85bb19b21aa41ad8e50829f08a467885dd0402053a1e0ccfd1a0a0f04667849901a90f061148cf10542002c1d68d05040200dc051869b0d2e345c68d85dd0c8e0a1c3d288350f22053e10c82171a12176a0a2c0210026053c0a2829f001608a46788c0918160ab415082af199e33f468c83c101b20596242848d0ae50516114814b19b2002c19d8333029e05140148013004234141078e8d1036346450b842d1a3a17cc1148cf10076080436a86d90e06135c68b81650bba1dbc10c88090f2910b61148cf1007608042f382190f2620a43b6816502c2135c26c842d0332344432583a7074617d421585d50a7e09e421a845c942f07246738ccf026e0b14068481b829608a47468cf10402336474c8791106a20841148cf10bc6002c38f8e5b0f3b33f4313c3b71a19176e1298cf6885b302460584d709b234442fa8ed486af33dc1318244801734141148cf10016083c31f833f0d5a347419e814b19b20d5c2ed8edf0df208042f3803b04321e4c414876d029e051431383a703920664667842d02c51e3e56e83d3142d189e2ed800b1a0a083c1148cf104020cfc19e85c10ba21ab400981450296347466c85e700760d5c10c878f0f2620f4414881b0eda05940b084d709b2066468883a7074610ac37c824f04f2098c21f8d1719ee181431345db845233c410785db1a09002e682820f045233c400585db855a0a841578ccf19fa3464055864d1dc9002e1ae8d1d06b63364682820f1dc6002c2ed83450c7f0dec68645db845233c410085e7068e00ec10c8791106a2084010801319ce04dc74180d101a633f416285da885b00a400980211812302c26b84d91a2210b431f8cfc885b0adc7728e970b7e195421684890ae518fe26c8d11045233c410085e7007608643c88835104218fc2fa8ed88c7f136468884d70052004c1148cf10bce10b476085db88e2346439086430cc5002e771822919e208041ae8d1d0bce0d1c1ad8cd9007608643c8883510423414667800b0c7e33dc2ed82531d5118fe682820f06fa0d1400d824505da34322edcccf0016) (ReplayFast.packedGroup 6 0x3db63f587869ed705743ce4f698b0e1df43f081cb0aa211f2024c04901a13d9e37883310d653d962ea8f6388d619f425647198e32002a7b0c1c303d53d7e3c287e910553d76762872c939b104c24944a9939a12a42374f5b886612ba7acc18103413d5e21884a0832b011c213418f832a063a7aac53b0b513d4e28085a89ea31f8c3fc4f4f831a00aa7a6c56f09693d2e0f181c308051b6e23284ac8daf1b6c2e086d69e9314ec78d4f4788c612827a2c55109413c260c681509003185c12643b387662002401c58702b63c223a6c74d10053d0e31d8458833b1e640ce4f418b1614c42d44f3f80a617f4119449f88c6127a79eccc919aa05bc214405180a210a2799c79909b93c2620a84dd0ff61d547584eb98a76399a755c1811d613a5e2c18f3b101e34747584e7f8bde109273cc637108710cc22a48398a6a20e241fc0670a3120ee2f985f50e0e144c22a48398b1616a20c7c18f005520de23d849f106b1f943ef482b8b2a3cca226c4bf089920a67838f08903b179475c48198b4239e23fbc4cd0fed113e28f844e902b1b9477143bb841e0eea404c5a11cfd164e2c98e96842f17a410b414f8406053a403c2071d551d1e102874683a716640e9423b840608ea195c20706550cb6103832c8653081c194423d840608f2120c20304810a161028284850308141404287840a0a1a20cc40b0831106e205841a883b102c20e42158402085210cc201043112862ca84a089bf133426f44db899a136a0e7c599039d07562cc81d48e4f165c39344a78b2a129a252c5950949127e2ca849e8947165425142138402084a006c83500191f8e41587e28ecf20ac3b3479f90561e7a3a4c8390e91201641c88368fff20fc3ff47e1907e1f82400c84310011f1e3e3881c8fa71f1c3e9475790121d5a3b6c8290ed916ee41d88150b75200e40c85ba8aab201c2aa4801900615523ffc8050aa913ee40084fa8e931ffc27d400d8e92003211fc605040608fa0e8c59903a13cee29485a58b26169279cc3b7052e173414a80210685138e299858f09c53c362a08f0c877308141dc400b841a002a75ac20b1d693a2e1068e8a88bf082c22f4e81841a3a02734c59f1cd1398e1068e62846708241194231841208c2212c40d084910ae206842a8d67134c359415189aa0542116c209045908be104822e84570824115424b8416092a126c20b04990a5610682948b5f166c2d745ab8b3616aa124c20b0491091e1058246848b082c12244eb899e13aa272c4cf09c913a626784e888df10442374427881a109a214c40d085112be2ce84ae887b103c21e429d841a0a7214bc20d052d0a6e106829a8533083414c44b18b3a12c2256c59d095912ce2ce84b2896b167425a47358b3e1cd2396c59f0e591cc62cf873099e308a46784343841e0d0a1a2c20f06890d061078340867b083c19e433f841e0cfa728c20f1ca107a62d081e883c716840f14e558b4239520f2c5a103c9079e2d081e68e5f167c39747338b3e1cca76ac3f11da934163778d0481b7083406d42678416099a79bc5391ccd39662d08e58889f131422741eb8b4207aa79ac41508953cce0e7855109413cc600d81769e5f06043adc5290b260684743875a9e5b119424a4f2b8a7e3ca631b87069e4f01040494f0182ba3c02792c60d0c793c8e2c58ec29e43167421985189e3f1ba404e48318b4220c278ec4d919513a462cd8e908b63166c29f85b08feb1fd441f877303353c6e2cd85b08f4310c43f6844b0f421f8278cc1871d513c5e0f780888ef3166c0f787789e2b16640bf81d09d33082474c4f139a3a06823ecc8390fb13c4629681a09e1f03ac7304f0d830e07b404781b49ddf0ffc77747b7906a1eda785c59b03e216ba226c07b08993c262cf86870e5a1cc428986f5080203e42594ce78b4210cc673444f8c4201ec20a844e8b6b16841fe85b49e0f168434380f70e5a144c2594f058fca1f52781c0cd0055137626684dc9e031aec3ce45a98b3616a23b2c15b0f39113622681230fb220e43b247ad90561eb41714eff8fca1d8277ec1af08b93bee3c287bd06f13be63dc874d801a20243a64ef782fe067a729c077034116de2cf85b6907b166472947c9886620f23b4c7c90ed120be68e87648fcb210c3f241a3841a20ba0cdc1a309de066a2d6c59b03de16b277ac7071a0a1e42777c59f1ddd3bce260857d0b26118c77887610ece210c41587e51022128427685a489c7133c2714ef1817a12ec090463f899e18fa226c6210a5601ec21884bf08993bbe34487309ddb1bac31487069dd7146438386370879388e70c8d8b05b6388a774c59f0dd21cba773cd031c3a09447004ee581ea07fa758c5231d611ec63e487b09dc708dc1bc4edf90561eb2273c4cf09cd1dfe026813c8eeb161c05e87750efe072a76cc16f02d200aa76ac5a10326070c0f54ed188ca15ca766c58302b605fc3ce48138aba157c1e340898b42204a041c089010600aa764c4cd082a136a3ddc8430f7516b629e85ac8d1b1a3476247fd90861ff427d4ec58dde1bcc2ea4ec38b3614e42d44847908e1fae41587ea9d8301e40d04eb182b6067a193c6e1064d3aa62d083f91ca9139e0b684e69d47134c2b94e998be208b274bc52509921692016c4cf00591e2e3e4878a9d2316342d54e8d8f0a0dd43dec8390f793a1e4078d1d9072))) (q (ReplayFast.packedGroup 6 0x31f416c823c842f16742cf85a10d2a19247448693194231f430085dd0c4a327c1ab844718863014093810e800b00146538303060a31f41ab8c42800b0b5432383b9050a310c0028301047a31f210acc99183e202414f8347057e32942f182150f1a3acc10b82d505f60bdc17e8c4318fa329c02e823c842f0d1c65285e3042a1e343d98c990b3e1684204840706de0eb41db8c97100e0cac62886ab06d232aa100c2010a1a143c28884ff042e084c76d8c9d007632ac2458e7518a11386100829f042e084c10a8031007617742f385e3182e30341628c2b17fa304c2708c36981b303462a8cc7197a1386270842a982f330c1628c2c968f1c7c32f480992d2305c404831518e908f6303823c9013167c2d08c7710122abe82e840692f316742d08aaf168e039c4bc4c1792d2305c15b8c7498470e440fc4c1d8b3a167c32986170d252bae2ce859f0ca6182c3494969a0ae25a2574c0af1cc52a8e1b7840892d325a45518969183a086c2b2856306b20f2c61183af15dd2a8e1b3871d186d25a610d85650ac6166c160905912d20d641e58c97075e2bb24b4c2c120b2086c82a83590b3a15942b183cb192e0ebc5518aeb12d2033c64f84b915d1415682a82c11886029c094822520be034a830c80b1f7141762b2856320b9417e2cd85a1019e07ea7dcc51d1f71417619783ca954716742d08aa301ce2baa82dc59b0b4207e282cd057190a0b0460e5057856a0aec60f50558436305415d82c718da317c2b2856306b20d9c63183cb18e20ebc3908aeea0a700dc10943738b3a1684057806b02250dc61b984f906e1414629f85430131413e038806b095d413632682b900153a762f1904d1d3a1982826c0371c9d412e17f8298a09310c425e84a0a08f1ab41a050458082049c81150438d0610e425644238b1e11943358423091d10ae22885ef008e10aa240c51f090141062f585f30e0d3af62ec8ebca07f01ac1bb478189da13dc2d2878103a140f614b829d01560b4a81dc2bb00960362718c2bd2055382617582989beb37d412b825319e937d66fa8cee9ac338241568d60885b10b40694e2d9c0a0a847164dff8ca63f126aecd5d055a38126abcd631ca234ca6a5cd4b054e0ab46ff4d4b9aae0a846a54d519aa238c41538d669aa30aa41598d50a05317dc814822ea07317dc117417b8a3a05ea81bc0bd024940d62fd822ca06734e41508d34a063012c115502f8ca60a5a6fac2551be940b6136822aa05717dc1165029802a005c762471983860f1c1e1871903cd409e25185478a8e16922a6c54d0e91040e08180fd005540960269023814e034a810c0ab01a50dde12686f30c2e1cd2103c41f1b49080e101820706ed407e3c387eb0f0a166407384310e9240762a684a09ef31e0c05e85871ef1406e2ae855f0791406634487330e62140c379855d09ca33542fc8d08a02f11b4015463f8a6618fa806c2990ca619343514e77a01a07a40f381911ced405676287328117022c042802a9fd3012c7f4468d8e5e1a343984feb89923faa809c6870d4940460488140a01f18943e387969e87070c0f34dbd887603cc2574da581223d0a6cfcda50696367a6d2cda506a236f2806c1bf031a0792805c6e506e93c260df8f08a01306fc2b950078082034a802c4630945400e05e84151a610c9e1938ff31ef91e760ae879ca0030a241e14f958a723e527a7c1911e9d2b660ad8523036e2b627ffc6791b0928260c0817f14113ff607a81e89ff70b4c74582c89ff31f6437e84489fef16342d747658b0606043b24f15836e3c527fac52f00f23d62193c183064d346e0ae8d1a9fe71e243e04ff181d63f367e681ce890315fc20a84809b3f0d246cf479d8b021e7256cc18315b220f236fc6e10dbe2e82798cf3105420ab46a74f319a8a0a9c6fc49f3801e3cc2293c52713e53fbe0bf8ad91e293fb607c81409fd701e43ad49f38a4214bc4f9460d8c1e183428c49eb8a3a148c28f89ea93eb27d42948be69fd317dc1638232833f06040cf4fe7882a13727f2c0110531346e2c08d1a9fc70afc0d14fe185120f227efc28f0ba93ef67de84549fbb1a243994fdb82b2067a7ecc6870db505ee3c08fb882eb05ec00981749faf14fc31b84549a37060468d4fd586720cbc36c4fd3815e00aa7e8c10709693f3e34586a49f9b3db42524fcb8ab616a27e4c63b0d4d3f1e0ae819e9f8b02ac14c4fc38f761dc27e0c68b09613c9e0328f269f7f285c3964fbd808e3aea7ddc6891cd13ee62bb85a49f6f1a1c2564fb581ca07527d9cd090e593ec602582329f5f17cc32485d49f5b01dc3ad4fab865e3ea638a83c69f4f039c0e74fa580ee3cba7d1c5f508513e8637086fe9f371cb43398f9b09493e7e0db81d09f3b10f428c4f5181ce3d5a240c4db1ea212027cdc7ef0f16074a7bfcf7f039d3e663ea84489f2f17e42124f958c7611727c9c43309593e460268426893f10c424f4f8f81e600aa7c6c42b0bea12527c5c0fb020200aa7c4c7810b493e1e374872c9f07168428985071f053e1619c86b29f071cd40ed85729f0317f475d48118fd62042406c4dd1ce220342d24f7f89ee12827bec1bd10793dee29c8f1a9ef31df40e54f69817a3da27bbc3fd03c93dd605380d4833b067426f4f5f8b02057435e84de9e273c4c7af4f7387f23dc638a872e9edf1cb433981d50946) (q (ReplayFast.packedGroup 6 0x155c19182f70f26035c62d83b318b2010412980d118d6006434d809708a2123a17bc5650ac60d6417b44e198b630041d98255040231aa17bc3c705ce0f2a172c75d000a0854003803705ca0c8c09a813705ee3164600825718d61844311824686af0cbc20442e58aca158c17682e507910c5e09a8f26842b0c141cf821485ef00dc00280070aca158c0258359045e0f1c1e585bf01560bdc14c40378b42167c01b896918c90afe0259038840317c40b0c04b045d00de3118404800b00141008c4718ca1e4c0988c98800b08041a3859f0b361684002835906ca0d9c01b8c0f1876311461c8c4903f200d40e481470d5606641c88161080a1dac1d687b3065900de00283590aca158c2cf85a1006e102420282fb079500de1b3859b0b420e4c1c881f906ad0016100859d0b42001401b8c59187a08fe09882f1021d00de1008005000e167c2d08037181e30ec4048bff055a0c5c50a8251057e08fc61f43178b3e166c2d0838f0736102418b81fc806f0804002859d0b420bc408781310c81001660f897918ea00dc6308c43155e3014002824f09c2094463e830107062bae3088246800b001c1a3859f0b422854109838f0f1a102475987b505f600146424aaf8b3616840d7812d03f925e660f82ad18e9080610089698b3616840fc839f06091e6e59c873f16811d762cf89690e7e1d0c581473b8be209d4323c045045d08061008c610c83167c2d08c6506361024311c3930609080660a820118de3184003869718d231b408c82b30e3e25da100cc15000e080415682a718b2318462f826b0c45080660a80070aae13fc630820104d63a7c633836506ce312c66a8c71039213645154201800e0d1c62c820118be188c12790530f1a3acc323826318b5188e19182e718c9080662c8037068e0ee43d28e9b043217742f18c6b18da1a6c6304007800e0c5410045118e6e22b21abcaaf06ad080663082010b3e168464c8aed080908062b18565000e0a241e5835d04023182270cc75180a095c65043298c22092a100d05b073e08041ab43058b3e166c28883570e861ce45fa428586521edc41040078b3e1684003828508123262142c391000e085682d8c60800f0854003859f0b420c1434c831f050a10241c983578b3e166c2888bf90e7e2fca142c59b0b420a141c881fd18c90a161278373196631fc12a8284860b168418f83570b3e32dc182840886af0c7c10a879318ca16842ce810f0b3e10241c983831876316c16e83568767316c62c825118010ec672d8e9307710dce30b824686af167c2cd8b6116b61cec5af424186b20f1a10bc06b04890856120821719320904003859f0b42101c10a828d06e613841d88c7d180a094463a42178482085c6214241842e16842ce831f021e1e4c61d421786ae085c12085650ac60ecc1e4831f07aa25e21abc217048216742cf83b319120b6c16b8cb718fe3a241ab46078c8219821d9c2b906af1c7c65a42419932085e003859f0b421024203821506de0eb419783830762085c575835718fa01741a38c97194e080416e860706d20904628879b0eba201a1abc2150b42167c204859b07220ae40fc8622842f085c15c8357168e094c1d94bfd80ca09225a3c71f18f12bc60328244955f1c7463846238e3e31b21d8c2bd07610ece38f8cc287630d9c38f871d198d0d5e38f8c80842f31d4650825318f9080638e8caa800f085c557829f068e001c189879318ca316417882e705da30ec62f835718b5001e10b8007155e080405c859f0b420b241448c9906f6101210bc007155e080405c8217059232642cf85a1076e101a10bc217042a0c7c1d84217842e0c7c3c9421785722abc100829f068e16742cf8c5918da414c2f187970f8e085c637865315d61a4c63586010a22188a10bc34720a61e5c3a88c6d0bc6085a1d8c79318c90cae1d883b2800f001c3c98af106560c7c64c4af1800e2bb62cd85a118451e4e2cd85a103f5001e0038c62865715942b1859f0b421014188c40900ff0a241e54007868e0a7c1008aaf18b2414c3ca87570f263adc3c687b3006e16742d0831115e20da463885e70d562bb41e983e9065a0cac35f800706de1be41d48199035a300403f8115022e318461d8315021d2bc662581c915d90c462cf85a1071e3194630831108112abe2b285630b3e166c2d08aaf06b20f2c1e382b5051210241c881f918c12abe557821b07a62bb62cf859b143a1cfc5114aaf8436167c2cd8aed0e7e2bc2551ca230e7228824b4c59f0b362bf439c8afe86e70be41b9423d80b608f2404c59b0b4204e40fd45118b3e166c39e850f8e8a1d045fb450d888e1892270c59d0b42018408943058b361684637839103f90a162cd85a118ca301c0d781fc847f0e0c204420190120a7c1a3850d0a1e144427f820109c21e343cb8eb30ea20a1415c82b7186230942f182e7047e306460e8217186508fe17382b70b3e16841828c0f00ba191c6198aeb185a2a8c11f464780ba0b7411e430585ce16742d0831f021d0a16100831505090afe15f82f105da30fa15fcc4705de31fa142c3471012080427087970ea20a7c10a8c2719120b1465a85e30e3e396a10bc641168d08562cf85a1155e1022100c80912d20a7c1a3859d0b42307c64c821505963214100878d0f2e3acc3da87c7000a085c65383b91886029c089806b00ae) (ReplayFast.packedGroup 6 0x39c29285930862202c2a387e510552bce3448f8692db25b403c8af2a0eb1a4483a45bb8b761afa848c6e90e0e18e41d1508f81d60752846c8110941422e29a8cd8a11318dc22c4f2f80fa3cba843c01f004a103c08484ae9e8b1f9408880e703aa074c27b8f44a10b05fc0ea508381ca048283ec63320f9035602580d4a10314141c6507f81ca364283ec62b0ba911a623480b6a0f719bc24a507984ea1a9a83ac0f920e91db63b687cea0ef15dc26d507588ca12c2211c4cf0b3a119482184229da3167476850738b3a11948218e650cd6199c751507188ca3f024cec0eb133941be0de8c708a8f1e1c08887eb1016151c250506d8b3a410c7514ebf83a60b8476f87868a931cb4339902703a615242a885a51022128a211c4231d7d108623290430b3a10cc7b18ea30cd610847324ea38baa39ec751506b8a9216927bfc46301ce3dfa813c78702221fac40590269c4f18cc22a47c988ca1f22708c4390965345e68b8e1104a2389a834c4390a310f161e281ce9a0b341450b44df82b6137a054c0a901b1305e60b872ea0cf17d475d5065809e05e2831c501095d208e14188228623157c188881298b3059c62c505f864a3a3282ec18303a9416e107820b071940b6197902ca0230c848084c3f886630fa82cc20f041a0f0a82bc66f063e0b4a225c431096e112a77dc72d183a285a771c1831dc520f60c1883d046e3bea82ac7ef0f16073a829c55d20971cbc39686890801412628985031d1318ec7444e5f82fe397c0e7503b82fe060c4f24e6d887639b27acca9114f21054541499597463d645d249919346264420a899498b3071462c4f8d9f1a12422ddc5bb105940e65a880e712fd3c9e79381d28d931b243594ea187ee40023dcc147005e3a843dc502d87de400280bca73096e2a1a809c09102853fb603581089ceb105473a8fda9fcf0e94343855b0aba12b47f1c5130e593f6e25b849e9887163462186da9faf0f845374fbd82fe1af2756cead0a313eee144901a9e8f12e47a34fab88623db273ace751f553ede20a8faa9f6b1da43fd4f8f88c63e3a7d5c5210afe136a121c3ef04860c641874f6d81ce118c7b640d5857603527d0c5f50849277607389dc9edb07547b68f8e88df195c23747ed89761fb275fce7b0ae513ce07384630b0a16640de870903a63afc3c184f30ffd3e3e25d84a09ea313142318f509f0314243964f7787ee3eea016c53100593d7e29c843308ad3b862078ee09ebb10cc29c8fbd18d53d6620a8baa87f71bd41fd8fdc9e4f3a3c0904de99bd239fc6f743a58d0e0e942d44ebf8b323afa76dc6f50e593afe23180e7097631a40e784f11d3b1ffc3c14e9b8c761a82749c75701010d5e1e5835707913a26048845c9ceb1fac3fc4e218d0e12c2704c04b19311b562e185d10da9274603081089293274403d89488e9b014c7c0415582aa1d32702c82f024537d61b28d31809e08c2683c0a70211331e2db8bae99870914123806f0c3132f6326829a996f082410682c88297052c1ad8340996b17dc1184cb381ce1282655c061012505862fd82c102c1329e2fc804d1d75329637a873289ff13fc2b94ca18c9a0a5a64fc5f70465035605580d4993b03bc7c74c998bf608c264bc5f30da532063438c8099131a2c07c84b0990b0a241844c818f92404c2b6846b0c663d7263fcb8f00f2261a63ec6930d4931d637885d318e931e621a861c98ef197405f847e98eb10cc790875d031d31c607281d298df2264636c00f00220422635c5390f8931a623180e7039e319e7b684a098cb0d0c1c64c63879e0f541e88b1298c318b431a8d0898bf381c1508e2e98b7103c2688518818f031c065802a98b30ccc6284c558b7e171c31e4c51830a054245ac31b1fd9226622e84570bde3aea44bc897113200aa443c889110e00aa459c8b3116a00aa625c8c1118600aa624c3f51e85311e1fa8e54988b03e47ad4c438a0216aa61fc0f90d2212ca61ec5ab0a021414257856f03c530e62bf8fe68f3b0ac474e46bd8d7a1e7261bc1811fb502c62ad80b0907717ac41d4c338a5e3e824fac52713e930c60c18fb487e70fcc7d54c0d8a5e3d6218bc59f1819099613283169857194c7044c27815640ea612c0452059308e0c98f76983f148c7af47c98b3e1f22406c51d0aee203233fc5310cfd307619a8d04983312cc258843b202d305e37986ef1a12285c39844a98ae602c605884a8906f118c41b4c158386078a609c4632091303e3a1874512793036268840f0a861ba428c4c078e862492602c5310b163322600c26d045d2ffe10882af1a952d1e1de8572890313142404b05a07a0b2a4b4c0bd1a61245e37a89689217245c25c84c31215245e48b84bd12112bb6208840f1f6d2abe6fa8d071c0a09447104979881a103c7eb497584de08024b9c54309a2103c376896983161462404c15d02b222620bdc17b03a11e4e1fc81f88ed7247448a8415124d1d76077846d095d19fe2c584e48c830a2411382c88c470fdc7b845658aca2c1407289748acb03ac07389728aaf02bc329904a89c301342fa8ebe88a31a1433f85d48767003c0088112860b03a456342f787261022172c0ab1fc50856107820d079500de35985d4800f19642ea4005800a0e7418240058eba0b9410a8005000e00dc09a813709c100de3ae82e5042a00dc00280070ac2)))) (q (q (ReplayFast.packedGroup 6 0x1076061810e82c713642f0814702c6197420e416187060dca01ec2a92252196c14f8db90d8610fc6e88dd31a72012c6e7826b007a08ac1b28da0807b00f40b04ddb807a3b726e8d1291b720a7c74f826b1b9d1b0e8948db91b9e09ac8948db90cb60a7c3618dd7040234e2361d1291b720a7c36187cf809e0d9411546c3a26e337c8948db9053e3a7c6e984450066373c32d8da11a72058674f8dd30bc2012c0b0822b1bb60d1c26c8edd0f9e3adc39086c30d560d646e851379b9e44a46dc829f008a196c1368d39026a44da89cc063034e024a89bcd4b01a144a632d8dd89a7344a469c82a91a8144d66dc82a91b85376615782a11bb144ce13b81ad075530060228c00a263144c383512f854e0ab46dc512d86ce09ac815512b854e375a894c2b3054e3762419c29f01ad0d3e26c803d028e1aac1a78832903b136401e86ab069e2072893c74117b144960f88088a1fb06f487e512385de3fb27e5c5391f963e4a888d1111871308e61185710b6944860ff81fb030e3d8288fcf4f0a31447621884bf0949446e2b48f8698ef118c63b4ef58dd23bd288cc6e921c61c1a12cc23704b1445e3a18b86a22b0fd43bc511382b61372888c7f30fca3f6a887c6e91ee144362c585310d9e301487c8f3c89bf160c26f508b8d9e422a885c041012a442600c80d2a20f1ba47b951059db23352881c18703da3052880c1f30995139e36784e6a1ff156428c4e8f98e23a3c84150fd82ba3fba87dc0f5189143e62f78706a1ef16f430586d90e0d43d629f845c8bb317ec2ec4df783861c541fc83c884ab43d46fb82551a2d43d610882571a2d42ee23190bb094112d61ff81070e6a15b42b884b50a2a07aa879c4c31f7115363c387eb0f0a166421880eb0a9a129a878c15b00fa1fd2877c3d507ce2c82876c01d004604321e6c20f041a0f32875c44d15dd43a62698342a1cf061c0f150e58b9a0d12870c58518ed245e2cf89168313062441f4ff1855637e2583c6871f0d289651283e9160d20467ed85250af2204277ec1370256078a74cc69921c526960e081e2934709bc74c49a18cfa3e4a4cfc1ed1e310ca60f784ca847f077c11f426984d20ca24ccc1b1034a14624c9c18703de30524c7c4310a5e13ec3aa8e50930b1b8441e497b88623fc2408c8110b491c26384899f0e86268a4b0c4f5094d1c2687289610b3226140de89a30e121ce43a089a5134214ec8708e670ce61a24343899312f626642c280eb08c642ac4c4c7830f0e1ffc3f584f1094d26164d190e71312268c87490eb0e2a43944b0853b0dd242cc31185b70ce625ec4c281831cce1a1c4c9899901d6118c7bf8f6f0f0e12dc3f5898f094e07d431b842f1df943ae4d187411e922682872c9a321ca43a63a089a0a1cb43944d287391345439e39c89a480e301c412450e58dd23dcc4c483d5134543867c389a30aba3d5487050e38f221c447c350e18e86267a86fc53b0dd21c1a86ec66b0ba93b960ae87f493d3079477281ea92db1ba4399400789a2134c2b38569000d25264a4896d00fa01dc4c74949929227a2705c47308861062265c53d1e350e2624e84ca80df14141c4806e9bcb190c143424b8cde124a037c5b3049601bc28c4db3981e24cc3a0892a9b5b36b43a1874116b136b65af874516b536ae6f28d7f05ba37226d1c95d0e82256a6a5c0190022025a69dcda3039234ea1a9cd4b06a20d4c1a48db29a97352c1a583551c15352e6d5834d1b59350e1e983e91645114e6a582b30552350a0d9c1b308a6026a86dd025208a115a61ec193187a43662b881ea9eff03ac82e4ec18bde18f2728c52d1d81319e34586a2837f06fc0f147f58fea30e260fc15d0fea307a3b6c7e5022206dc7bf474f81d6074c3c08c6682c7051c26c86ab02c61d3c361441d82c61db420e436386c6394286bc5870b122f4a86ac0af0539434e1fc81c31ee239a428b855703d532d665a82cf0455434602290c58be208c2698c0af052917661b58d308a1b1764302850ca187431486150cf80f61314114503f83e23dea1bbc377207e06440f544e78a6e139a32ac6550535433607a8ed4a19708dc17150c98c9a192c1e440c3895a12c421d8108806b00d40e480c2a18f0d9c64c50c5855e0ab46af50c39c0e0acc6a250c18dca0de285fc655052d42f623184bb01d2128c85dceff1de13d2e26784d30db107a60f781871e9607a285cc6e11dc530f637a8734908f03dc61e81f10ab6157c25785538a2a078a27cc1d503a613dc27c85510aa6129c4238726a16f130484f9027216b202c27741e9830e07bc0f450b38e2a1cb2858c013001e0d042e4824a8e8f0aa43a350af876e398a32bc657053142b60ad8feea15706f40e950998e7e1d0c5f8506b8e864262277c1d503a613bc83550278f0e409c3f584ed094942a63a18bb2a12f1d0c84b4c3d83e230f2058c56f016120ee29f883aa0ef147483b4f858de23e1261cc51f18713bae7768eeaa03f12fc80f48038a46200a0cec52303391e8625b87a08a8f149426480e70a8d429e1b090a58d5a1b625a7c0e701ca2d3a830c4c1213e4182851c3c707960bec204505581ce415425150a18e2a3e1a3d6c7ad0f0d3f3607384c10a9213bc2768f6f0aa23f322a3c4310a8d427e2608f44a13b03ac2a4509b8e7e250284cc73f1795425e39f8bf8a12b19ac35350938982) (q (ReplayFast.packedGroup 6 0x39323c4cff90fd11b0e05e8f2689cb187c35a8c3289bb18cc84a44a589ca0e3e36781708633007c014819718b5081e03c843101d212fc0918eff094906761038a1506321374374819d0c460e3c36183fb013a412c38883d50f1121fe03e8f108f131ba404e83fb0d122ce446988d116362aac3c88f7d0f0a34743c489d9073e318a3c4cb1112ee0c6c35246c3871e0c6426e86e9033a188c58f874316450e3e18c84dd033a0e3c1fd853b0dd2188c2a4d0530b510e3e18c84dd0dd202740cec31909ba1ba40ce838f0a9221fc3c48f730d851e2646888d30f1121fe18c8549071e067426e83e90dd221fc44087891ee60f5451447ad83e23d223c4c53b0dd216a42ae8f8720961a0433d8c0b0e0e18c477d454996160f8c1f48a26871f0c6426e85b707260e3a0cec4dd063206741c985b71ba60c640ce84dd0b6e0e4c584419d863215242a1819d13b21d0c4eb419d840e28542a48a25063213742a183a30e0a14d429f851b0a021e243a18b17164e2cc403e819c84b310543d0419d8b02060411b81a10ee21ddc3dd879f06e2096419282110e3a0db40a9819c8f132ce458d8b29166615dc79784bd09862cbc7ec8b2a8a930c6426e82070aa2152451245518b3e0dcc88d8cc28a930c6426e86e9040e28545868a3121660fe433986870a921d0c58d8aab165e08dc07587ad1efd152658b8aa7165a08dc0c1854905c61ebc3d587890ea61ef40e783790aa22582518c31909ba081c50a8a330e862c6c59182371462318c3438b2f0d0219ec46888d30dd2302c38386370d322ca425e8e1e94631d0c58d88d111a60c6426e91190d6a374c1cf86cf13b22ccc3b28a30961b137418c910f161a1d0c519ca33163d2c36374872f0e22443c4b688d311a21e4450b87070d9a374a519c3d516711e6e70c83af1c35137626e83190f3614ec1038a1514661ce45898b291cce2cac58689d921e234e258cc1f31e912c4e51987391461276e0c08e5089bb1e6c4ed84dd146728cc1f48b4089bb40fc18c853b1e6e081c50a8739165628c44bb8f7b1d8618dc2c380bd03de162c4ec8b330a46056c03b819b0ee61ddc738876709ba049420984bb10862cba4edc79b0632276c39c8aab1d86162c5188b33155a2764586c39f07c22c4a556c1b70a4642b24edc79b06322ab45868b1d07260e644ed817f1d862d042c58dd0961b1e6c18c8ec30b1628cc59a83e115b22c341cf89da962b14a461b4b118a522aa60c08e528847163c211454981ba03ac59686871c4212cc2b68fe286330c642a44a2f8f7a0dc23cec5ed0da615962e4863c86330c642b2820709960ea218cd0410a92081c2b283a9063207bc3ce8edd036e081c50a874116361b8441e8a251eee350a3bcc4c71f49159618c85b716310e3e6318d431451081e1038397071e0c6618c8aa8871f081c1c783970b6e2c443a08dd2840f28bc1d0820706331ce439e8b3c840f28bc18c83a1040e3db43bc8b150f3a1594554cb3f0e822d023cecaa90e822aaa2b2c2071cd20c643bc853d1eee1a1c512856503e63c6a2b2c3190a7a399c3398207049e035c08785651a5241746c8878704d61a5c76f8d871b2e3654170864308ee1e727b6ca2f07422c66361874121dd2c5658c8741163528be517839d040e0c647b68b1521fa289c1e78a28a1fb28bc1ce820706323db46a18b15a21e2c744ed8181162a2d027b6c73916261ce47b64b0987c62c2259dc52321f92cde03c8ee4945f28bc59b87410e7a2d0259bca2f06321d045188f41226e350c587d0d31bed0c665878319166e1d0459c4319961e1d0c18c4b0f873a2cec587874316252cee1ce879b040e1ba47b883e31ba526d60db8fee840f081c4da8b3b07360e3c51787410e7a410489d8b4107f20f4c591513b9e8244de4ec8b1b15562b645995041945e1d04518498f8b2a263a7e6c0791c0a3942517ca2f1dbb0fa459e4b3b840e2cec588cb1107c228ba59dc74116173db45894b0996160f4c51349b5840e152618c87430e822cda18ccb390e8a2cf2103c31905aa0e741cb83a1136a2c243cd86e916762c4c58d8b390a523b742008aab0e2a42cc3398687165e03ac7bf8fcd0a921e144bb84b9097a34745958b291dee081c0ae8b329dbb0e7458983f91db92cee1ce839707422c243a1839d07c62c3a3cdc79b0e861ce459d4b09936a2c245868f6d0e722c740c08b159e823742586cb130e722c52584c53b136a410458490910d6a289c3b28f41161944a607484312175410629d89b507c62c6c84886b514621d9469c4f6d87c228c275bc6c5142d275607490ba936b26d44ea43a5874a1a1c6d0c55d1f0d26d61f089b48feb01e43fa4b219d0e067a4bdc5790b490fde0db897a87b319e485e432783063db218cca2506320e6c1d08395064e1ce43a08b3f16223ddc1ec8b20864f2cf45898b1b0e7a2d047bb83ff16460c9c55543199b420e741cb831913b22c4c58d83f716823adc55583f51dbb2c8c1eb8a309d6f1cfc59c8f4116662b6451843f787ee374e6318b2286331d0c39c8319161e2cec7bb83d9163d0c6618c8f411ba50c6618c89da9ba70c6459a8b151a362c7218cc6e90a7618e418c8e670d123e1c34f864b208219c26e8cb350d7a2c526d0cda10e721d0459f8f7716420f4c5174da1967a1cf45a08f770d871b0c5914d399e822cca361c3d31461) (ReplayFast.packedGroup 6 0x23dc43c8eb912f23a140c0876f1236244c2a388031249151e2c6858b10c60b764bc8b3483ef22843d6810b168207da121c58d03e23a120fbc10b11422cb40fb82430f5a2402121d107114107de08588a10f5a24d2085c8a1112a103400b85cf0052172c08581f7048616842bd857909721cdc2a38979220e245429287810d260b7458e839312e614d4474817110f61dac4048db685bb15e425c910712f2245429287810b96007c47c824d05ba07b42d2887b0eb622b216ed1070af212e44bc89150a4a1e0446f85cf004a20442d2880b0fca304c06e82db05ba36ac6e3831f05311e0651490cd10f623e44568f3b0eb7339459047378e4634ba2bdcb2d11fa1cfc883891c8487042c4508b2d0af6090c45b90a10e6d090e44a8b2d1142042c4bc890b0af62ce48508243021622844bc890b0e7e247448a88f90af214942d2880b0222395c4564243a14225e43c0852902fe1d6c39f891d122a25ec218880b02221f94847882b11be0374121475b82fe1cfc48e8915119615e403e875a8f03428439f839910f515ee4bc890b165a2254339857b0f0222ec40888b88f0325e43c089090a4a242c59688950e7e24743ff86e90e2a236a3c0c9791216225433988110af2118c4bc8781122606dc3a788d90e721a2448a47818e8622a22bdc8fd11f614462928fdb0fca2ffa0fbc10b11422cb444a81f70af61e042888673112a42dc6d447379896230a288c511120a428469745118e6e144445b90a11189144659c90a1123a234c28847ff91fa360c48e478181ce219c45b88c31b06312a2bdc8a11a5e441c2a3c743165a241218bc187004a007c3ff410b9142233c08581f78e86217a085c8a1119e168c0fb8dd103f6042c6c888548217007c46780251ba2042c44a80170052172c4338c3b12e609346be83170a2e151c2bd88b3046e0e84457457b912a21542a38867003e233c012810b0b9613042e788690af61a4c7ff88f88af7168c00b8029004a007c38a857b0f02221a434c4c11862409c33990b3112d151e2a388b08f0306dc3c08f9a8a8f13042a3897911b10c5e44a8dd110ce007c46780250216172c2e783170d26361443488970e6e237a44bc4c10cf223142a38979122921a64a2867911b9219e0738d868fff1ffc0868c1483ef228444b81f710aa21e4883873710f507de44a84c1094a21cc7dc880b0222005c014817310c6233c2d18025003e042c43381f701ce06dc6bb8fa702be060c434839310d5225e45088e1119e215445e85a3112e07fc0444897912a129442a88bd112e441c6cb48978a5213042d1857b0b4a203c68e880b0b2a005c0148025003e06044718897111e133421891070ffa1b9445648e38a522c540cf815b124a238c8838737124123864bc88a0917b233c2d188950af612944bc8529098216944058111002e00a40b985a303ee007c04a88bd02fe3e9c84981b7111d22f645c887d117a01e466b4855919e2cb44bc88fb111a21542d180170052007c21f88e110da129404a81ff00f205cc47f8cd782b6335a470c39f07c2238259cc7431209233e59c8b2d111a103412583e5119d374659e8d2e96732ce46c8cd2f1b071ba43114b399a5e2ce46c885a309a2103c2cf86e9133207e259cc0251b22007c0898895167236a46c180eb0e8623726d4c74311852ce63a18b388a2314444544d9791ee1cdc47c4d91a20e34be39f8743128933960ac892111d124f633c8d98914322841f4893c8f47005c00f8095081a00a4012876f02e61e8c4478897109e105403c8ce48f4734bc38487a3121934be206815b1b5234bc20a80bd10ad361e07488b09a7b07b40c383ff1ff934e63a088a89a531cf43a089448497033c1254c69863e0672631c58d1e15316e0f8876e987b0ff461e48dba13a236a493c87900f2244a490c40d02a6056c490892697ff202c4bd4453833a2ffc2294c4b8e6e2312623cf891f3d162600b8029004a007c625457b8af622742c489328af715ec2be88a8965b0f545964c379d72246a619c7df0fe611ec38d84da96a71ce449a4b418e7224ca59fc8ad0e7222a2430c40d002e00943d68eb912f21dbc430891d01a61dac05e8d3c967b061c18b4b39912a12f44bc8912966b005c0148025003e221c44b884f1126223c0c085231ca201e420a87770fb71f6c22544a5881a005c01485350b1e129466448599d7221624bdc4b912f52cce39c8199165e0e3c4548b31955a2492597c7390e7e24ca596c3d311510e3e2068017005219fc1c78c048ddb1bb45934b2b8e4211ea490c5350d9e13a244ac89507d22482594c5b71ee60c62593c59b0a76316a591c27521a12c7e6ec9134963b1bb42d0819318b52c6e0db8f791f3d158e2b485630a312c5e0738b528a1f143c84b8bf4962719b47694b0d85de3ad2585c5fb214d2c2613890c69557431c38344a188621054231844b1e0a1282553c045013116ee26f91130bca16ea519c56f091d28c60b6908a9453061c0f68c46944f1b3c016447f8fbe11fa3ffc187188d1c960ae8ef689e3161c0db859708c612ec6348fa720aa13c43c187250ffd28961fe8ca4942b1ff43f98fb693b3397472848d38b0a118c25d876d017a1f7c46949d78a261b9c7b2497782b601e461c89619f6a40da469c71f08fd1ab626a900886c71ab41b1454781ce151c84f90b491a3060440a4881814e))) (q (q (ReplayFast.packedGroup 6 0x1c6c37e8b0104a631ea435c5690a121cb439782f30d6a141c27e83230d2e1a6413b8c91191a323c3838c0308ba1c6c37e8447178d1b4e64a887110d617cc6418883033a0ab460d887d18ba134c26781ff073e1b4a441c55909fa16a2435cc9510d621c6438819c90fb04dc62e487b89a6133c6044879888e3232439c2cd033905ce62e84cf09aa06a40b94871855e0a8464844ff89fa13fa1c4c11b08e60e22437c86f05660aa46a7486f9abe0a9c717486d88f232e2435c5f31e9511de23b8cba90d3147c764484b959a1d0c569438782a630e211fc13103be07d40ef8131047e0e1c0fd423f83be04c411f859d03f6212c29e85a90ab61574395872d09562662433cbc70e862f0a395c5130e5612b2431c55b095921860db8ebe8a1f143c42fc73f0e7a1ce45f946d7a24e2f5a2c4c589170a1ce45c145898e7a1d045c343879e82077c1788409070e101c098858910be08fc2ce839903620e541c885a906461b5c2ac855b09d62664821806d0956042434e80231625217e11f82f10262077c34c81f503f63f9c29e8407081216a42ad855d0abe030c057837b0795216639c8bec90af26b439c89ae90ab1cf454f485380360084084485196f610545b6484f8ea2198a425c5590262077c0fa81fb109314f42d4482b88023b6c2034811887e3e8a404c84908011fc61df8b4687131e8422187cd0fe20e223ffc1c31f511f4e81c80e513391f2e2128f9721f101be28b806e83ef16140fb434f8bca0d3a3bcc5790ef11e8e29191128f431784705478187ca350a3b5c0e7216d0586181816089bf148c26f475b88d626820d9c27b03651cde2f28dda85fb0bf485746ed8afa435a2c4c4110b1102c62b380b08dab0114584446f858225d215fc2c7057d02d605a846e8caf02d432b46c395da005a348c0171dd519fe38a8efa8c47134c63a45cf8a5e3fba2e5c0cf20ad162684380168af715f462344eb8e2e3e1225ad0c3081b0b4c0ce43f784e6431a1eec64301461f2c30187d30f6a20943af82870cc60f7406242ff81ea34c20f3c5a10ae6142c0f24025841a004401280af1ced070669882950382079a0fbc4bb18ed02362a0808d0369042e17f8ae8812b1a440c383ff020e12d40f585131e99005e04a86f9181e005a00fc0eb03a5005e04a801f03ee0fdc275810b10f22cc437c840d002d0fde04a84eb112a025400f81f70a7a06dc880874110be399c073891b06d312ec36142d98a4213342ca8431142907de69c809483bb14f40fa401f87ee0b6400f84eb0129005e298867f180a0da400b401f812a07dc00f81dd0a0a3c6a2a3c5171ee5077628b81dd1ee234a200fc1f7004a007c2a383f91d523d840f8810d1cd20bfc6fb45479a520252275c74112650fde04a8b2d0e8224121c7c6e103021ff2014c35f06c213aa00bc40d002e00a40b886d509d10c5e8908f4285b3025437c8c0e83ef230c085c741012b025459681f7116e2284085889505b2231439c858885b33ae445d8979117212dc218853b0b361ba43118b29163221f44288867217507de085859b11422cb444a81f70dda25cc0be82d9062e21b44838eb912f20fec1cb88fd11f6235c4638431096e14b4075807d1e250c5e16c88a1021607dc44a859b12e6103400b801f0b6e21ec75c8979072e247448a88cb013212dc03e8f410ed6344216cc8a1021607dc39c859b12e625e41cb8c371e8222a443c8913119243c449241f79142042c596889503ee23ac75c897911de23b425b82d911f21ba48598f77164e19cc46a817d07ee222216cceb911de25e4476831705b2214a18bcb19166621aa16cc0e71ea21fbc3c58889036e074a0fbcb2d03ee22341f4890483ef07dc4508d830216228444a8b3f07d2395c3c387eb05b2217c58c838f10f22b6449242d992f23ae448d8f51122507de0fb88dd07d2220a0fbc01f0b960934012809502262284085853b0b362cb444a85cf01d607dc200829d1b1a363c11b82d9118e36641d086930dd20c620fbc89501d6060c450810b0a76166c0fb83170dd22ca458c8eb912f2213c4498fab111d0c5e00f85cb004a025408988950b9e1a4c204893d115907de44a80eb1cae1e1c76f83e91142042c29d859b012a07dc37490b3165219cc1d090cb119107de012801f022622542e785cb0d26102449e89448217042c49983e9113902560858095165a240445081f712650b7601e8de283ef441c5a9409583ee22845968895002e00a429d8b1d062e07bc1c781730a8e025416e853b163a2cb444a8017004a007c75c897901a62cd42bd91071e3e23fc39b810d11ae056c0748d228af7103448e876b19ca25a216ec87b220e21b204ac53b163a07bc2a3838f012a218c4398eb912f2160c438886f017a105428f87a10e72249a04ac38f0a762c7404a8eb905b9025629d8b1d0a8e005c014838f02e61034012809511e23ae44bc815b01a623bc80188ec812b14ec58e854703021b941c78595002e009400f8eb912f2034c04a857b12322fec486457b83021b942ca84cd0a463ac43b887fd0e7210c44894547871e214c384884b109e21640c089791006215a18bc1f7114215ec29d8b2d002e00942d5858d01a60c5c48388fd167a25e43d1886c862f14ec2bd85ab163a225418b910710c2151a39bc88d017a23f22bdcb2d0af61ce4482457b8a762c7444a83170e72) (ReplayFast.packedGroup 6 0xf541e988a491ab3fa446a813d008a32d246ac2091fd2022c09e48d393c21d0c4f148cf8d063842465c04b21891776107820906a50b161f182c484cf099c2ee48c993c60fa44db48c795321ce454b48c590f20c84045814091871cfc88b48bda0220e8a2a9c0f7096212cc2b785529177157c1e548b99c560a8470145658b82159245bc2a119f122ce28085030c3921e620888789163103c20884ad002d22be0ce88a99152381c1548df891530abc62f486f90de0672450c335074d22761998ec6912f1a1431586a4909302ac4244895911e12b2449c5012261223e2ab868b0cae12ba446c08108a9222631685d4910f0834438902e910715fc434487d90e21a8a43dc6a30c161a9a43cc40f095e005a438c68b002e1142436c13d02161a8a435c5c90dee31920bcc015004e05e2424c04101b1210607b84b085630a5469880b303c50a8e151884105623fc2420cd45054a353a306c60d0c79209e010801301a1203620a84c310190cfe19f833d0b9a008414d47ff9be637b42208df08f8f0a240ce479796be08dc5ce479593be2d145598b5715b229023bec17f0a5215ea2d2c6e905de1cba0e7c3350d65072e2be81b70ee21dcc68e81110efa203c0e781cb023216923c6c55d0e591dd638a8c16878b12b4257867301ba0f14393475982b61dd475842a39c0e38bc1518d5e8eaf1d5c1f083cf14d91d5e52983d316d1071e14c8657052e071c2b940518a7e1ba4794402d980a014401646d387f21ffa347c361193119662f0803908310436057810c8c4b3784670811b1afd184634c845c866f17dc1618c0105863a9474f826f08b90bf619b86b2806f083417e80368a4f27d4293851d0a4627e2303c7110e261a3c80a44778e221c4c23b46058cde033c24a45e98a6a17a436587068c0312f479745ed81d229022f4c5ef0bda33222f3c68717b91346289873285df0bbc38a84d10bbb2dac1e98a548a1b21240fa44d18e2a0bbc13344779082405223ac61508790bbe1f182ee83cb061c0f781e4869f1574761415982b2173a1a1c2c906073cc40ce42f59e8205d2177c715058b0f3c7eb426787d20f54523426589aa43a2126c24d10da3302131c1af0135094e6298cc509b232ea128c2bd0339093623a8476847b185c181824c8433134c2688fae8427097c5fe42118ad23e020bbc227033905ce112819c8077159c26785590075058e10d819c818304b465540318062320a032c273218900d628384fd08b900c60188c7304d600c4639856b0ad2134c26a803506b20d0c1a0803f86f60f2201ac03118e600d41618c910582306c2b384cf0ab2321c032836506ce313464a81c90e420d3c01f4065806231cc01a8c8700ca15a42b583cb058632441608c1b0ace15647578c8b092e11e45b285590ace3abc24b83d3149501960188c7306960d3462685d9192900d60188c73006a209c018826b18e500d60188c73192a00d413580310f9e31ca01ac03118e615ac2b484cf189a09ac74f8c8b09b200d464782011346306c1ac8c87079607241a78a6907b628aa01acc4d006231cc1358e9f1916136401a8c03005e133c28384fd0c3e111422d8b2500ca06640608c1b00960afc1158c91068e0d640b18c868183133c59285670ab202e40608491177103060608a7280cb141c27e80350c3e116c6018c8b088a159c26785591292317409b8c1b191a124423a8bb8806b00c4639804504da15ac2b484cf218e325401a8c4d00ca30046128e9f0bee0d646458c91190e0f2c26c8721069e0f4c5d54065806231cc01a8c4d008a09b48638c950ace133c2ac82c10586306c648872103922a4426c803f991600ee24a874c806b011426784d506ca06b40bb4031806200fc626403198ba00ec01a8c8f0bba00c40d78c8304ee04e404d843f00ca31ec1298605201e084a032c031027206bc13b809b006a141c27e80650143011c22a4081808e419a01ac03f006a313201fc031008605ca01acc8d19061b4c14f8031099e10ac645803f0bd20d4410c87970ea21e543ac823d042200d4040869b05a102062b3855900820b14053848f01a500d6645829f188200d460d82c5192211cc3038699192500d608c80a10069016e21f809a8063159c283855909fa300c02d8c8d0102310408d823d006217ac2f78c91091e322c22b847308862632018c05b180600c41288c7b0c22082c641869b0d32001a018c23d191a300c0408c41023601642838567095e320c02d8279110600c4109896b12de1e5425e8e92847b1b4c18f8c828103320c4388c0300b6320c1338c7b04a200c4109878d1d6608f43cb87510f2a180c64686d3053e15a42b384d309a2133c283869b0d32324464984ad0cb2178c3d0860721da41f464584711cfd016e6018c8f10f2323c646805b180600c412b82130f2e1f1c2ee8c830da6047408d8c1b18820b14648850d04c5016e601803104ae084c3cb87c70f2a1d5c2ee8c83191a111c040805900b63104131cc7b04c62c34300862484271b4c14f8e4f0426179c2ee8347192a21ec647423d85aa0bd41778c93047a31ea032c4d109aa082c032802b0ad6159c1328093025e02da369c6d31906220c43586b509fa142428787071dda1a6c3188c910e361a64003909b125d21c60988c5c90d7320c369886b0ad21424397872d0d6a13f434b869906423244647870702c2)) (q (ReplayFast.packedGroup 6 0xcf614c8011045d08662a381ff0262057a0d3c3f91cd106261ff830e830b1ccc398851721b1057e7b983f90a2e3d82046c4d702be0234880839f030a17142e981890db2437a0c4ceb9002a008c106820905de3e1c4e58188830b057c0468329073e0bbc7c386810cf61a241d28eb922020e8437481a70732437c8258373030a17cc34b83bb1e923d540d7855f0cb60f2c7188aaf07c22a844b38adf15c212ec23f418582be0e8404684d706520e7c1778f870d12069c1cc86e92096437c1d286810ce63ae488082191e920c8c0d78f550ab2157c0c28b0b056a0f2a0c2c39909ae061422c8ca7067a0b420c2c2ef0a861ba42cf8185208e0f2c19ec27f07c20fa449a8b430fa6218210cc15f011a069c35341cb8082352c06941a7873e0bbc7c38681074a05942a1839f074220ba0c4c699039502360af83a10a861ba426b839f05de3e1c04685c50ba605e436c87070d321a541068781041a082445485dc811b057c1cf808d131905961cc80170a861ba42cf86370e061e4477a84d3030a0cf2046c15f073e0bbc7c386870ce621cc04683e507c20fa44938b79033a1dac18f89f4811b057c1d0839f0b4a150c374882f0e0e0bbc7c38687002e22bc7b9816107321a0433d86890b3e21942f982190776023464c90350daa0af40088013076623540fd862507d227d2046c017155e06bc0d681a70312146421e808d1d9e31440158165051a39f20b2c67102ca34ea457c3e107d22b8a439c15f073e28aa432c15f073e150c1d086a7105f0bbc7c385a50d0e005c31887030d2a1a6477a83b70f0208b445747818596232c1674185803606147ce45498596382416742a3859622ba0e5c0d3054621ca0afc15f039623240e58aad0a921e0446e8ab68f031e042a4c1cb155a28aa0e5c3a5002e14ec37481cb039a16a42ac855d0abe3e1c33d8681072623042a441cb905e25a41d280170a761ba48508f730cf61a042d48865181615640e5482f8726234c3c0c15b0a463ae41d2853b0dd2152478f878107a60fa44ce8b8b174e2e940cf80e9105e3bc24e5c6951b423d52469c3a5002e14ec85087150cf61a042d485590abe23060e582151815072e2db86e91ee60e9400b853b0b3e437c60e8791003a009c0cb869082bf135c50a811503fe072c0ba82ef1f0e1a1c34488c1039a2ab408788d302be35dc4e589dc918328ac4c641cb8726230450a89eb12d2148c0ad817f07a62b6477b81cb171127ae53f89ea918323041c98969118228542c183d307d22a6402889a117162ba65d181811fd52a661f483d30d6a1d945c54a15942a2a6455688c8956f0f4c1f08ab6953328545158a15131928ae3748f731269285650a839314561e0453fc6b5214219ec34086c318163b341f4887694571e044f5c05113d642843438aad07d240ec4fd89ed13e212f42bd4a15872623043c0c3e907a6135c4b4878112ea2e2c47d81810eca2e9435a880300a22e8a460c6e921423dcc2db86870cf61a0400b83e9139e2b3c5638abd118206046058e9700a212f456048bf917e1d0c46049f587c2260a4f0cd091f0d26be1e983e9157d26861e983e9175d26761e983e9169126361f0826683c715ac0f149798abe078a4bac3d307d2262a4b9cba7174644445d246418626031c320496f87a62eba254c591095125a61e983e913cd24d61f083e91575249e1f083e916fd248e1e98abe91930f84464492187fe07962d6855f03c905660ac885987d22fb2272c0911f29056649a892110b2249c4918fe712d2246c2db87410a5e2b2c5ee8b95036e3c540bf85cf02b203ac370883d0f0a054c5bd8e5f15f620143de807506ea0de41f28325046a13940ce496b8cda18d43534859924e246c4b78b5512d621645f783f91fce151c7b98e6917b6140c0f886731cce1c2485e88da92df246c493892112461c541fc8fe70e5e151c734850303e219cc733870911b625a485e874117b925ae4748be6924323a449049698e822d5a272c31d043609f4272836c929316542978ff5097e10c43b887e5203a0e3a493c9271eee246a49ec741159524d63a089f6924f248c42c8bee92471cf43a08bf092431d045f4491b87a6246a48ec0f100e5246e1f48baa92330fe418b491587ca0672489c1f121f51dee3bd87dc921b4084165490b886a1a4a3b6c66d0c661a9a2c3c00f221111fe05e858708c61db423f49098ada15bc1e3490795523f0c4684901837a1c3c1e2447788ee305a215c66f049610ac35348ff87fa11dc2da45e787a6179a47dc66f0496033c18f88170d4e3a9421582cd90da0b322f3c5e711f523f65478741152123ee3a18a9091f30bbc7c348f18cce4372471c7391595179e2f388e9073e238a477c3e107d22dea476c6530c2a1a4a475c24b1d5e172a471c3e10e862dea470c66f0d3d237e0648f028483090413e45e78b46179c0fc909911c6441c47445e78bce42642a388e28bcf238446f88e30bce23a63a1874517d9238e3a18baa8bcf301c84c90a10e8619ec3408acb12462a442f3877d181612f40288bc091c31d0c54883e116f5237e3a189f68a8f151c75448dd87fa0e4c2d248db94fe0fa45e748d991b20abc1598d4891b335bc1568e14836b14f40f78187036923362c68ed082e3009c00a81ab02e11776104820f06da1774466484d90ba0fa442648d791ae222c1f4890291af) (ReplayFast.packedGroup 6 0xf545d044df872623221cbc39700de023426f88c903861eb475c853b09ae1afc2d88ec30c6e0e742ad855d0c8a1ce44a580470d9a0d747ae83c713e20fd41ec89de808f18dc77680468d7f1eb475c8583073a191435f86b50e72252c4f689d3098a21a403d89608d7f3ae43d6839d0c8a026c39c894b13da274c20a84c500f640dc3b18f69219e000c0a9836c8c8b1ce44f744df872e0234179c3e91405011e38385170a2643d422a804701023aec06086a70d3a16fc7b08f5b05e61a4a1cbc1c300de023426b815b0c8a0fc435f83971d8618dc1d2855d0d6a137c3fd87550ed50e5e1c98eb90e320f841cb83930e722b8c8788b6c8e330f8439c8b728d7f0fc41cb839302b6070c3d68eb909ae1c6435a84df0ff61d5435f8ec30c6e15743b5c19b00ea11642fc8fd5078d1c661cb8eb9074a1afe35f83e116de43c457246bf97b22bdc5de899716ea01ec60f464582b601bc3d6808d0c8a1ad43b284df0ff61d5435f8739130e0f845b1839d033601dc57346bf87d22e82322c3ad00de3ae404683a50c8218241f083e904062d8a304c347073a0fa41018645171e43c457342038b2e148c266876503023aac37283bb0ee21dcc68e87fd081617943dd881b1ce24304101860906e9191639c8b908c830fa4285c64117410e960ad853b0b0618dc383851321ea115403a8413074a066a187c637061d08e639c86be80df0234037823908a31ce439f896e847308e41e98bb684730f4c3a18bb080df02340378239062e114435f84d702ea056c05683f11daa02240ff81311b61114639c831787d2096a11cc06f011a08e4134c73f124d08e618381810472096e1f08b8684731d0c35e8b8080df0e4c04680ad011a01bc1a382690472160c322830703023aac1dd87771a3a104c1ce879f101e0fa45818b6117ee08dc7d680770b26130412d906b17ca187c187c53f108509a6046806f068e09a411cc7390e7e2d6c11c89fa84d30c1c3b281811d560eec35a877108261eec1ce83e916c22c0c1f28237033a0de412586dd1e56190211cc931125a0522037c39300de02b63cc830e80df0fd411c8317020e005c0ff80ad031a064428b85050726168403787390e7e24bc4fd8f8b02b61d946d386b506b60d94021839d0e0e09a480087191dce2bf2037c0170a2e142c28283070eca1ad41ce8eed0e0e01bc3188915062a4004642820f066a1142322c9b10e8626aa11cc3f5015a0e4c2d080f5063621e411c86b50c8a1dac3ccc7390e7e2e623b5c7390eca1afe39f89fa8c8b168405683f501ea0c6c43c82390d6a0e4c1838765061f2e843a18b9a860f280c3a189fc8473145c2858505073a3bb4383806f0c620c1c187820d08a239ec0e7417b87ea4004107817a82931b94755876503020f4c3b887731a3a0eec3dd881b1ce21794860837504720522304c609029118661e983e116cd16ee2c184d7017a214423e4555820a39b2038c5190c3201c20a4c6ab0a46165c2c184cd0b761afc386882d0e4e1ecc322832d029215523abc1c307ea3f82320cbd914060c345e5436994062b6456b430d8302200a0bdc3130512070c07a8a2907ea02b472c830707920c340c886410c2e39ea056c1c307ea27a2046c08d02f61d5c1f08799015a1dac28e853d02f6023455c8981036e3f9c7bb8e6716ee2d3c1b48b708f3302b4880876b82f602341f08b7d0e862e0a0bdc0ad072205ea3a7c46309721d3a312d0a9175905ee056817b0a7a02341f485dd173a14743128ad3135a395c3c387671cce2f547f38f7717c61f4c7784625a20202b228ec1ef1e3105ee3cc8743122a02343128db3173a2b4c49c81b71cae060c3c1811102f639c440584c9135a0c7c3b5851d17aa19bc12586a30d4e104c2f7867b20ee11dc76286b50cfe100228ec743127236cc28e90f312f61e8e4338c8117c51dae3a184c9135a14747bb876b17aa43cc4bd8867187e2f8a3cbc3e917e51dae3a189391b661a2483a831b17c61a8c25e866b0cce219c76288971a12412a312c08d0c4a02b41f487970a11132626084c9098e1dac5f14797830e0fe47b08df70da6069c06e827f064a19cc5ce8b5f07360b8458087ab0f2e28ba3ccc3e9011a2fca3b5c8670f922f52312c3e9015a023448a8095002e0ffc49c8689062a11dc33686a2815b02b404685b70bb912a60f88c22815b023405683e913fd02b604680ad07d212a2056c625011a02b47f38f770a8e07c40d386731ee6140c73383e916be26b45f190bd17a9189604685dd87d21422293c58d1e5911fe18e896a815b023423f80ad011a177429344a995a62b645ce40ad811a02b410c84a90e861422056c08d08fe02b404686250bbb16dc2548743011a1772312c0ad0a4f023429387430bbb2ab456945278bba2e5a056c08d015a11fe4fc874313fd02b604680ad07f2149a056c08d0b3e135c05686f5032628942da8c2320b636cc34085690ae234240ff81eb08fe04b431986a70bea1162056c08d015a149e2548743011a14261e98bb289530f4c5d640ad811a135c293859f0e2a070c7b981a70a8e057c1e685030a12144c36e86ef0de61a1c0ff812d0252005c056874309ae2e74254818111e227341dd40ad815a056c2668b9717be06040cf83bb0ee2104c3fe845708622f0a2eecad9159915160ff8c2288ff151475643bb8b063ac41d2c7990f45))))) (q (q (q (ReplayFast.packedGroup 6 0x23e43438689003a0e8401381b7124e15f41f083e9122a2de45a188eb0e9e2dca013c2431269007612188f90d021a1c34486c30dd2167c29a84cf03f2424436286cb142e007401180270226065c28c88bd0879090e36186e90b3e14d426786cf07260e7438380511dda0e7c31881f90336007400a80270132065c3488687116a4284200896c8337342433f904a82f71cfc56b40fb80de01fe2f383e917d1011e0238f4101f5011e037807f01f6246c41c819b02f61ce40238b9504070e4c477404791de05ec39c89f71d72236c38491070a76080c5e085b11d8618dc1ce855b008e1b341ae8f5d10262f741fa83d916ad080e0c08709098a01e472887770ece40da0cdc1ef1e9105ee7a0910702030fa45f840fb82f61cfc4d0817b00de01fc39f80fb073e249a07dc72303fe0224056808d124e1ce44fd8933125e07fc044876b0a6a133c2d086cf073a2bf403b891501f62d6c66188d1046e33743e0809b0932138c31b819b0e0e054c0e4851709d234dc8128c1481f70fd462480fb02023eec882417b82f6090c304807f1342080c1cf898c84071ba429a81ff0a8a0b7c3a188f711ea279410186cf073a0144383809b18fe0c2a16fc54505bd0c2e74c8ce085bf0f4c2be82df06161d0c482820286171b3c028874315d2279a16fc7431315090e0bd806f123505ee037807f02f60f841f49107170e0e7c1c98ba10d9e2fdc2be89b1140606047f58bcb09c62f643bc839d160505ee883824280ff1eb403f817b0e7e0fa4493839f13f505ee03f845100fe1cfc0bd8926850f18a421e417b875a01bc03f808d0a6a133c2d083470d9e0e4c1f283e9126605ec5cc891516b61b9418f839d15fa330c77688d1046e1efc3de8e1d1b92389476f884503be362c185872705be1c3438580a50d823a54143430b863e24bc33986791c462f841df83b709661a8c28986c916250bce66c83650b9505ee0bd8914811b1c8c39c909917d101fe3d6808d00fe01bc12182f304b6249c179c5350dda0e4c05686cf073e0e7418381490e8634bc4a08bd91606245418f826920d618dc35382390e0d09a62618f2e848742645f5408d8dd201fc7b9808d04862632101c53521221b2c10142438a6a1b0c46e8f1f0dd23dcc37686cf073e0e7402887070c623cf42ae8f871e0e19cc33d86950d3226843a1824304d23bd41ac8b05122909a64888511123d090e5e689ef17222bd43008bba811b01bc3748f73123501fe0378243011a01fc304824304d2096c121892704d3070c1c986cf14620e7405684e3094a0c1c0a4857d20d61d0c4a08b0308461904797414987d22fda046d107011a05244c6420385de3e1c29a90910d8a285c47283d71205052684583650b962452046c243220e179c47d8ba9011a0f6c0ce408d8bce2fa203fc5e717d501be03f808d0a7a399c037910102920c2c26b82690e7226b45698b5f17aa06dc07283d9017a31c45f18e8f0f0e13143b38bc7023e39bc219807518dd02360468739029201bc2388ad2811b0524037808d15aa2ab450041498292137c037808d078a052603f832904d21ce40a4830d00fe01bc04689ad17aa27fc1cb8b9d07e20f842c4832f10263b0c1798bc6829301fc2c685ad04d21ce4733851b075a0c2c037808d13fe2d7c49b893b02b60f841f289150292080c2c483f1065e2b74484828488c319bc0ce430d861a137c230430d80fe07c47fb903f224a4404186873907c2080a186c06f011a280436b8bc9061a2e7a185c4a10616137e39c806f0a111286046830b00de0f12238caad13fd1186037808d078b0f4c5da430b87c201fc1e2853d1cce440488a82690e7201bc0468b8315a626b45ea8915205a0a2418a8b9d0dca395c0c1878509e21ef45f190c106ea1a2c11a83250b520c2c2ae855f21450f16134873900de2e0c101902d122909a6037808d04d10e1e28f84b709410c5e2c6907a850b11c4337907b091e02e415b82bb082638e471f8e010fee178c0dc82850cc9080e03789ff04062e72179c4c512ed020e07881f3030e20c442380170105080e39c8202836b0e1c0da4083810600ac0b581b484070f4c101426987d22fe203fc08d0a1e01be037807f05e60c5c13483e109be0f141cc8794878b2c6475c86e51cae060c1f48b7313060f142d88637035e31ac2788b78878b1e0c3f08785036e165c2668b6d0a3e131480f87490b762de4217854f08c20f123cac73916c5137e1f08739157509a6179831704d10bce03f808d05e50c5e1cf807e85e70e7c18b42398dd61b9c589407f80fe25a4046807f0ff6182203fc06f011a1f2417987ab047214ec2d4855d0abe137c39c84d713ca40ec1f086e51cae278c3c2839d0f7a274c1f2881506ea06743ca832500fd1f26037808d0f921fee556806f0ff60e4c49a47fb80de1ce41cb8abc8f932ab41f48ad68c130f4c30447ab8e72273a3cfc74315ad1c6639c8ace882321c42088fd1002d01be03783290e311e6618e819c84b71d0c39f825a8ed71ce44d4471980de02341cf86bf87c21afc39c88c316fd1afe1f09117170119165cd8aff046e2d72320cbf7097a2f921d2c24b03390e5e1e983e1040501be037839712d20e941c9898c8c130fa45db43a5811a190432286b5074a02343208eb9131a0f4c30446458eca0f4c39c8b8a8c833ae432286b5074a1902322c765171a) (q (ReplayFast.packedGroup 6 0x143a08583050a06ec55e85b7135d06ee5598fe7158e03a41f8853d1cce06ec5618763017a12ec4ea84630fc2096c217847d1ef6104c0d7845687e3045400289cf03ea25247bd8ac0878b0fe423f8774850b0ca41e280050e820f4c48a88d7131a26744b489051fce2e9c07483f117160ff465285b511fe19ec2ae866d044e0a121f8cfe7174e03a40028eab12921ddc5d187670a72067a1e2c1a71ee61bbc0e183f90e2a0f3428e85b700120c2c48a847f07510cbe7a089e707fe3f741fd8eef0a062e2c2ae8e6703023b0c4ca83ba833f3f9c7338ba7033e2e92142cb051d860c748758ba283773f9c7338ac7033e2b0a0dcc47f0339067e0748ef080bf00143a08ad7078a18240e1891507ca0f4c002874107c200242c481590a42056c02f836f07e20cbc4098add12123b0c1428bcb0fea449a02fc15902b600143a08943127e34a429084cd07c22e8436f87650302067c35b83bb0ee2104c3dd837906ea10448938759082e152c0dc81bb0ffa0cb402f8ef8882325042c68f3720e62f2c4c78be4878b0ca450141599e8200240ac83c522021c221e2cf410012056429e8005078a06dc3a08e6717e2236c7f380bd17ba039c25d8f26878b3d0400483c502b1103e4bc85ac87b744044b243d9a20226c21ebc5b713610f1600283291279007e00f80eb05030a043c343a79fbe0f221cbc009074d0e3e2e88622871322c460c437786423f221b8c2c504cd0d7601983888407103c101433388f219620e7c717039d0c66161912c862300cc3d040b18ac202c2186c7450009002637c800886171a0433d8687002e1752183c687034e21042b6882885e31bac4eb42df8a5e0e3a12ac07504a90b2637b85130de23d92140c7eb0159096e5638ac1158644a455942439716395c55f406f8e8200160378009000a2162120c1831d1a395a10cc6ef209501fe1ff807e83370b4c1648669053904061ff8689203204040c2417b969e2ac40748ac482db0ccc78440059e82001207dcc6705e241c2002c009000a1772023c59d0dee41a2002c005008d02b623180ac800b08640bd800901f605b40cd857d10961d0c2878f7716be0e445ce8e570f0e04443b3880b000a26b426485932106219c05e863f17a90016004821902f603ec425819b0e86143c1c88b9d1cae1e143de8f7716be06dc0b68537099e00141a383ad033201bc48a831f0736330c5808237107a37246d783710dc606bc0a3832d0f7233d210cc00910be002410c874317f208643a181c302f60024037871507f2267c7b981a702be0f34281868701ba005c5f188e9135a1dd40b686d11de633645ea421982f600240378be7125624a45fa853702da0fe44cf89a71eee069c3ba8b590ce61a1c3688bdf19b242f45e8417b82f6002428742038b861744208417b82f616dc12d417b82f6090c120817b0d8607e4004819b0e8615f4425893913fe06dc0bf8f150efa14a43c28d1d03420f9403a819d063e050c0678bd50e9e130c3d1417b840600240bd85dc84070024120825b0d860b5438a83f90432070c2a381a702be3dcc1bb867b025a1bbc1d38203075105ee0ff817a84b700242ee4241801236b41e982408487066c3a18009109627fc4d684c90ef909060048f770c49080e1e682410c6a22220cdc0090f2d05ee1fc82191bb904060b781691f1501fe303868c808f00241f083e91705007637482810d9e1b1403f400980de011c0048f41003901fe37482ef1f7d007600e807e811b0bbc579407f9e82080c046807f1e82238c0db83e911de2e545ab839d0dca20f457d408d8a7616a42af855d1e8202341f488ef123608545f889250d9a1b1c50b90a0811b14ec77685a90abe15747a083e9123608545f88925221e1ba43838ef50c620dec0cd909080ff3d04101853b0b5215742af8f4100fe238c1f4891512362e5481d82891cae1b9482f83ca80ff14ec2d4855d15e63d0408040278aaa3b3c466401d873e23ba004c00907260074013825a803b0e4c49340098012011c037801d126a249c2be83e107d223bc47388e513062d8c72b81111016164c5b688c30dd223e402882811d6d0076023800900de0e7c00e872300fe023429a86cf0e7e0fa481d81b703a21e143de8d1d0e4624544d0876b13f62e643728e5106ea2f1419284e317a62c6c0a98cd50aba0c4203fc17b048500761f4801d207601fc36782df14062fdc4d885290afa3fac2bd906b098e138c5ec42df8d9e14d41f4903b000a1ba416f805106320a04776857d0336213443b8feb1221007656b801d15950b7e3678535000a1ba4028831905023bb40cd885b10ea23cc487817f13b2395a00ec6cf0a6a0014374831905023bb445f819a8013011c07d800900390a0629a86cb0c621c1a00ec01d0d7d02b625b8f5680130e4c1cf80fb008e007429a800905021cfc0568743073a2c0c18381831cae14a43c28111136a347440581530342422c03a807d17b241ac4bd86370f8a2f92140c01d0e7e1e7a0bdc3e902f5002602381f901f6001400e8535099e090c0db8009081202b41ce8cc31b96191439c86e516b620f457e4009808e03ec00e824303f21b3c1a3806f05aa0c6c05681831cae1e143de83d307ca0fa44d0891517ee0a246f38dcf0dca0dd435586c1105a1ed43d9828100120cb2121c71915a10076121801d004f16dc4c6401d8486) (ReplayFast.packedGroup 6 0x4f215ec64d057a17dc19e457d800a0eea2bdc005113514be26987110a5e1cba2b1c2710279158613881428a5f167c394852e8143026c655853f014115560338454837f06340df45378bd614da1bfc37f032d153e256872b08723eca2a5c00507b10f1676283c48a6f3b1429b4397872e18722a2c12900d6077c683453798c21cb2297c5730fe202cc73145218132018e031883e8a17011464c40d1853e0342284c55f146508b6116822b0b7e3f9227dc5350a7e3a92278c18703d5139629f90f50f8a242a1f8c1fb163d03ee07d86db0a263f72034c3f100d1138e39690b3217d114e3e98ab285a30b4422944c99442132452044df8b1a399226ec4dd0e821ce454e44dd90aa2a6a26bc8570e821cf44d844c9846e297a263c7431441130e4e4807914f512961048d19181612861ac86b289330064008809888ff1ce4511447d92ba11c639c895e88a328f43a18a40889f25743a18958889b1d044ae43d987b210a63a28741152d105e2e48613073a43da14bc29f052d10460d581fc881f08246058e0887e3168488f43e98c261a4a01bc687002e1a0433d8ec5006e11da1f2c60b0be218f21f0c6af0ac50f6e50281b7129d0f6654a874315350f5e36d85011ccd0f4e4f99050879b140428183c58c3a3eca1bac0af06e9090e0f782428777231c3a1873f153d0e9e167886e872f14043834379887e10a21bac2f91fd903161068e7b0ca9028e05182ab01890da61758653065f0adc7e2431d8bee0b0c600430d856a155a16fca3914fa03ac50542cd929a26cc03c8a1a8513148c39242858d0e428212dce711105090e0c3840e8483322407c868b096607462ad8f52837706dc4ab80eb129d06de07280e714750566542841514f5054e0de8e9c8293039458b410d9cf60e9a04ac2890219017e07480ac800b001448a40098dc206041ba4005861a0f4c04a800500be00243a08cc70a1d02561e98094823f086c18e827c812b001402f800903a21d043a28db3175e047c04a805f1732060400286e1125e066400481590752086c1e28acf036e395c12085cf0f0a0c940a988051a3a1ef41b68c0d06f21ad403a8235048609f208fc09503320e5a04ac30d000a1cf408f8095029206ec14283e900be00144d0891517323a843708325048106ee12d811f00be06ea12dc149023e096c1c8805f0b6e1862142c05f0722249a12dc095036e0fa402f800516b62bf44c28b98812b0fa404a805f159d087e10f819c8487187c31d86ff0a562f120ddc39b124d061618a88e0812b0f9418681bb023e0674002874103a234f404a801707fe017c00289a9125e2f8418a868908ee061433680dd0d3e18d43198afd089a2f120f4c29f161d06ee18681ba8293017c0a441d39cea1e247ed41bb8376017c4d041bb823e074c02f899f0375074e00287410386017c0e883f90e2a24643988f73079a037433986870a06144c377830b1bee2d6c13f810d13522f8403090bd05c22f4c3d78753223a2f1430884dc83a3017c0ddc0090a1d056e66c8ea682b30c741d4411f80be00143a0874513f5020e18f80cf028501be1cd81f480bf001439e806f2202017a037c06f02b22ab4041896880df017c08f808300de248c0f88ff7207e211c041806f02b23d047858f1b0aba140c3968673000a06ec0ad83d312e506ee4f889ed13de39d420a84b70dfa37a202fc08300be25d208fc609010701bc02f811f07b23ddc08f9101000a017c037811f010606dc1f0898312fe0e444c386e1107a0e6c4b8408380de020c02f81d281070f84037811f0376017c041851d07b506ee78b83911575020e4d88ad712822e1c04181e8823f01bc02f800502b21484266811f0b3206dc5568a03129616dc7bb8fe7207627944ef89f103a21b843c5883d09f6274c217843109ca27b208fc06f00be05642668f41000a06ec0e982431fce047c37d825b033e2acc4e78abd158e060475583bb0b2a1dc420987bb05be0de4218823715823694552425b9fce005c4a5885d12ca261c0c083bb07f23dcc20987750a06144c7338e271321090e037805f02b226c456b81f1207e3fdc28541d39eee26c44898ad683770f5c2db912515ad047e037805f02b2047c0cf89cf0eca2af20cfc1f10a8d047e4a58765130d02f6337842b019e0b32041cc590105017e0ac805f155a02f408f8f77000a1d040e68fe707f60f4c4b48243174e14f43c380e71cce1d9c7788ba4823f1824002874100be05645568a0307c22e1c1c880050e82017c0ac8aad140614f4733912707c22e1c4a28941017a2e8436f8e5704820f943c28325033a1f640dd831505122c0c2278bcb1d861db444b855f1cf902f602f8159017a00143a0811f155a04547f387d3036e074c3c3876712d214f41e9819f1339047e2db80050e82047c0db81cd022a0f847f3810f0fa6074c3c3876707ca067418e8d7f03ea14f4733839b16f23bc45b9411f836e04540048fe70fa6074c3c38767075214f4733811f15f23bc457a411f836e04543e981d30f0e1d9c3c287bd000a047c7788b4d21722e4208fcb5121722e4a05ec05f02b22ab40028741036e073408a8f4116c2280c63880e50a7a1e1c7338767224e02f47788e8f023e2f942628075179610cc6378e6e837707348168ba107360da202fc15900be06ec12d8f77135d096e002874112423ddc1e9832e8377))) (q (ReplayFast.packedGroup 6 0x7b40ce46b78d6e06720b3c1670339205614f8f748a8b15140ce44d1853e1342312c6250339145e28b819c845b0a7c1164805853e2122271c29f09c5191e14f8646812b02540ce4049853e0122062c29f0189047e08f819c8107020c0ce4185830a067205ec0bd033908e611c819c8eaf1d5c0ce41a3853e068a18bc31703391e063c0819c8a9315240ce476d8eda0672054c29f0151200e475819c885710ac0ce47ff853e223a3fdc29f110d1fde14f8894838f0a7c0e342b1853e0ac23fac29f104d0cfe14f833e83830a7c0e042ff853e0bfa3e7c29f19791f2614f87ce8ea71d4c0ce47c1853e268a3dfc29f1f611ee614f90d28caf0a7c32b45cb8b9606723d9c29f193d1ebe14f8ca0818f031c0ce473b853e1cea100c29f04011eae14f8dfe8f470a7c81747a1853e30aa2abc29f0aad1e7e14f90288f2f0a7c8154795853e40323c8c29f1e71002e14f800a8f1f0a7c74f4789853e3a02163c2c703390b0e161819c843b08740ce4233853e08ca15dc2bb03390b06160819c856b0ad40ce42b98572067215bc2b703390a3e147819c8efb0a7c516422f853e08ba115c29f04550c8e14f8322852b0a7c14a46698cd2067218ac31503390c4e189819c8ce30a7c33840d9853e036214dc29f05350a6614f82988cdb19b40ce40cb81960672146c28d03391c3e87f85a882a71c3c0a940cf819e06720f1c1e303390ed61da8ebe8ef726940154775855238a2337c6530ba9005e00b866e821b005c08641e3802e078a081c01702050b3e00b82ce811f005c04740fb802e03ea29bc0170a6d0f1600b83c480d3005c03444a5802e1292207c017081d0f3600b83cc818b005c062476b802e2782164c017059101fe00b807e803b005c00e4027802e009a11cc01704711d9600b88de8ec7005c6824761802e23c23acc0171a3111de00b84768ea7005c58942f1802e0bc23a7c01719391d2600b8f4e8e57005c77a4727802e3a62392c01721c51c6600b907c8e1b005c8394421802e1082385c0171d451c2600b906c8847005c21146ff802e3182063c017018d063e00b818e8df7005c76746f9802e302a37bc0171db11bc600b87908ddb005c76246e5802e3422371c01710311b7e00b8e7c8bab005c2ea402b802e00aa36cc6d91c2a0a8471b46d9855e0aa46fe45dd802e1772368c19d05a230ac861465d8c121974365c00514151abe2f990a483cf326c78e8c4e83c33d0c0f381e11ca905c60b885c58e860c7e00288a4817b0c7c05e4179800a22aa0b8c57b0b8a05c43b781788b8b1abc2e982090b8a083c1a98f410db10c0e1068209196e0c0a364c017041a3f4a361d02b0456012c1d340178d86005c7f386c88d872cbc00286c311591b260028b3e8d8f110468746c585de2c1a360c4051bb91afe0c08fc68d731ae475e45db8f1e00142ed46b1800a29b2357c005110919be1068fde8bb70f3c50c425584aa345c2ed8cf08c6b18d469282b31b1118d615782ad1a59186e30d82af055a350230dcd350566370a045c12d10f2022a2cccdbb055e378a01ec03d0ffd15061538e28890f3cfc24986a70c6a3ec21edd0c3090e22a20adc36102b50b2e8979032836f0f6c0db80e91419089612a800282a716640a987c2821b39ec767802b078e0cec086419b8c36401a011c011044a032c0cd401580460054104820d196e034c33782ca8a531c7c69044e99bce372438e84c886bf14e444c4247848e2bac66185bd0dd63d2c38342f38b5e156c82142d38e3a33aa167cec51ee1052e358814a8517091c12285c900360d02125d139107e024a113c52918623974554415b86be056c274421b891e0b9424841ed8b9619bc12582f304361a9c43d841f1d81078e16982cf044e0a2a0b5d0f31ce6220a0b3c31f102d023e0478f0d0a82061c0f68831073605ac0b3839103c61aba35bc90d05a51abe0158ee11239078e2d0821703c6330a322c04b01a50bce29a86cf05e515162df82270cda2c12268d0d309a1074e25b81d2824312ec0904301896e1912101c3010a89059631481648203080c08043dd85560f72215c31f08551a1e0028a9e8cd7001452d454f800a284a299c74314dd145e29980911d1218ec22f811e89a340bc158851709c503ee34484d108ca153c33580fa89a31a1c2688fd883ef12ec0fb46ab874228820e9c4150a3e10c40e94645882a15fc322469fa0920ea2348c0e909763814606468d813634420fbc1f7106a40120ccc199059a01ec4dd467f873e07d2332ce7f1f421a9a296c07d0a59096628f82588243039c7a28761017e048232cc1810a5919567a4853b0c6e06bc3e2452d8a5a1dec22546418a5a19020cacd0d032a390a0ccc19900ee0b32322c431106d19062bf815d082a3ccc392463f8e722572319c52d00f2131479a4625862a1db443e46238e82284230fce670c3b14ec26e4619800a2a6a309c005151518260028a108c0f06047e645cf8c3e1a7226ec00509b916062c085ce89cf162c27345e7800a22422f1c00512a9177646f84928b5b00142d689c48ba3233454142598afe096208ece3d1ab2047468145cf8b0a236a2e1c11d1a4d16ee2d5851510c516b60028741138d167625984b10a02156c2d54593947e2a7433c8a88854b392470782a51c6509a62bc82688b13143c6d984768b0717dc163867081af0b1c06b433d808a) (q (ReplayFast.packedGroup 6 0x46466940278d16009c0e840478236097a013c0f905d2009c02380d50c9a1a2c04285eb1f9d035686183db1066013426f408587ae19c4351406f9d721a8c352864d0bd619c2023c02705d2041c17c82fb01f21f1c0238f4903ea0e841cf81f5035e3b9c2ed40478f8e041c042804705d203e41b88fe700de1b02062cfe709b90216023810701f202141ca850103ea3c6a042c2fb0d160ba43e380f9095a156c04280c501b61a8a062cfe70b5206cc08e84d6810b0ba47e740478f8e0ba408382f905f603e4345820d010a1a8c02381f50cda0b241798753018a0cc41d540c5867a16ec1c640478cda0b2429e818b071a0e4402382650ea63c842b28fce810b0ba434586a305d21a2c2cd866d1f9e3f2c792863d0872410c2ad8567075226642d7402785d202bc34580270d461f3c12840278d160ba404280f9020a02bc3e3829101aa009c338868b05d21a8a042c5f70109009e10686db0b1a149c2328507087217dc24880c500a6009a06ac20d0096035437d858d08461084752870c83a312cc0e884b086d71bec1e5433d8a064202185c60b0cdd0c26002862285fb044440587870fd625ec2768f4685170e2c14542dd8dda42ca127c24f155e06b41d142618d661d4a0a0c7630a1d046608c8cca8237046c0a0425f8b86364a12dc6950a6d011e02384d510d5087e79d8e870d7d07b61be837b0611076e2ca898883af19ac002874314bd06462db8a5e831b00144e441899fb60c043f3871b04b505b600e872a82d31d0c52a415b800a0fb20a0cd93022e356a07bc653053503d60028a6a81e317c43e087bf074d03b63ba8e3e819b001454b83d514d503260028794816f194c14c4029816e00a46348461019e04f483c802918d20e9475780c903da3a92064c029019e31a41d280b7027a107c215402980520c843c780c9019a3bf415f8508819b00a405b83210f1e124c18e813b03e200143ca815f0af9032601483210f1e0c6c10485050a2a06440c681930bba09142fb86670d361a5c1e28e670af900a663180290af9022e025833c810b17c435040298052021405b86a7040209d431c814103e2152a042c0cd019202dc10485a10bee12340f58485010a1a0418584770dca134c1f085730036076c4624085841207ac3a4808b010a1bfc3524085816e08241f0801b010a01cc7c188c4811709843524029816e04f4022873b00521a240c486a104be07aa014c0b7027a1684014808b01da124c3c780911d4903b63dc87ae8117195c267858f092a199c3d78715038d00a610480b7027e04f439d8045074e17dc33381eb0f661bb412f8091010a022c0ed8469005603d4076856d090603c437b80291e1103c61d385f7041203c207ac209074e17dc33386ed0aba163c078c23305fa0c2c35240ed841200ac7c683e102b61ca41e6408b810a3964371808b03ae11a205bc209016e163407685f701e2077c23b857c81e303b405b848d01e20c842b040f1816e03b4246866708c217dc2c6855d0c8e050c34b836a81db02dc2c780ed01e204a40988493074e1e3c75285571d3503c607680b70b1e03c4244878f1d4a0c8480940f181da124c09586a30aae0b72076c0b70b1e0e94752837701da03c410483a500a600ac4138eae816f03d405b80f7002607ac10f8c690c0a0e94067856d08ce3abc1d390d5113a05b40ef8169010710ac041421f816e03dc00981eb0f1e08bc24985f102561a9a0f5c5f7045e118207bc0b701da03c4104802b0eca07ac029883108ce0e9424980f7043e3c2c1b5c57d0f3e1cb210fc6811e1615f207bc20901e21d94076802b00a6124c2fb81eb08ce011407b80f5043e1a5c349814303be11da10fc20901e21d94076802b00a6124c3b083a5016e1e5c2fb81eb08ce20c4022821f0eb21be4250421f81ea3ad42fb80f701e2082410f869b08b23c2c21e83c50a1d087e0a181f103be143c3cf8734816f02dc19086a301da03c4104848b016e0c8443d80b706d6121c10f832101ee03d410486930d4e11dc59181df0105121e190848686d703b407886510c9e0f8205bc321016e0dac27d839d01ea03b423081a31fd21ecc2488045106215bc0a181df0ac70f241b8436b88c217dc19082090ac63fa43d9804506d5158e07680f10412122e110882886d7050c0f881df0b1102de13880b684670dac5858f08816f03c410480b701da03d4230866705320c8424583e10ade1214119448b841202dc07680f508c2199c14c83210abe1234119c14303be0f24119802b04420dc2119c4610bee004c413823287c3168435681eb841200ac3b2882e816f0c8433385f7041215b405b8ce70122369431d8e89091610d409e86e501ea31f205bc8310ada0c842308209016e1a5439d862d10820f843a480c901da04f205bc8310642082405b8749019203b42b140b788c217dc4188233041202dc37283e1108e0e7428740b7906215c42b685690aba0c842d085c9105a032407680b703d61fc43fd86a4906315b42ae804b105f014c248482d841208cc414c8270055056e10486f702b63c22413c36506b23c221f0c761087a0f823cac3e707a229ba368cc670f290a7e14f86d087830a7c1e046c3853e1b0a0cec29f2061005e00b819c890f0a7c24343db853e0f6a40dd07b03390436086819c802b00540ce40238046067240ccffb03391816302819c83db) (ReplayFast.packedGroup 6 0x1f9420a857f0fda045c0564153800a054c31f416791b62a1c5399017093d054e04e828f0a761eb488085a91e82059c1208739063615d40028a83114a271c3048a8b1522118c266815314de0a2444b8637102e1a9441d864910e21d6433882910e0e1f1c3578228851300145418665023a3d6425b8e4082cf4404147853b0f5a3d04002809d02ce1ce44e38609152205fc1448a6f0f860f4459d878518d2295468e8545073a008c5108ebb10fe39e453c42898f5a059c034853b0b521c8c80d822906f610220b3d101013a0adc0b38739000a2a0c4e38a8b023a2904075828082cf0adc39187ad220214ec2d4855f0aba3d04002809d02ce1ce44e38a8b152229041e880eb0cf213e453787850f0e347476f828905c2295413f835682cf18dc63481670d4a19a43498615111a139215bc7ad0e721822147c72309b90a06140908482f705ec4cd896301d625f20f1c753062a078a114c55d117508962f6861283bb22dc67741998c2612fc08e418b822a00140cc4151800a29da08ec00514f1027604e861e81b7045408e8452813b399c7fb853d01b602740fa411d8fa60c1204ece670a063ae47b9809d02331864084c3d50d6102767338503013a046408480050b1a3b0c7f3874114f2184c52084bf01d2081c7e686730302289452f4119800a036c75c8da28213399c29e8eb90b59036e2c68ec31e82033c75c80db07ce186206dc58d1d863d0406787410b1a3c2c733853d0612001428d85031d863f9c4e38a790c2605fc06480051eee42cc2db8a410ce6297c84786e10a99033e1d28ea50b95031609c809a81871c7429440858ab6418a038c5011e3501b633f8f48808f011c042822880d3036c0a88119031e01a40c58071004e036c0578151023204240368f6321aa0a6463689d1019e3f9c106855b01861a6435b85f10616077408e840907ee13aa034c18b00e2009c06d80af02a20464084806d1ec6435414c8c6d10a627447f3859b041a31ac08285590ab615742af858b2086109c0628f490a7607d4353806907320ad437382f1214617fc37c834083bb00147f3847c8317009c03880af01b6054408c810900da3d8c14c837513a20ae4128818b083a156c0c7c5a903ba16ba0c5c0051fce1a5413e8aaf154505460678071015e009c2c68465062e068c7964119844a31a40c7818b1e8239fc067802700e208348808119025a03147aa86310c520bc42ad855f051e19341288e8b0d2a1d4c256851502a205d4148c6f9039d054602a874f06760542147cf550aba1564318820d05e218a429d80cf00e2036c0028fe70b361034351865309560c2c252851902fa097c147860914f2271c548864114a90a3e002873913922a4c35e8a5684bf001454287391505089603880270cae1fdc280822502623c6a112c02700e202bc0d186d0831f3d040c7421b8df61c220c7c02700e202bc0c7855703461a720c7cc69031e0944353418f98d2086c067802701b601c4057820d10320a3c1128f1b18d2103440c8fe70b3604b40f984dd1eaa08e435285590aba157c383868309561be428c82f50d5e01540c790a2844b3f9c30e421b8316033c038802704363a9c05782990346430c2df81310ede109210dc18b1d4e033c634840d1e823e820c5c07101e6033c05780db004e08343ad829921aa062c0968f7a831731a43ad85391fce31ac7af85ef0e3218ac0c58053081a1a547e5418b821a0e3c20440cf804e01c406d818b0b1a119410d804d019e3a0c2868071015e036c01384650186042c2c6859b1d2213f43f88ddc819f04a40678557188506ce00288fc831701c401380db015e10b409481199fce3d2426e40d5800a0462038c02700e2195c2588653095e144c2809043000a3f9c10681b301aa1a6426e87070df20f7c52a40d580e2001401381b31482195c7358a7901b6182425884af0f56062c05b80b30f46141c1ef8a55044a257483f80d5077e1742112c13f027a07cc24c873d073a18620d9c0710e72062e7f38005020f0f9c54f40719fce1374083843300e23d0475c86651e92036c0138fe7031600140d9854f13922a7c549817f02b21af471d82f714ad06ce00287390c12271c5488f591c7610241c98a7914aa1904541418b9e823ae400281f3031618fc33280050e722a0c53c8f59098a39020c5c54f14862a144af8a7b01ab03942628d9280e3041c28080db1fce31a40388f1b03ea13741cf837080e3041c28a85010a26166c28380270f3201c415c82b70a4e0ad4634843301b600147f381d10d323d0478d85a903ea15742af84dd073206bc20483c701aa1ce4542895f14f6288c26282248237087420641198612283a083c4af0ab604167aa80c481b7211c7f380c51e9207bc083811903be036c08d8f411d72001439c8a851526130c53d81590209046e00284708233041c0628f550ab63d047a481ef1d7214ec42380051fce39ac257851308e21f2c002873913922a1454984c314f6056477284c50232295a083c0c51eaa156c7a08f4903de3ae429d8847000a25744e38a911506041c73584af14f23d642898079166e13143e58a55023334441ce809a820f3ae45418f4903de271c423895d1e82077c06d8a791eb201e4082c4c50329036e7aa855b1e823ae47c9863708663d7463585570372028206ac005150628847ac8a7912ba131403d8194810b)))) (q (q (ReplayFast.packedGroup 6 0x2a0c7ac8371073e0e4c1ce89c714be062c32c403f9d86157408a85b10dd2167c7f380511e463e1c340867b007e07d42da91070aea001402983d5137229644458a691a361be40b44053800a1ad445289c714be2a4437c81811ed6098a01fc5b11d86156404e832907320e7c4cc8169085e00141f18a5f0c122a0c1938612805b0274374858b0bd244340168171003900ee0028946807300144ad40358b0a30ca018c6430bc200e423c80a314ca1d7c1ea884e800f001c13582c1033a0d64025822f0b7e03242b5856907960f1c173832e800f00c426784d5006a419400340358bf63d2a003c4cf000e3a941358031007615ac2b484d309aa00d4184826506820ad401f403b8f2e0b0a018c26b06ca0d641b380350586014c01880050075014e2fb82c3045e00442b58569057a1f3c17383c6807715ac26780071d4a15a413f83cb099e0a9c6148c11186a308426c803a806b15642b584cf000e3a942b48567092e0c2415a8031079600d402982fd0e420c1465883af14c9014e26781c9195e094c01dc3af14d100d600284cf000e3a947ac8a6f075e32b2003c007010e17f41b38f4a800f133c043874d006a09cc3c780530bfa01941ac803b018e13841048007013a18dc0a040c7810e1e3c267874d0ace156440d4035810e141c27e80350f1e09c422e4035810e014c267874d006a09c406381eb0d4d031e267874d0ace141c2ac84fd066e0b0424a403b8576094401d408785f60d9417d8367018e021c65440c783ce0be428384fd08de0b0422d81351065021e0f380c700620be421f8c9b049a021c419424d989e1cdc30188250bca0b1c76b8ca2810f082426a850709fa115c22a873b010d031e17c8c26810f021c06341e78a0e13f422b82fb049a0c7400281e7099e0c2c53483d515210c2e2b585f7008a15a41388359045e09441e5424d800a09320e4cc2f0392314a126c2f9099e093446d8a9105fa1c7466242fd85fa11e43908cbe85fb1c8461a424d861210fc129830b05fa0be4129843f06120c2c390824d15050c2e65f8c3500720ccc2f0847907ba079c15a803086130014185825306120acc61a430b899e0f9c548430984a60acc17ecc1109b230a217dc2fb05f90c1662b81c918690bf627e850708ad001e315800685f7141c27e8b2308a90be62b385070ab213f4247849108ae115439d82c685ef00144e042f58c9219c2156c36d06a605a20f0ce0d055a359a012c657038200943c481e081b7036c3e9896485e7111c2218d6885d337541508dbe80e71404282807285c30b8415482af1bf50b8671a82a11c250b2667682a919e50b166b682a71c690ade8958dd71a7e0a8415f8dc0853f0a7c6aa82b31c6d0a7e15482a71add0a4670b82ad1ae905260a48ac901d22ad2147c3c1192d0a2632685f70ce1099e2f586a484b3337c1508cda81433d0429d809d1cde195431b84330f8a0c3c86d80a104ee1d3404084b483ab02bc0d14189813a20ca0c1c463097203ac17e81d509de13dc8464169800a060c0b48a50830700140c1895104b20bbc1318a0722023f9c04e89b71e822934525817f149e15fc231852314aa1d045298af31f0e14ec51a867301d6423c0c487830f0e292473887eb0c6e014425386b5085e136c209845483070964002816914a2099c12c80051fce02745268a4b14aa118c0028263140e039c12c82ef0e8213cc5298a470dd216dc7b781831489099e7f3809d149a12ec5254259800a295c39f825884c700140b48a510176295c52a874114a6441c1334169800a05a212cc0bb14a100ae784802a8483174c148402398d2008a112c6eb072d05b629a816c836f04540db41e3a07a0a8a0b2c12911010556106830a82970e040a541258b82129201bc20d006d038e0b8816481c31bbc29740bf882a1f7c3f98b2b110502ee0a981150e46027439c80bb0a723b0c7bd84dd1e82156c2ae85750c6e02fc309865518d639ac73c84331f263d740fa80fd21b61d3404080a1053e06e205fc72309ba18dc12f8739000a12ec05f81af07320e8487a8459144216cc3a68254817f118c25d849b0e72001454884cd0e46137408a8597138e07d429180e107260e7452f8a210302241c554807714821dc43bb87bb0ece402c092832b017e1d5c53740e1822a07d400289c7152229540ba815d058a36d41fa81df044a35e205dcf410e72001453c8723013a097c39184dd0e720014548853b02a6131439c8115000a027420a82410176184c7a482891eaa07d44e3855b00f206540ef84af0a261f2c1ce82631a2102ee28f841502a602ec35a88830ff2045c3ed40bb88c6126c0028153114e228c452851f082a15fc29d84c51dda0e74510807b08960e1c12c87d50fae037411280e701c6038405c80bf01761f943f08e710c12078c7ed847b110630e412186a90cea19dc2ef8155138d090639c800514aa10540a984c50e72001459b89c71146229c120828915160a3c304824301ba0e1c03d86aa851f118c28f84150afe131439c8cb31e8a039c09087ef0faa1f7c3f9878b089211ec44186b909f10a2629d873902a6001404e8f491eaa0ca42ad82890a261f2c1d08a2100f606bc6884289822a12b4257868b18da109c721823f1c8109063918005085e13dc27a84310c2601a47aa83290ab6182425689010d1629bc80d83990811045e3fc87e30fe6) (q (ReplayFast.packedGroup 6 0x287a06dc28302b5033e45c8e2d088e0772046c5490f021c1a041c15305ce1a1a036c16900a601b405d83e30d0d01b62be80538b4a23e436280cf00da1ba40b880530e0e1cac31c869506f60e8c07183b705461b0c3c0405382d205c400e816b0b4a023436280cf005a0dc4883818301b60e8c0ba81e31b3e020c08780531b020d2c6bb408383c606740b480830e9a369400283e31eb2377a06dc3a102e201b40ce8169005a1b140468371220e033c2d2801d03060574401816b0b3e091c3818143034a06bc0d58aaf01b506ae47c86c500da1ba42cf8aab1d5e17ec00790891e9611d428c414382d200b40b886c5011a0dc488380cf0b4a00740c1815d11f219ec34081ab081e1b540a141ab82e201b40ce8169005a1b140468371220e033c2d2801d03060574401859f048e367c12780da82bb07ec0ae4183876e2c2c35782a2819f05c403686e9005a05a439381b70e0e1b1400e816b019e0e841b89107033a31a40fd810f00a605741b18b0b1aee0d446bd416b8b6e0dc20aec10f00a636041a583491aee17646bd40db805a0f8c1e78af515fa2b6c57c8aef0306441c55240cf82d20e8c1ef879880db01b4002802d152e021e1f1816880db14fc29a850102d201b45838fd90e2a021a036c06d220e0dc2036c2ef00d9021e1f183cf010e2eaa036c06d0a6a05a400283e3152101b67748af30a7e150c29a851b0a0200b40b4815d07c60f7c06781fd021e036c0368d7f0b6e1e641d1415d9f0e19cc579853f0a86146c0b4815d0b6e021e04383e3079e05ac5d2415d87c605740d58bbb16962efc0c18ac0835715dc0b589ef03562f320aecb93172214445c7406d810e0f8c1e7806d02ba2eac5d78577101a2e947ec80cf174e262c83084c1157e087c1fe8b8a8513428413cc05104cf1a0433d86f884cb15f42a380c882bb0f8c1e78bab02ba01b210cc1a707f20b3c6fb4201800a29d20f1c79306e105ae0b58355101907860c382b08333208c0ad417b800a227a0bbc711043100e60bb817b005a00e20bdc00504c905de002844c8283161c40040f784ce19c2068c3a7096a1a8c35385570e7604f2059c09d0511028e002844e80930c8409a846f0f1e116201fc03f1066027402483f1040207846fb80c8809300fc419809d0fea02ac02480d1055a013407b80a3036e1424059859903fe0b1427840b383f61662051c03f0f56028c12686a2814700fc3d586a3007e1eac13c869c807f066406484b5049a080413c88d9028202cc04e84b5036e0b4410080690146043c37e8635052200fc32e414187f21372059c199096a0b440db80b3052a08040bd83f90a1d02ce25a81b705a2080405780b302821e8c0bd8c3d0a1d050605982d1015e3b540bd40b3804212d40db82d1053602cc25a81b705a20a5c0f182010a1e1b4c208861a81670b4425a81b7015e02cc0f18293080205040bb90e685370edc872829683c712d412682ad05a206dc100814102f6061c1cd83950f220cfc7b0800b0b7e078c16840a3896a06dc1688069021e028a120c33911410806120820100be1a9a120c4b5040306741ce824c80bf18e4100805f0d3206dc1268137163e1c042718f490af903de1bd83b7068a173414d405f8d4618e410082a3015618a4318870100be055407b8241033903c616880f1074e08242f881b70c521c9c1c983590386100c6a841c38dbe0f0c0e18408835712f410f4177835607fa021c04302ed06c60d8870507550bee3a48c1485f304d412642cf8ca60b3a173c00501762a4c4e48fbd0a9d0b3605d8686858f09ac12642c58aae1a8a154c2c505660aa46a941778a6a0f4a032cc690d4d00ee88788d712da0b3416386811dd2193c01d86f90b4900ee374896d1fba443c0bb80650d3231a43cc802d00a21c1c2a1809b03fe00ec6714177841211dc0bb85a4859b3ba4388896d221e0b1c46b82c98d021d4a163d10f01910aee3668476855f0abc6868e43088a391a157c2af1a16111c72242af88861b1a155c5411ab10a8667d82ab199909de13b824c8237001454740cb8196046a132c15312bd098e0028a8084a7001450e424d836e0c8a03ec6a707ca1a8a01dc18b0076178c002807d059908a6025881483d70b2415782a11a01079e287839302d1024e022809b012614e42aa41e3841a16220dbc1b7062a03247bb84dc83c3062428741c98a7e1c1c63c86f8837708a406441b7836e0c541f38005005a02ec54f41b7800a0c540648d83077506761ef81688333078415982af1a8d05ee0fd861a828307fc30d40c78cb6173a05fcf1b026e20ca051c17b0c6901b61f1806c810f0f8c1e78ba280db0f3c4f3406583c6017e32986490545014e1f180da807f00140dd402d800a00fc0298371005a1ba41c9895d0f5a414c7aa4053805a14ec88385b700a605a44ae8609220240ec2d489c71e8242442ba8a910d6a3daa029d0a10cf61a043748241114a014a01fc6e90a7600fc38a90a10d0219ec1f18169048216a42af821500a71be437890de807f00b4374853b007e1eb42d4855d20960e4c1b8403f87aa254a016c09d1fce045401f802d000a014c1ea858107c605a403691071e3e299c5348a6314ca28dc25f846300be1f9405f4053800a1ba401f853b013a00b43e581151fce014c8838d83036e043c7ac81991b35014e002803f005a02747f38a790c26) (ReplayFast.packedGroup 6 0x24c0ca80af00a9000e0208fe7000618e426e405580aa0432001c0410bd604142ad90430d2a3f2c31e8141025a033c256851301ae157404e81d10d363f9c3818003007204a4181801706060d0c155835904c1000e08e818b00050506082855b20b2005c80d40038192235c3a986b30006131412f412d820a010434a855b20863f2c2f5812d07360e7c31e412d820a15742af80690ac5040e82180410d2a3f2c2f5806d0c790086082855b2086010434a8fcb0bd6008431e806d00821a6c04e869503a2035c0b283030ab6005c1b28342802f010434a84ad0a26410c0e885eb004e193437c801680430274020869503a2035c0b281050abe157434d806907920dc41e483430192058a00bc64d21aa00840e78016819f010413d80410d2a074404e904501ae04b42ad84ad08763f2c34d8097008a05ea020c09d008231ac08e8f411f42033c34b81d101ae08fc15740d79e3616bc2808862819f010435281af019e156c06b8127209e0e0c11e40d7819e157c2ae8041035606d40d786a50d06192404e8f411fce17dc0ca85830baa19c406b840708060dc44238f6702e608cc01c8103008d035e7f381830dbe0ca44238039008e077c7a48240819f01040d581b5035e1a943248c6b013a3d047d08fe70b5e16a428080cf0b8205040ca80d7031e101c204871709d6060c1b3856f038a06c40b484af0e9e0f7c10e40d7828216bc0d78041013a211c0ef803901ae011a0a0c041013a31ac7a08fa10d4a16a428081ab036a033c2d781af024e01a47f3809d0686080c257856d0ade05041c184028283060c76a8847028106d61058209024d033e3418649019d06be04e804118d63d047d082af0239033e3a985d50ffe17dc06741ab836e3f3a0d2c6831165068620382ae83070f2c1e483390811049e557827d01c5028619a836a8127009c17240418126049c020809d0cda06240998f1b01b214043ae4093813a02840d0866d1e823d74049818301361e640bd4093813a3d0404080a1030609c404941a18342027417a80a10349068605081a1034b09dc35241a18be617dc0d040218c9a0a640ea801100420e220d0c697068635746b087ff0dfa224c06340a1a2023f9c00280a109b9065604e867104a105ee0348342824f05ec042c12702663c6c04285ae82f705ec0c1c1af099505ee7a0809d1eba442a0bac799039502de0db8c6922020c8424c80b682b315f40f480c882a3047403c809b05a5046e12682b4819f033c08cc45902390426292857919f90286016853b1e9216a42ad81090eb63d6c7e580a10c6e311409684e4821302ec0168f411526027454289c91e9204740ac8109108e257c03c84c5166e05a408c81df0329046629d85a90ab63d0404e84af0a260e743e5868c821302ec0168f410a7616a42af855d0ab61a1c7a4806903ea0b9c644816906ae0f5453840c78a96031c0a880051fce05d2063c00507b200140ba811b018e19cc0848005147e0464075809d04c640143f7878b210a2714880895b20de30c435885b714b9046e7a0811b018e19cc0848005147e046407581cd093602741318463097612dc4ad811d220214e44e2817f0a4642143c287871a3a1fac66784a7085e115c44c861107661dfa063c109000a28fc08c80eb013a098c7a08463023615fc0bd811d086212dc05684150a3e1f9c3f487e10fb211ec063844882f702741318109000a28fc08c80eb1d8618642ae872d1db61b7437786f314ba41743c187850fc21ef40bd90491dc6038a0bdc4630212001451f811901d6073424d817b12b6043c25d90e10ea61c7c6ce4119893604240028a0f030619cc2c981a70231060e2a58005141e060c0d2809d04c604240028a3f01762a7430c8f7b022e3c8c0f781f114ba046c4e2895b0302346c29180e902d240140fb87e90fde34743d88e5303420b8c0718075046a18ec08f41a5813a098c00284bb096e256c81f811c830700740ba4117803a3b0c2ae85b48213001454d8117021105d605d8a9c82a300145444117800a3ddc54e80bb0a1d040678d81d30a0616bc339878c803b05d408e8005003a1d040808a5f0952060c4ae4101800a00743a0811d02ea045c4e38fe70c26027454188a502a21b840c0819f18b6257403c869114820f3c0808168833f04742188595150612dc2958a911eb2133416c87fd0dfa3e6208bcfe70c26027454181ef048644043b780dd12ba2a441c38075022e06d20c1c3fd000a3f9c1fd8a2503ca184c5208673040e271a0bac005085200720b6c00508a105460ba816d003a00140a8811d152e067c4ae8191000a14744e386d3064a276c3b887bb001105d63a2801c82db00140a88a6e82d701ec07141518e8200760a8816b005a00743a180cc82d7441c0a8c00507b200140a88fe71511054600e8151023a0424002895b097e14744e285b702be297406e860682a307c40a885470d6105461ea801d800a007454d8005005a2a5a00ec0051536001400e88dd14bd00760a18005023a014c45289c702a200740b6839d0a6a038c1ad8cd904d22a0a0a8c005138e060402985a3023a2a442bb8feb01460c1c3098601073a038a08ec16b023a00140a8874114f105ae0b5800514f50476016811c82d702ec08e415d9b7a1bea08ec2010e860472071c00501c6131c1294143873e014a071c005144211fc510802d0e82))) (q (q (ReplayFast.packedGroup 6 0x1a043298003013a02d4106829d003200c423b85d50dda100407085a7070a013201fc00505be39844de40318cda06e43b68aa709690046013865300061a4c01f829d0022182c2de81f3013a3d0475d80310b4e115424c841709b900fe001865307d2009c0f8809d016a00fc0258409077a0e1402685a709fd01362cd870e809707c40f9859b006215642d388130a32018c0a6837e807f1574018cf5509b9009e7a4802100063dec78d80b70a0a04fc03080af0216044c75484dc8043194c00182e501560cbc0998e631e921a9c265887b0d2616dc00ac27b0751000e0018015004200c401c802718d2021425a4027806200e40018015004200fc013809d100a195c25a87f7027201c201fc2a3026a0b42018c031023a045401080150006027401f806905a100fe29c843321b6066a018c115087e01a401080150006027415182d1031205d2010c0691e82005400182d1013a00847c8804d08660d7a010c02100623d7c08e801500060b44151809d007e0b840f58833017e111c190853b0f3a1b6201fc0311ebe047400a8003054606dc168809d18d21e6401c858701c601ec01f8f550ab6410c12487030d3a095433e84c50bce1be4043403f81c60474063879d0c421c7c68f40319ebe047400a800305460084061803118d21e640b580388063005400182d1054600fc170812b026e111c221859d0d320a92010cfe70599005604e80150b1600c408e80550072012c03280030e9a0084039807d0f32038c8678fe704bd01f6126826f008101ce032805504d6046a032c0210006019202ac02100060154190806580d20e9a02ad101002a156c6de8847009600c401090430aba156410480030b3601541d386a70d4601f409e886d0be2055433e84ab0a760bc40928519218a004c0cb870309d5015600a855b009600c408e8021013a162c3a6800318d2015409884b10d3201a4020405598d2012c018811d0042027400a858b0e9a000c06b813b0d320c34020404b802a156c02a84af0876012a02ac061009701140188003008e02648808096808f09d413686a68063008404e80150b161d342ad8003086614e47ad8f5f1f26115403080450d3209d45918f1b074e03040858c590d91008604e80150b161d342ad80211eb641147af4021802a156c04e804b00423f0407f80f901a500860108031025204ac7a480030d4e09cc03e40318042005404e8c270ab612bc2808031017e31a2018c0150ab612c425785150a0219f442390430abe15742ac820900063f9c2cd86a70be217540c1840701da0dc410485f100621752010c09d184e012c41980d30582029c0104031824a058c3064021802a156c25785130a2a1404258867d208615742ac820900061a9c2f885d5004218e4092808c804317c42cd82730c19005604e8021002a00c40259022806300540188f550006063c03483a70f3216bc761832900a90056018801500060192018c021013a011c077803100960362018c047004200540018031064204bc098878f18d616ac08e850100823d8c005404780060054010809d04520b1c018404185520a7c220844705423452018c6a10aae0e9a010c01500061a9c0108f55006231a43cc818f13263b541d44031802a0104126826d04ba00840188209033a088c11085a903a214040d280730cfa1ffc05085d4808301047f38021036e00c4761811d000e00547aa80030b36211c19080470022031c0718621053e1e8432b84b0808f0824117822b0b7e071c1ab856f02b901060188007013a166c02580a9058100c62b68040804300547f3809d004206dc761811d1d4e00c41608189108e04d40d04031819202740108ec31d4e00547aa800318d20ad43cc8039023a038c03d80c70c4216a429e809b19fe344c68f8cd1000a00c2010c01500061a9a00acf55013a3b0c010804108da005401c808b04ea09bc3228046811717c431e83e50c1e12ca00ac021008211ac2b7856d0ace027476180150be23d541048fe70b36211c467863d064209d4045813d184e02a42ea816303060dc2020cf53095d008676185f11eaa0824001809d004219f434c83e5016216bc02080f302520e9c2ab810b0196086a020c0210b5214f42d7809d0d321a0c33e85f10006166c058820903ea03f40ec870b021619141d3402180d201040108ec31eaa000c1d3826f0b5e16a429e8055818a00e408e8fe7013a038c86780bb0dad0106001846f0d45008600186a3002f04c42d74015800606dc63340038042010434a81d1002e03e401c802701ae000c0ef809d1f963d0434d865b1fce01541a181650126156c2ae855f208607d400a8753019e0f2c15684050e060e543ce40cf868602e408e81ed080a0cd403680c702d200140d983e30d761204541409380821a540e880d7002e03e400181df031d0156020869503a2005c07c80d70006077c0c780410d2a156c06b81d10006077c00b80f903ea410c7e585eb04e618f41cf81028043010434a81d1002e03e401380d70006077c2f5869b1fce0274338864b1ec614042d4855f10660d0c064819d07de0d6485140179fce137400180410d2a035c0e881df1fce10242038f550ab615742af82150042005c1ab40218c52067438184eb0ea5000e0018371000605c40108105019e010434a855b095a10ec821855f013a3f2c7a08fa103a217ac864901b0ce2) (ReplayFast.packedGroup 6 0x992003c3670026003c09780330052001c63483210f1e06dc844811d0032006c07880408037168432b82ff0fe2009200cccf70f5a1642009cc69001e04bc190878f0d36413422c811d0026038c1cf801880270d64007812f18d20c843c7869b08b2047482680e300260e4c00cc0c70c420ada009c319025e31a4190878f0d36116400e811d0bee413434b8209036e085c1d482250386100c157400f841231a4190813b008a003c009801b005e2a9a007cc690412003c00c403398d20c843e4401980320bec064402f8a2a14143c7873b08a900ae1328c688047001451d401b830e004e0df877a801b000405c878f054e0acc7198e49063a413409d4001800209343c7800d026a04dc22c811d0026006c2218dea80370004126800d026e37ba009c001049a003409a813719d10036000824d001a334409c8d3e801b00346aa8001049a1e3c01c8d2b1ad2004c6b7801b045a0bac6b8835d1ad5006e1ac80131ade00043c78d691ac60d941b38d331ae61c8440e84731ad5004e0068d55036e0af2006c0010f1e09fc14f831d005d000616082c3056a35546b7864300363abc6b480011a56004c189800d19a201141188d6b0b7a11cc1098d4d006e053a006c2b5058235540008d2b014a006c7578d69081608141618d6f00b200cc0118d63075e37943d287a7001a0a0c0a38d330bb235cc390834d02b5008e16080011a560ad46aa801b1d5e35a41618d6f0c860c94011802b1a9a053c3d287cd062235aa011c01b02d1004e15a82c11aaa000469580a5058635bc00d8eaf1ad217842058643040a009c0118d4d00960b5c02e814f0f4a1d2c3e6803f19a2011c0198013009e0034699815706aa0d2c20d8d731ac601ec823836f047500fe16080231a9a012c00d8c2d000e01142858d73069a0d546b18d33029606b48998043049500061608d6b0582006c7578039004635341618d6f1ad2178415a8d550c8611cc330881f10421ed43e6831119a201140308051012e379421f8001083100e6097802f9ad6116466882f30239006e16080391a9a008c00d8d2b026234fa00dc2c1007235340118313068e0ad46aa8205058635bc052801b1ac60ebc6f287a50f4e1edc141815b0e4235cc2ec8d33028e201c196836f0b722bc41228cd100ae00bc006401b858200e46a68023062605cc1a382c31ade0ad46aa868f1ae61c846b281450716172430b82451ae2006c1dc83450f4e0eb406d4039856a0b046aa804d056a0b046aa82c31ade190c01c803e8097012c0b4405185820ad46aa82c31ade190c1d78d630d1e35cc39085df1cb6207c3da803e8047093416080231ac900ae6b18347005635cc1aa8d3306fa37d42e08d5680570d1c347837d2161008e12682c1023635541618d6f0c86082401382ed00a2358c1d7802300aa35cc3d285d90e8e3794699809f01be0d2c695816900d6448c0b9802a80a30bb4126828b02e6014202ac7b7040a190c0118d730bb234cc1a58147100e0cb41b785b915e2085c1228cd11a56015c01780a50019014612682c1023635541618d6f0d1e35cc39085df1aca093417681450716185c10b8d71076234aa025c2c1023635541618d6f009600e4026c3af06b2358a025c24d0582046c6aa82c31ade190c01fc14f007e34aa023c24d058208c464c85c11ae605a41aa834d1aae358c1bd8d6480731e9c14183470072056a01fcd65047e34fa01bc643008a1ea43a880370a1608c46b985d71d9500de01b80398e420d9c6b94037868e1e9c14187a90ea2190c331815b0bbe0ebc6b983611ac5009e01c80a280470d342ef87210332197a00ac0150039008631b80510dd214fc2a882790d9a07242e3876a802b005481f81d6802b001400a83ff07f240fc0108027006e008c445803e804731a4011803f01c6083c105820d046e1e6a01fcc69000a00fc13c83d8804731a42a280231b4a058c28b80bd1d7500fe00287d107b100de81f816c804f0fe4002802707a214ca013d03f0ef9008600a816900a6031c81f83f90e8a0f3c07a4015800a40fc010857b002a0f62010c7450076031a00ac05305760142008c0110a02019c78d8139002a000c01688ed0d4a1f441434015802214042d4855f1e3607c4880806700ea000c063802108ea23b404883a907560fcc00a8741000a184c3048f0f1481005600289b907aa271a008c011002a0b9409a86a2802b004401380148063001454640159e923dec26580150d461a741908c690932315414c401589963dec04e864d002a068c07b83210931005632684cb1e92000c15c813f0d4a018405790d50226449400a4027802208342cd813903e607c40138f550a761f4403785590aba1a8c352864d047218a431c804d00c61d4c24c85210e061acc14e80130672065a013c011004307c40f98139022a01d410686a30d4a19342f5802105ba096c23b829d09320d3c4154021818e000c002815301aa2a344e48f0f1485004604e8021004e04e4008802d018e3d0401880d10d2a02cc1478d5d0dfa3582018c0111e8200b4063802703e207cc09c80210ce601d4001809d016a08342cd80310b6e1c54146803f0096047400280470cb60b2433684d30dde038401b85a70d6a14640be80550c4e0bdc18089be80ab04743b887730fca39c44418166808f1a9c25a804707c9012e0f98091075100fe01f86ca8063)) (q (ReplayFast.packedGroup 6 0x5242048d94801b002c00b8007005a004c0008003006212ec23181790a76003400e80391e8200ec004800501d2148c00787ef0fca1da401a8123082601d408c400f8016000425d84631f1e128c21786730042007c040869c801b000400b8007005a01e40078005001201b4005800700021b3c5138c05073a05bc0068022801f002c00080070006005c01680310862004c59b863302d21f741c9875513b60042006c00b102100060178007001a009401b802d1e82020c0b48393001600cc003800d004a054c00c8003006e00b4018801b007603ac7aa855f1e820634009800108120a0400e86a70d4a005400786928037002c0038025006e00b40068f41010605a40a98005003206340bf80030062004c0bc8039073a105429680e280330024015854e802b002c00a801b01020062019c3d5001100a6019806d018d003e864800e8037005400d402386f2008c2fc858b0a621dbc0618cd5035200a2002c005152500ee0028a42807301b40db853b003a1a9c35286490d0a1be4383889300721d6200cc019004100e62fa801e805f001c7a480368037006c017400f800e005c007802d006f031c019c741001100be00c801e805700b43a080c68053045402d4027822a043a012c1f1004d00060008026804710fc213402188ba047200fc4550239007631b811c803718bc08e4019886a047200ac53f0239004e0028a8480230014530400f800a29c2005c09d000d002600280190012002c54b802d000602747bd80c70c262a0c08e876f02022a42006c1f3004d00260068027001e0022006c00d0d0e004408a80bb03f500460088008801b00240068609002307bc003400d80120034007c1f3000d00360e681fb001e29bc004831f00060274309800d1505003e0c88007001e290400481ef0c120c7c001809d1eee184c541800d14dd003e00482d500162a5c0f981ef005a009c30480c7186203943c287bd0006027485c8613021e2a0c07184bb02421e646c9400b8b46001a004c007059a002c00980090c1207d400880011c7a003c2004009813a2a0c0018613005a031c004800b14be004c52089c7030207c400e80271d863c8c34880770aea2a4403a80e31e0218ec7ca816908be047a007c00300120c7c38a800f03e237dc00e82191ee6069c0af80950a721db428980610c21003e04e8a830006184c231800b14be00b406386e1138e060430481f51e8200440074009802629044e3800b14be060406482cd00121e1400181e90c26423c30440098016297c4e382cd005a031c37080c90e2a06043de8009064a1b4c30481f50022182401680c7000602743098a831e82118c007c00f033d004e00980c9000e0c7c16681b7002a00743b6807e802b004c166802d018e000c3098689036e02740058a5f0dc2271c0c0831f02ee3d04351819f112e1d4a009c0130c1200543e38df700331a1c00bc0bb000d00560098609000e07a41664013839a07e47bb82cc8017001c16683fb022e290430481cd03ea04540fc89c7063e005453781bd0f86004c3c387eb0006027400081530c262a0c343801f01d604748028673001500560e681f903ea04540a985b70d0d004e08a831f0006027400081530c262a0c34384b708c616dc1fd811d14de2904761800b037a1f0c07585750ce60ed40ed4011839a07d40fc8001022a000c04e81530c262a0c34384b7005a04741d48f411d8614e40488e890c763694824855d086e1a943a6872f047a049a007c9c702fe003c37a869e801f1cb47b7868901d62902006c463075a0734880853d004e12ec073812121561e1c3f58f8f015a128c217811d0ce63b0c108855d122e412c398817710121bcc3a9862480173b6c35287110e261c62003c54b001e002c2be80530726003400a81f900020e7407186e9000a00445048013023a21fc68e880f002e42cc3928007019a03240c2874302122a0a00bc053073a0e4c01d867b0d121a040b086f909d1004e000805304f21f42008c00513861d0c4e3400d801a003e2e2857a801b001400581ff004e15f4029839d001a1d0c06689c321420a241338150801b15f40298393073a0034005802701c62a5c4e38a5f0c122c443bc82270ee22a0c5208111213e3ddc07d87c3174d00360298f1f00420072005c1430af9001e85984010e650006005857d0016001c190800118d200140db80c9033a0f9c54b831f09921d1406390a1050a050c01083730c2607e408e84bd1b99002e003832101c600040db8c69022a44040018005001a00b406383e70c12184c52f89c7148203ac85c8ff32109001e6348115000e002c006c00502a6041a005c00b18d1001e6348007001716dc0644007877631a41f581e6800300040f8815918d100060db8c690642000400386970d36154c005800d05f204ac071825905d2003c12b82b6801f35ec6e28db9093a0b6c011400d801600041658c688017001c0db8c6903aa0b9409d80110055001e0008c69000e04ac30d400798d206dc00384d1001a00040058ed50c3631a419083690d3a017c1d4400d856207040c984028017440c0f0400780022c7c6344001864231a43c7802900020afc2378c27009200f408e400198d2067463483210412038c0db800f025e004c1ac8007018e005c17f800b01120ea4047811d18aa188400680010566392c2218d1e802f31a40dd8c69002e) (ReplayFast.packedGroup 2 0xdc00b8007000600040168031001a063400280dd01ce090c2a740058016003c003802d002e00340c680130002000c01884bb08c602b4004800509ce00a2004c7e5082a147c01a8008801f002c003802d002e00340c680130002000c01884bb02f200e41948399004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25757 : (runProg 6 (evenMask 217) (s25757,get4 s25757 0) p25757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u64 (R u32 (R u30 Z1629 30) 32) 64)
  have u24 := (R u64 (R u32 (R u30 Z1640 30) 32) 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5055,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1619 u96 96),(R Z5968 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2575,(R (R Z7426 u24 24) u31 31),Z2575,Z2575⟩⟩,⟨⟨Z164,(R Z4132 u78 78),Z164,Z164⟩,⟨Z1063,(R Z5169 u78 78),Z1063,Z1063⟩,⟨Z1969,Z6388,Z1969,Z1969⟩,(R u120 Z2818 120)⟩,⟨⟨Z343,Z4536,Z343,Z343⟩,⟨Z1191,(R Z5415 u126 126),Z1191,Z1191⟩,⟨(R u107 Z2228 107),Z6814,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u43 Z522 43),Z4835,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1390 92),Z5646,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2335 45),(R Z7057 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R (R Z5086 u78 78) u126 126),Z923,Z923⟩,⟨Z1769,Z6058,Z1769,Z1769⟩,⟨Z2648,(R Z7507 u24 24),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),(R Z4180 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1100 30),Z5195,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2018,(R Z6476 u24 24),Z2018,Z2018⟩,(R u120 (R Z2889 u104 104) 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4668 u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u120 Z1246 120),Z5461,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u43 Z2245 43),Z6879,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u30 Z3176 30)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4891,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1459 92),(R Z5707 u126 126),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,(R (R Z5113 u78 78) u126 126),Z962,Z962⟩,⟨Z1849,Z6118,Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R (R Z7667 u24 24) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4246 u126 126),Z267,Z267⟩,⟨Z1133,(R Z5283 u126 126),Z1133,Z1133⟩,⟨Z2058,(R Z6658 u104 104),Z2058,Z2058⟩,Z2969⟩,⟨⟨(R Z404 u104 104),(R Z4730 u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1304,(R Z5508 u126 126),Z1304,Z1304⟩,⟨(R u107 Z2277 107),(R Z6928 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u109 Z659 109),(R Z4915 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,(R Z5805 u126 126),Z1510,Z1510⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z5137 u78 78),Z1019,Z1019⟩,⟨Z1890,(R (R Z6248 u16 16) u24 24),Z1890,Z1890⟩,(R Z2757 u56 56)⟩,⟨⟨Z304,Z4428,Z304,Z304⟩,⟨(R (R Z1172 u24 24) u31 31),Z5345,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2201,(R (R Z6767 u16 16) u24 24),Z2201,Z2201⟩,(R u43 Z3009 43)⟩,⟨⟨Z480,Z4778,Z480,Z480⟩,⟨Z1342,(R Z5586 u126 126),Z1342,Z1342⟩,⟨(R u109 Z2319 109),(R Z6980 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3392⟩,⟨⟨Z761,Z4986,Z761,Z761⟩,⟨(R u32 (R u30 Z1531 30) 32),(R Z5845 u126 126),(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨(R u49 Z2528 49),(R (R (R Z7337 u16 16) u24 24) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1623 u96 96),(R Z6006 u104 104),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2591 49),(R Z7432 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,(R Z4144 u78 78),Z178,Z178⟩,⟨Z1070,(R Z5175 u78 78),Z1070,Z1070⟩,⟨Z1987,(R Z6420 u31 31),Z1987,Z1987⟩,(R u120 Z2822 120)⟩,⟨⟨Z347,Z4592,Z347,Z347⟩,⟨Z1196,Z5431,Z1196,Z1196⟩,⟨(R u107 Z2233 107),(R Z6833 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z547 107),Z4853,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1394 92),Z5658,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2339 45),Z7078,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R Z5091 u78 78),Z929,Z929⟩,⟨Z1780,Z6074,Z1780,Z1780⟩,⟨(R u120 Z2659 120),(R (R Z7570 u24 24) u31 31),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4184 u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1104 30),Z5219,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2038,(R Z6486 u24 24),Z2038,Z2038⟩,Z2893⟩,⟨⟨Z381,Z4698,Z381,Z381⟩,⟨Z1275,(R Z5479 u126 126),Z1275,Z1275⟩,⟨(R u43 Z2249 43),(R Z6893 u31 31),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3252⟩,⟨⟨Z602,(R Z4896 u126 126),Z602,Z602⟩,⟨(R (R u92 Z1464 92) u96 96),Z5738,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7181 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R Z5118 u78 78),Z985,Z985⟩,⟨Z1858,Z6164,Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z7823,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R Z4308 u126 126),Z277,Z277⟩,⟨(R Z1142 u94 94),Z5297,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2067,(R Z6715 u16 16),Z2067,Z2067⟩,Z2982⟩,⟨⟨(R u1 Z423 1),Z4745,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1312 30),(R Z5540 u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 Z2301 45),Z6941,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3321⟩,⟨⟨(R u30 Z688 30),(R Z4920 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1516 u94 94),Z5815,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z7308 u16 16) u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1024 92),(R Z5142 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1925 109),(R (R Z6272 u16 16) u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2764 120)⟩,⟨⟨Z310,Z4468,Z310,Z310⟩,⟨Z1177,Z5365,Z1177,Z1177⟩,⟨Z2205,(R Z6774 u16 16),Z2205,Z2205⟩,(R u107 Z3031 107)⟩,⟨⟨Z495,Z4788,Z495,Z495⟩,⟨(R u92 Z1349 92),Z5605,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2323 109),Z7017,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨Z775,Z5023,Z775,Z775⟩,⟨(R u32 (R u30 Z1535 30) 32),(R Z5855 u126 126),(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨(R u49 Z2532 49),(R (R Z7377 u16 16) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R (R Z5071 u78 78) u126 126),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6034,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7474 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,(R Z4158 u78 78),Z186,Z186⟩,⟨Z1083,(R (R Z5181 u78 78) u126 126),Z1083,Z1083⟩,⟨(R Z1991 u104 104),Z6434,(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2833⟩,⟨⟨Z351,(R Z4614 u126 126),Z351,Z351⟩,⟨Z1228,Z5440,Z1228,Z1228⟩,⟨(R u107 Z2237 107),(R Z6863 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),(R Z4874 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1442 92),(R Z5685 u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7110 u24 24) u31 31),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,(R (R Z5100 u78 78) u126 126),Z933,Z933⟩,⟨(R u43 Z1789 43),Z6088,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2665 120),(R Z7608 u31 31),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4200,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5232,Z1114,Z1114⟩,⟨(R Z2046 u104 104),Z6526,(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z387,(R Z4703 u126 126),Z387,Z387⟩,⟨Z1284,Z5494,Z1284,Z1284⟩,⟨(R u107 Z2269 107),Z6910,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u92 Z610 92),(R Z4903 u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1472 30),Z5746,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7230 u24 24) u31 31),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z5122 u78 78),Z992,Z992⟩,⟨Z1879,(R Z6188 u24 24),Z1879,Z1879⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z294 u78 78),(R Z4362 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),Z5306,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6726,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2992⟩,⟨⟨Z455,(R Z4755 u78 78),Z455,Z455⟩,⟨(R u30 Z1324 30),(R Z5570 u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2310 45),(R Z6963 u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4946,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1521 30) 32),Z5829,(R u32 (R u30 Z1521 30) 32),(R u32 (R u30 Z1521 30) 32)⟩,⟨(R u113 Z2518 113),(R Z7321 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1029 92),(R Z5147 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1943,(R Z6288 u16 16),Z1943,Z1943⟩,(R Z2785 u126 126)⟩,⟨⟨Z331,Z4492,Z331,Z331⟩,⟨Z1182,Z5372,Z1182,Z1182⟩,⟨(R u43 Z2216 43),(R Z6787 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z506 u78 78),(R Z4797 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1381 u28 28) u31 31),Z5629,(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u109 Z2327 109),Z7028,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩,⟨⟨Z812,(R Z5040 u126 126),Z812,Z812⟩,⟨Z1610,(R Z5862 u126 126),Z1610,Z1610⟩,⟨(R u113 Z2552 113),(R (R Z7384 u16 16) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R Z5077 u78 78),Z908,Z908⟩,⟨Z1754,Z6048,Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z7489 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,(R Z4168 u78 78),Z191,Z191⟩,⟨Z1091,(R Z5186 u78 78),Z1091,Z1091⟩,⟨(R Z1995 u104 104),(R (R Z6464 u24 24) u31 31),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u120 Z2873 120)⟩,⟨⟨Z357,Z4628,Z357,Z357⟩,⟨(R u120 Z1234 120),Z5451,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z2241 107),(R Z6870 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z565,Z4883,Z565,Z565⟩,⟨(R u92 Z1449 92),(R Z5700 u126 126),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7149 u31 31),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R Z5107 u78 78),Z954,Z954⟩,⟨(R u107 Z1827 107),Z6104,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2672 120),(R (R Z7635 u24 24) u31 31),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z247,Z4220,Z247,Z247⟩,⟨Z1125,Z5244,Z1125,Z1125⟩,⟨Z2051,(R Z6630 u104 104),Z2051,Z2051⟩,Z2956⟩,⟨⟨Z396,(R Z4722 u126 126),Z396,Z396⟩,⟨Z1293,(R Z5501 u126 126),Z1293,Z1293⟩,⟨(R u107 Z2273 107),(R Z6919 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u45 Z625 45),(R Z4910 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1504,Z5790,Z1504,Z1504⟩,⟨(R u49 Z2502 49),(R Z7294 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z5127 u78 78),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1886 u104 104),(R Z6236 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2731⟩,⟨⟨(R Z298 u78 78),Z4388,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R Z5325 u126 126),Z1161,Z1161⟩,⟨Z2175,(R Z6758 u104 104),Z2175,Z2175⟩,(R Z2997 u126 126)⟩,⟨⟨Z471,(R Z4763 u78 78),Z471,Z471⟩,⟨(R u92 Z1335 92),Z5578,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2314 109),(R (R Z6974 u24 24) u31 31),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩,⟨⟨Z752,(R Z4964 u126 126),Z752,Z752⟩,⟨(R u30 Z1526 30),(R Z5837 u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2523 49),(R Z7328 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3654⟩⟩,⟨⟨⟨Z159,(R Z4116 u126 126),Z159,Z159⟩,⟨(R u92 Z1033 92),(R (R Z5163 u78 78) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1962,Z6336,Z1962,Z1962⟩,Z2807⟩,⟨⟨Z336,Z4512,Z336,Z336⟩,⟨Z1186,(R Z5401 u126 126),Z1186,Z1186⟩,⟨(R u43 Z2224 43),(R Z6806 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3052⟩,⟨⟨(R Z510 u78 78),Z4815,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1385 u28 28) u31 31),(R Z5636 u126 126),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨(R u45 Z2331 45),(R Z7047 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3437⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z5048,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1614,(R Z5872 u126 126),Z1614,Z1614⟩,⟨(R u113 Z2556 113),(R Z7411 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5056 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1620 u96 96),Z5978,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2576 49),(R (R Z7428 u24 24) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,(R Z4136 u78 78),Z172,Z172⟩,⟨Z1064,(R (R Z5170 u78 78) u126 126),Z1064,Z1064⟩,⟨Z1975,(R Z6402 u24 24),Z1975,Z1975⟩,(R u120 Z2819 120)⟩,⟨⟨Z344,(R Z4546 u126 126),Z344,Z344⟩,⟨Z1192,(R Z5417 u126 126),Z1192,Z1192⟩,⟨(R u107 Z2229 107),(R (R Z6821 u24 24) u31 31),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u43 Z531 43),(R Z4836 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1391 92),(R Z5650 u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2336 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5087 u78 78),Z924,Z924⟩,⟨Z1774,Z6060,Z1774,Z1774⟩,⟨(R Z2650 u56 56),(R Z7509 u24 24),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4181 u78 78) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z5197,Z1101,Z1101⟩,⟨Z2020,(R Z6478 u24 24),Z2020,Z2020⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4686 u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1248 u96 96),(R Z5462 u126 126),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u43 Z2246 43),Z6884,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4892 u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5723 u126 126),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨Z2435,(R (R Z7176 u16 16) u24 24),Z2435,Z2435⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,(R Z5114 u78 78),Z967,Z967⟩,⟨Z1850,(R Z6124 u24 24),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z7797 u31 31) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,(R Z4248 u126 126),Z268,Z268⟩,⟨Z1134,(R Z5290 u126 126),Z1134,Z1134⟩,⟨Z2060,Z6676,Z2060,Z2060⟩,Z2971⟩,⟨⟨(R Z405 u104 104),(R Z4731 u126 126),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1305,(R Z5519 u126 126),Z1305,Z1305⟩,⟨(R u107 Z2278 107),Z6933,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u109 Z660 109),(R Z4916 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),Z5808,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4052 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1020 92),(R Z5139 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u45 Z1892 45),(R Z6252 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2759⟩,⟨⟨Z307,Z4448,Z307,Z307⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5350 u126 126),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2202,(R (R Z6771 u16 16) u31 31),Z2202,Z2202⟩,(R u43 Z3015 43)⟩,⟨⟨Z483,Z4781,Z483,Z483⟩,⟨Z1343,(R Z5596 u126 126),Z1343,Z1343⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3393⟩,⟨⟨Z772,(R Z4989 u126 126),Z772,Z772⟩,⟨(R u32 (R u30 Z1532 30) 32),(R Z5850 u126 126),(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨(R u49 Z2529 49),(R (R Z7339 u16 16) u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6008 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),Z7442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,(R Z4146 u78 78),Z179,Z179⟩,⟨Z1072,(R (R Z5176 u78 78) u126 126),Z1072,Z1072⟩,⟨Z1988,Z6422,Z1988,Z1988⟩,(R u120 Z2823 120)⟩,⟨⟨Z348,Z4596,Z348,Z348⟩,⟨Z1197,Z5432,Z1197,Z1197⟩,⟨(R u107 Z2234 107),(R Z6856 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z548 107),(R Z4857 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R Z5661 u126 126),Z1397,Z1397⟩,⟨(R u109 Z2356 109),(R Z7083 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R Z5096 u78 78),Z930,Z930⟩,⟨Z1781,Z6076,Z1781,Z1781⟩,⟨(R u120 Z2660 120),(R (R Z7572 u24 24) u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4186 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R Z5220 u126 126),Z1105,Z1105⟩,⟨Z2041,(R Z6488 u24 24),Z2041,Z2041⟩,(R u49 Z2902 49)⟩,⟨⟨Z382,Z4700,Z382,Z382⟩,⟨Z1276,(R Z5486 u126 126),Z1276,Z1276⟩,⟨(R u43 Z2250 43),Z6896,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3255⟩,⟨⟨(R u92 Z603 92),Z4897,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R u92 Z1465 92) u96 96),(R Z5741 u126 126),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R Z2483 u104 104),Z7191,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3976,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R Z5119 u78 78),Z986,Z986⟩,⟨Z1859,(R Z6172 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R Z7833 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z285,Z4312,Z285,Z285⟩,⟨(R Z1143 u94 94),(R Z5301 u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2072 u56 56),(R Z6719 u24 24),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2986⟩,⟨⟨(R u65 Z440 65),(R Z4749 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1313 30),(R Z5557 u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 Z2305 45),Z6942,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3322⟩,⟨⟨(R Z693 u16 16),Z4923,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5816 u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2513 113),(R (R Z7312 u16 16) u31 31),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1026 92),(R Z5143 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1930 109),(R Z6276 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2772 120)⟩,⟨⟨Z320,Z4472,Z320,Z320⟩,⟨Z1178,Z5366,Z1178,Z1178⟩,⟨Z2206,(R Z6777 u16 16),Z2206,Z2206⟩,(R u107 Z3033 107)⟩,⟨⟨Z499,Z4792,Z499,Z499⟩,⟨Z1353,(R Z5606 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z7022 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩,⟨⟨Z776,Z5024,Z776,Z776⟩,⟨(R u30 Z1536 30),Z5856,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u113 Z2549 113),(R Z7378 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R Z5072 u78 78),Z904,Z904⟩,⟨Z1731,Z6036,Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R Z7475 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z188,(R Z4160 u78 78),Z188,Z188⟩,⟨Z1088,(R Z5182 u78 78),Z1088,Z1088⟩,⟨(R Z1992 u104 104),Z6438,(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2839⟩,⟨⟨Z352,(R Z4616 u126 126),Z352,Z352⟩,⟨Z1230,(R Z5441 u126 126),Z1230,Z1230⟩,⟨(R u107 Z2238 107),Z6864,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),Z4877,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1443 92),(R Z5691 u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7112 u24 24) u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z5101 u78 78),Z934,Z934⟩,⟨(R u107 Z1815 107),Z6092,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2666 120),Z7613,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4206,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1115 30),(R Z5233 u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2047 u104 104),(R Z6612 u31 31),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2942⟩,⟨⟨Z390,(R Z4704 u126 126),Z390,Z390⟩,⟨Z1286,(R Z5497 u126 126),Z1286,Z1286⟩,⟨(R u107 Z2270 107),Z6912,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u92 Z611 92),(R Z4905 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u30 Z1473 30),(R Z5750 u126 126),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u49 Z2490 49),Z7246,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z5124 u78 78),Z993,Z993⟩,⟨Z1883,Z6218,Z1883,Z1883⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z295 u78 78),(R Z4364 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R Z5310 u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6736 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2993 u126 126)⟩,⟨⟨Z459,(R Z4757 u78 78),Z459,Z459⟩,⟨(R u30 Z1325 30),Z5571,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2311 45),(R Z6965 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3337⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4950 u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1522 30) 32),(R Z5830 u126 126),(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨(R u113 Z2519 113),(R Z7325 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨(R u92 Z1030 92),(R Z5159 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1955,Z6298,Z1955,Z1955⟩,Z2787⟩,⟨⟨Z333,Z4494,Z333,Z333⟩,⟨Z1183,Z5384,Z1183,Z1183⟩,⟨(R u43 Z2218 43),Z6789,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z507 u78 78),Z4799,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1382 u28 28) u31 31),(R Z5630 u126 126),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u109 Z2328 109),Z7029,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3433⟩,⟨⟨Z821,Z5042,Z821,Z821⟩,⟨Z1611,(R Z5866 u126 126),Z1611,Z1611⟩,⟨(R u113 Z2553 113),(R Z7388 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z5079 u78 78),Z920,Z920⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7501 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,(R Z4170 u78 78),Z192,Z192⟩,⟨Z1093,(R (R Z5190 u78 78) u126 126),Z1093,Z1093⟩,⟨Z1996,(R Z6466 u24 24),Z1996,Z1996⟩,(R u120 Z2879 120)⟩,⟨⟨Z360,(R Z4644 u126 126),Z360,Z360⟩,⟨(R u120 Z1237 120),(R Z5452 u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2242,(R Z6871 u104 104),Z2242,Z2242⟩,(R u64 Z3169 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4886,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),Z5701,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7152 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z957,(R Z5108 u78 78),Z957,Z957⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2673 120),(R (R Z7660 u24 24) u31 31),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z260,Z4224,Z260,Z260⟩,⟨Z1127,(R Z5245 u126 126),Z1127,Z1127⟩,⟨Z2053,Z6638,Z2053,Z2053⟩,Z2962⟩,⟨⟨(R Z401 u104 104),(R Z4723 u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1299,Z5502,Z1299,Z1299⟩,⟨(R u107 Z2274 107),(R (R Z6920 u16 16) u24 24),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u45 Z627 45),(R Z4912 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1505,(R Z5794 u126 126),Z1505,Z1505⟩,⟨(R u49 Z2505 49),(R (R Z7295 u16 16) u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z5133 u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1887,(R Z6240 u16 16),Z1887,Z1887⟩,Z2734⟩,⟨⟨(R Z299 u78 78),Z4392,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,(R Z5338 u126 126),Z1164,Z1164⟩,⟨Z2176,(R Z6764 u16 16),Z2176,Z2176⟩,(R Z2998 u126 126)⟩,⟨⟨Z472,(R Z4765 u78 78),Z472,Z472⟩,⟨(R u92 Z1336 92),(R Z5579 u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2315 109),(R (R Z6976 u24 24) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩,⟨⟨Z753,Z4965,Z753,Z753⟩,⟨(R u30 Z1528 30),Z5840,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u49 Z2524 49),(R Z7330 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z4120,Z160,Z160⟩,⟨(R u92 Z1035 92),(R Z5164 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1964,Z6350,Z1964,Z1964⟩,(R u120 Z2815 120)⟩,⟨⟨Z340,Z4520,Z340,Z340⟩,⟨Z1188,(R Z5406 u126 126),Z1188,Z1188⟩,⟨(R u43 Z2225 43),Z6811,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3053 64)⟩,⟨⟨(R Z511 u78 78),Z4820,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),(R Z5641 u126 126),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2332 45),(R Z7053 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3439⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5049 u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1616,Z5953,Z1616,Z1616⟩,⟨(R u113 Z2557 113),(R Z7417 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5059 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u96 96),(R Z5984 u24 24),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2579 49),(R Z7429 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z173,(R Z4138 u78 78),Z173,Z173⟩,⟨Z1065,(R Z5171 u78 78),Z1065,Z1065⟩,⟨Z1979,(R Z6404 u24 24),Z1979,Z1979⟩,(R u120 Z2820 120)⟩,⟨⟨Z345,(R Z4548 u126 126),Z345,Z345⟩,⟨Z1194,Z5424,Z1194,Z1194⟩,⟨(R u107 Z2230 107),(R (R Z6823 u24 24) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u107 Z542 107),Z4843,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1392 92),Z5651,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2337 45),(R Z7065 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5088 u78 78),Z926,Z926⟩,⟨Z1778,(R Z6070 u31 31),Z1778,Z1778⟩,⟨(R Z2651 u56 56),(R Z7510 u24 24),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4182 u78 78) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,(R Z5206 u126 126),Z1102,Z1102⟩,⟨Z2021,(R Z6480 u24 24),Z2021,Z2021⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4688 u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨(R u43 Z2247 43),Z6886,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3213 64)⟩,⟨⟨(R u92 Z597 92),Z4893,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5730 u126 126),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R Z2457 u16 16),(R Z7177 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5115 u78 78),Z983,Z983⟩,⟨Z1853,Z6128,Z1853,Z1853⟩,⟨(R u49 Z2693 49),(R Z7798 u31 31),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z272,Z4252,Z272,Z272⟩,⟨Z1137,Z5295,Z1137,Z1137⟩,⟨Z2062,Z6694,Z2062,Z2062⟩,Z2975⟩,⟨⟨Z406,(R Z4732 u126 126),Z406,Z406⟩,⟨Z1306,(R Z5530 u126 126),Z1306,Z1306⟩,⟨Z2294,(R Z6934 u24 24),Z2294,Z2294⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u109 Z663 109),(R Z4918 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1514 u94 94),(R Z5809 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7304 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,(R Z5140 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1918 109),(R (R Z6264 u16 16) u31 31),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2760 u56 56)⟩,⟨⟨Z308,(R Z4462 u126 126),Z308,Z308⟩,⟨Z1175,Z5351,Z1175,Z1175⟩,⟨Z2203,(R Z6772 u16 16),Z2203,Z2203⟩,(R u43 Z3018 43)⟩,⟨⟨Z484,(R Z4782 u126 126),Z484,Z484⟩,⟨(R u92 Z1347 92),Z5600,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2321 109),(R Z7011 u31 31),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3394⟩,⟨⟨Z773,(R Z5000 u126 126),Z773,Z773⟩,⟨(R u32 (R u30 Z1533 30) 32),(R Z5852 u126 126),(R u32 (R u30 Z1533 30) 32),(R u32 (R u30 Z1533 30) 32)⟩,⟨(R u49 Z2530 49),(R (R Z7340 u16 16) u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6016,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7464 u31 31),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,(R Z4148 u78 78),Z182,Z182⟩,⟨Z1076,(R Z5177 u78 78),Z1076,Z1076⟩,⟨Z1989,(R Z6426 u104 104),Z1989,Z1989⟩,Z2828⟩,⟨⟨Z349,Z4600,Z349,Z349⟩,⟨Z1198,Z5437,Z1198,Z1198⟩,⟨(R u107 Z2235 107),(R (R Z6857 u31 31) u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z551 107),Z4868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R Z7087 u31 31),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨Z931,(R Z5097 u78 78),Z931,Z931⟩,⟨Z1782,Z6084,Z1782,Z1782⟩,⟨(R u120 Z2661 120),(R Z7573 u24 24),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4188 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1112 30),Z5221,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2043 u104 104),Z6506,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z384,(R Z4701 u126 126),Z384,Z384⟩,⟨Z1279,Z5489,Z1279,Z1279⟩,⟨(R u43 Z2251 43),Z6897,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u92 Z605 92),(R Z4901 u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1466,Z5744,Z1466,Z1466⟩,⟨(R Z2484 u128 128),Z7200,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R Z5120 u78 78),Z988,Z988⟩,⟨Z1862,Z6182,Z1862,Z1862⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,Z4318,Z286,Z286⟩,⟨Z1144,Z5304,Z1144,Z1144⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6724,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2987⟩,⟨⟨(R u65 Z446 65),(R Z4752 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1314 30),(R Z5564 u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2306 45),Z6954,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨Z724,Z4930,Z724,Z724⟩,⟨Z1518,(R Z5821 u126 126),Z1518,Z1518⟩,⟨(R u113 Z2515 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R Z5145 u78 78),Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z6280 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2773 120)⟩,⟨⟨Z328,Z4480,Z328,Z328⟩,⟨Z1179,Z5368,Z1179,Z1179⟩,⟨(R u43 Z2212 43),Z6780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z501,Z4793,Z501,Z501⟩,⟨(R Z1358 u94 94),(R Z5623 u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2325 109),(R Z7023 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨Z808,(R Z5027 u126 126),Z808,Z808⟩,⟨(R u30 Z1544 30),(R Z5860 u126 126),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u113 Z2550 113),(R Z7379 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R Z5073 u78 78),Z905,Z905⟩,⟨Z1742,(R Z6040 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2613 113),Z7479,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,(R Z4164 u78 78),Z189,Z189⟩,⟨Z1089,(R Z5184 u78 78),Z1089,Z1089⟩,⟨(R Z1993 u104 104),Z6442,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u120 Z2867 120)⟩,⟨⟨Z353,Z4620,Z353,Z353⟩,⟨(R u120 Z1231 120),Z5442,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z2239 107),Z6865,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z558 107),(R Z4881 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1447 92),(R Z5696 u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7146 u31 31) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R Z5102 u78 78),Z936,Z936⟩,⟨(R u107 Z1818 107),Z6094,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2667 120),(R Z7619 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,Z5234,Z1122,Z1122⟩,⟨Z2048,(R Z6616 u31 31),Z2048,Z2048⟩,Z2946⟩,⟨⟨Z391,Z4708,Z391,Z391⟩,⟨Z1287,Z5498,Z1287,Z1287⟩,⟨(R u107 Z2271 107),(R Z6917 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3263⟩,⟨⟨Z613,(R Z4906 u78 78),Z613,Z613⟩,⟨(R u30 Z1475 30),Z5751,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u49 Z2491 49),(R (R Z7266 u31 31) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3555⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,⟨Z999,(R (R Z5125 u78 78) u126 126),Z999,Z999⟩,⟨(R Z1884 u104 104),Z6220,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2725 113)⟩,⟨⟨Z296,Z4376,Z296,Z296⟩,⟨Z1148,Z5311,Z1148,Z1148⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6742 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2994 u126 126)⟩,⟨⟨Z463,(R Z4759 u78 78),Z463,Z463⟩,⟨(R u30 Z1326 30),Z5574,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2312 45),Z6966,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4953,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1523 30) 32),(R Z5835 u126 126),(R u32 (R u30 Z1523 30) 32),(R u32 (R u30 Z1523 30) 32)⟩,⟨(R u113 Z2521 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3652⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨Z1031,(R Z5160 u78 78),Z1031,Z1031⟩,⟨Z1956,(R Z6304 u24 24),Z1956,Z1956⟩,Z2801⟩,⟨⟨Z334,(R Z4506 u126 126),Z334,Z334⟩,⟨Z1184,(R Z5395 u126 126),Z1184,Z1184⟩,⟨(R u43 Z2222 43),(R Z6794 u24 24),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z508 u78 78),Z4806,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1383 u28 28) u31 31),Z5631,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨Z2329,Z7032,Z2329,Z2329⟩,Z3434⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z5044,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1612,Z5867,Z1612,Z1612⟩,⟨(R u113 Z2554 113),(R Z7399 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z5083 u78 78),Z921,Z921⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,⟨Z2626,(R (R Z7504 u24 24) u31 31),Z2626,Z2626⟩⟩,⟨⟨Z193,(R Z4172 u78 78),Z193,Z193⟩,⟨Z1094,(R Z5191 u78 78),Z1094,Z1094⟩,⟨Z2006,(R Z6468 u24 24),Z2006,Z2006⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z366,Z4648,Z366,Z366⟩,⟨(R u120 Z1240 120),Z5453,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2243 43),(R Z6872 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u30 Z3171 30) 64)⟩,⟨⟨(R Z587 u16 16),(R Z4887 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1454 92),(R Z5705 u126 126),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7159 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,(R Z5110 u78 78),Z959,Z959⟩,⟨Z1833,Z6112,Z1833,Z1833⟩,⟨Z2678,(R (R (R Z7661 u24 24) u31 31) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z262,Z4232,Z262,Z262⟩,⟨Z1128,(R Z5256 u126 126),Z1128,Z1128⟩,⟨Z2054,Z6640,Z2054,Z2054⟩,Z2965⟩,⟨⟨(R Z402 u104 104),(R Z4724 u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1301,(R Z5506 u126 126),Z1301,Z1301⟩,⟨(R u107 Z2275 107),(R Z6925 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u45 Z634 45),(R Z4913 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,Z5795,Z1506,Z1506⟩,⟨(R u113 Z2506 113),(R Z7296 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4042 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R Z5135 u78 78),Z1016,Z1016⟩,⟨(R Z1888 u104 104),(R Z6242 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2754⟩,⟨⟨Z300,(R Z4416 u126 126),Z300,Z300⟩,⟨Z1167,Z5341,Z1167,Z1167⟩,⟨Z2177,(R Z6765 u16 16),Z2177,Z2177⟩,Z2999⟩,⟨⟨Z475,(R (R Z4766 u78 78) u126 126),Z475,Z475⟩,⟨(R u92 Z1337 92),Z5580,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2316 109),(R Z6977 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3378⟩,⟨⟨Z756,Z4972,Z756,Z756⟩,⟨(R u30 Z1529 30),(R Z5841 u126 126),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2526 49),(R (R (R Z7335 u16 16) u24 24) u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3660⟩⟩,⟨⟨⟨Z161,(R Z4124 u78 78),Z161,Z161⟩,⟨Z1038,(R Z5165 u78 78),Z1038,Z1038⟩,⟨Z1965,(R Z6356 u24 24),Z1965,Z1965⟩,(R u120 Z2816 120)⟩,⟨⟨Z341,Z4524,Z341,Z341⟩,⟨Z1189,(R Z5410 u126 126),Z1189,Z1189⟩,⟨(R u107 Z2226 107),(R Z6812 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3063 64)⟩,⟨⟨Z512,Z4823,Z512,Z512⟩,⟨(R u92 Z1388 92),Z5644,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2333 45),(R Z7054 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨(R Z828 u96 96),Z5050,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1617,Z5956,Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z7418,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1622 u96 96),(R Z6000 u31 31),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2588 49),(R Z7430 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z174,(R Z4142 u78 78),Z174,Z174⟩,⟨Z1067,(R Z5172 u78 78),Z1067,Z1067⟩,⟨Z1986,Z6406,Z1986,Z1986⟩,(R u120 Z2821 120)⟩,⟨⟨Z346,Z4552,Z346,Z346⟩,⟨Z1195,(R Z5429 u126 126),Z1195,Z1195⟩,⟨(R u107 Z2232 107),(R Z6824 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z545 107),(R Z4847 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1393 92),(R Z5652 u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2338 45),(R Z7074 u31 31),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z5089 u78 78),Z927,Z927⟩,⟨Z1779,(R Z6072 u31 31),Z1779,Z1779⟩,⟨Z2652,(R Z7552 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4183 u78 78) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1103 30),Z5217,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2022,(R Z6484 u24 24),Z2022,Z2022⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨Z1255,Z5476,Z1255,Z1255⟩,⟨(R u43 Z2248 43),(R Z6889 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u92 Z599 92),Z4895,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z5736 u126 126),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨Z2474,(R (R Z7180 u16 16) u31 31),Z2474,Z2474⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R Z5116 u78 78),Z984,Z984⟩,⟨Z1856,(R Z6140 u31 31),Z1856,Z1856⟩,⟨(R u49 Z2694 49),(R (R Z7803 u31 31) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z4272,Z276,Z276⟩,⟨Z1140,(R Z5296 u126 126),Z1140,Z1140⟩,⟨Z2064,Z6696,Z2064,Z2064⟩,Z2976⟩,⟨⟨(R u1 Z414 1),(R Z4733 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5535,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z6938 u31 31),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨(R u109 Z664 109),(R (R Z4919 u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1515 u94 94),(R Z5814 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2511 113),(R Z7307 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,(R Z5141 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1924 109),(R Z6268 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2763 120)⟩,⟨⟨Z309,(R Z4464 u126 126),Z309,Z309⟩,⟨Z1176,(R Z5361 u126 126),Z1176,Z1176⟩,⟨Z2204,(R (R Z6773 u16 16) u104 104),Z2204,Z2204⟩,(R u107 Z3028 107)⟩,⟨⟨Z488,Z4786,Z488,Z488⟩,⟨(R u92 Z1348 92),Z5603,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2322 109),(R Z7012 u31 31),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩,⟨⟨Z774,(R Z5010 u126 126),Z774,Z774⟩,⟨(R u32 (R u30 Z1534 30) 32),Z5854,(R u32 (R u30 Z1534 30) 32),(R u32 (R u30 Z1534 30) 32)⟩,⟨(R u49 Z2531 49),(R (R Z7341 u16 16) u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5070 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6032,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),Z7469,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,(R Z4156 u78 78),Z185,Z185⟩,⟨Z1077,(R Z5180 u78 78),Z1077,Z1077⟩,⟨(R Z1990 u104 104),Z6430,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2831⟩,⟨⟨Z350,Z4602,Z350,Z350⟩,⟨Z1199,Z5438,Z1199,Z1199⟩,⟨(R u107 Z2236 107),(R Z6858 u31 31),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z554 107),Z4870,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1441 92),(R Z5678 u126 126),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2360 109),(R Z7099 u31 31),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R Z5099 u78 78),Z932,Z932⟩,⟨Z1784,Z6086,Z1784,Z1784⟩,⟨Z2662,(R Z7574 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z4192,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1113 30),Z5224,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2044 u104 104),Z6518,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u113 Z2930 113)⟩,⟨⟨Z385,(R Z4702 u126 126),Z385,Z385⟩,⟨Z1281,(R Z5492 u126 126),Z1281,Z1281⟩,⟨(R u43 Z2252 43),(R Z6901 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u92 Z608 92),Z4902,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u30 Z1471 30),(R Z5745 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7203 u24 24),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z5121 u78 78),Z989,Z989⟩,⟨Z1863,(R Z6186 u24 24),Z1863,Z1863⟩,(R u113 Z2718 113)⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨(R Z1145 u94 94),(R Z5305 u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6725 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2988⟩,⟨⟨(R u65 Z449 65),(R Z4754 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,Z5569,Z1317,Z1317⟩,⟨(R u45 Z2309 45),(R Z6959 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3326⟩,⟨⟨(R Z746 u16 16),(R Z4935 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 (R u30 Z1520 30) 32),(R Z5826 u126 126),(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u113 Z2516 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1028,(R (R Z5146 u78 78) u126 126),Z1028,Z1028⟩,⟨Z1939,(R Z6284 u16 16),Z1939,Z1939⟩,(R u120 Z2776 120)⟩,⟨⟨Z330,Z4484,Z330,Z330⟩,⟨Z1180,(R Z5371 u126 126),Z1180,Z1180⟩,⟨(R u43 Z2214 43),(R Z6781 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z505,Z4794,Z505,Z505⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z7027,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3418⟩,⟨⟨Z810,(R Z5034 u126 126),Z810,Z810⟩,⟨Z1609,Z5861,Z1609,Z1609⟩,⟨(R u113 Z2551 113),(R (R Z7383 u16 16) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R Z5075 u78 78),Z906,Z906⟩,⟨Z1749,Z6044,Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z7484,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,(R Z4166 u78 78),Z190,Z190⟩,⟨Z1090,(R (R Z5185 u78 78) u126 126),Z1090,Z1090⟩,⟨Z1994,(R Z6452 u24 24),Z1994,Z1994⟩,(R u120 Z2870 120)⟩,⟨⟨Z354,Z4624,Z354,Z354⟩,⟨Z1233,Z5449,Z1233,Z1233⟩,⟨(R u107 Z2240 107),(R Z6869 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z559,Z4882,Z559,Z559⟩,⟨(R u92 Z1448 92),Z5699,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7148 u31 31),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R Z5104 u78 78),Z941,Z941⟩,⟨(R u107 Z1819 107),Z6096,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2671 120),Z7623,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z244,Z4212,Z244,Z244⟩,⟨Z1124,Z5236,Z1124,Z1124⟩,⟨Z2050,(R Z6620 u31 31),Z2050,Z2050⟩,Z2949⟩,⟨⟨Z393,(R Z4721 u126 126),Z393,Z393⟩,⟨Z1290,Z5500,Z1290,Z1290⟩,⟨(R u107 Z2272 107),(R Z6918 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u45 Z622 45),(R Z4908 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1503,(R Z5752 u126 126),Z1503,Z1503⟩,⟨(R u49 Z2495 49),(R Z7272 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,⟨Z1005,(R Z5126 u78 78),Z1005,Z1005⟩,⟨(R Z1885 u104 104),Z6226,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z297 u78 78),Z4380,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R Z5312 u126 126),Z1160,Z1160⟩,⟨Z2155,(R Z6748 u16 16),Z2155,Z2155⟩,(R Z2995 u126 126)⟩,⟨⟨Z469,(R Z4761 u78 78),Z469,Z469⟩,⟨Z1327,(R Z5575 u126 126),Z1327,Z1327⟩,⟨(R u109 Z2313 109),Z6967,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨Z751,Z4961,Z751,Z751⟩,⟨(R u30 Z1525 30),Z5836,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2522,(R Z7327 u16 16),Z2522,Z2522⟩,Z3653⟩⟩,⟨⟨⟨Z158,(R Z4114 u126 126),Z158,Z158⟩,⟨(R u92 Z1032 92),(R Z5162 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1959,(R Z6320 u31 31),Z1959,Z1959⟩,Z2804⟩,⟨⟨Z335,(R Z4508 u126 126),Z335,Z335⟩,⟨Z1185,Z5396,Z1185,Z1185⟩,⟨(R u43 Z2223 43),(R Z6800 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z509,(R Z4811 u126 126),Z509,Z509⟩,⟨(R Z1384 u28 28),Z5635,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2330 45),(R Z7037 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3436⟩,⟨⟨(R Z825 u78 78),(R Z5045 u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1613,(R Z5868 u126 126),Z1613,Z1613⟩,⟨(R u113 Z2555 113),(R Z7405 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5085 u78 78),Z922,Z922⟩,⟨Z1768,(R Z6056 u24 24),Z1768,Z1768⟩,⟨Z2628,(R (R Z7506 u24 24) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z194,(R Z4178 u78 78),Z194,Z194⟩,⟨Z1095,(R (R Z5192 u78 78) u126 126),Z1095,Z1095⟩,⟨Z2017,(R (R Z6472 u24 24) u104 104),Z2017,Z2017⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4666 u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u120 Z1243 120),Z5459,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u30 Z3173 30) 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4889,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1455 92),Z5706,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R Z5112 u78 78),Z960,Z960⟩,⟨Z1837,Z6116,Z1837,Z1837⟩,⟨Z2681,(R (R Z7663 u24 24) u31 31),Z2681,Z2681⟩⟩,⟨⟨Z263,Z4234,Z263,Z263⟩,⟨Z1131,(R Z5266 u126 126),Z1131,Z1131⟩,⟨Z2056,Z6646,Z2056,Z2056⟩,Z2968⟩,⟨⟨(R Z403 u104 104),(R Z4729 u126 126),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1302,Z5507,Z1302,Z1302⟩,⟨(R u107 Z2276 107),(R Z6927 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u109 Z657 109),(R Z4914 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R Z5800 u126 126),Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R (R Z7301 u16 16) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4044 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,(R (R Z5136 u78 78) u126 126),Z1018,Z1018⟩,⟨(R Z1889 u104 104),(R Z6244 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R Z2756 u56 56)⟩,⟨⟨Z303,Z4420,Z303,Z303⟩,⟨(R (R Z1170 u24 24) u31 31),Z5344,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2178,(R Z6766 u16 16),Z2178,Z2178⟩,(R u43 Z3005 43)⟩,⟨⟨Z478,(R Z4767 u78 78),Z478,Z478⟩,⟨Z1341,(R Z5584 u126 126),Z1341,Z1341⟩,⟨(R u109 Z2317 109),(R Z6978 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3380⟩,⟨⟨Z758,(R Z4977 u126 126),Z758,Z758⟩,⟨(R u32 (R u30 Z1530 30) 32),Z5844,(R u32 (R u30 Z1530 30) 32),(R u32 (R u30 Z1530 30) 32)⟩,⟨(R u49 Z2527 49),(R (R Z7336 u16 16) u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩⟩,⟨⟨⟨Z162,(R Z4130 u78 78),Z162,Z162⟩,⟨Z1042,(R Z5166 u78 78),Z1042,Z1042⟩,⟨Z1967,(R Z6372 u31 31),Z1967,Z1967⟩,(R u120 Z2817 120)⟩,⟨⟨Z342,Z4532,Z342,Z342⟩,⟨Z1190,Z5411,Z1190,Z1190⟩,⟨(R u107 Z2227 107),Z6813,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u43 Z519 43),(R Z4824 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1389 92),(R Z5645 u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2334 45),(R (R Z7056 u16 16) u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3454⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5054 u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1618,Z5960,Z1618,Z1618⟩,⟨Z2574,Z7419,Z2574,Z2574⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25757 ok25757)
