import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s29859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 7600959361861928157208) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 116560715481146) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 7674647250169005228040) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3244331) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1378133375436873746) (lf 9297978755151535980574) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781650092566125297806) (lf 9298059833138968330294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 8560118002699601379364) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408787) (lf 3408225) (lf 14295408787) (lf 14295408787)) (node (lf 9150449853405433495704) (lf 7527172394363048755240) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 581655) (lf 8855365002464456196160) (lf 581655) (lf 581655)) (lf 1990771)) (node (node (lf 86441664369572064459407374) (lf 92369177608216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 113261912113206) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 1004417075240370184) (lf 8389369933) (lf 8389369933)) (lf 141303956054201))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 128654404575370) (lf 8265096191712208519192) (lf 128654404575370) (lf 128654404575370)) (node (lf 5302231115) (lf 116561655005256) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8781587002582412951560) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3359035) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 7822320294045380313118) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 7379562422871689527354) (lf 7583965261) (lf 7583965261)) (node (lf 130307497500845) (lf 1153051258388316202) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 3178861) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 9372062974519473537064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 9298077857433082495048) (lf 6510288981) (lf 6510288981)) (lf 13724918087124272316500)) (node (node (lf 10773348923201055662084) (lf 102264782405656) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 141300197744825) (lf 139650460008506) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 1062965521542905892) (lf 1827023) (lf 1827023)) (lf 16980599019))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 8264898036627138740254) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 136353267253326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 7010528436916257636364) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301854223) (lf 3227973) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925158) (lf 9372080983420424912926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823360118984) (lf 9298077849736501100602) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 1153029269363392572) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416393353) (lf 3424633) (lf 12416393353) (lf 12416393353)) (node (lf 12953559227) (lf 138550008840236) (lf 12953559227) (lf 12953559227)) (node (lf 15101272217) (lf 8855365009061525962828) (lf 15101272217) (lf 15101272217)) (lf 8121147507)) (node (node (lf 10847144912192706764806) (lf 113259898847256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125908377215173) (lf 116562057658446) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 140752455139384) (lf 942183) (lf 942183)) (lf 139105067245805))) (node (node (node (lf 1122313) (lf 3408159) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 102265185058846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 139654620758136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7181262891) (lf 6936741461720796839950) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023080049508360) (lf 3359055) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11511308769138242404392) (lf 109962437656616) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704738771141) (lf 9372026955618059157562) (lf 134704738771141) (lf 134704738771141)) (lf 132507192107241)) (node (node (lf 1269901) (lf 3539327) (lf 1269901) (lf 1269901)) (node (lf 69823350956063) (lf 9371900847131911159852) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 9150593983432754987092) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 31338833174537) (lf 7379535382582227583000) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 139654889193596) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 6051171642093026263048) (lf 7315693637) (lf 7315693637)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1161938600137375748) (lf 141304224751809) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1044936279962468516) (lf 9298059816646293913624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614601) (lf 138550948364346) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1153022668803866632) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3260721) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 7527109338470707314718) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 7822347328837284118582) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873101) (lf 1153024869706203172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954846693886673028) (lf 3514795) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399019) (lf 7822338313941447966760) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 8855392024062220468288) (lf 1777863) (lf 1777863)) (lf 16846332147)) (node (node (lf 105014031999119) (lf 7527028270378879615000) (lf 105014031999119) (lf 105014031999119)) (node (lf 1144019871287689374) (lf 136351656640566) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843421) (lf 950362884863918092) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 9150593950447406153752) (lf 3020251173) (lf 3020251173)) (node (lf 13758980235) (lf 138551887888456) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 1153051256106614792) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167751181) (lf 3244349) (lf 5167751181) (lf 5167751181)) (node (lf 93696104730989123407757334) (lf 7600977379558972555294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584096337) (lf 9298023806540972556346) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 9002857885863061717048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13745439023113) (lf 3211631) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 113261241024556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 9298086864632337252424) (lf 6510288969) (lf 6510288969)) (lf 136905641320661)) (node (node (lf 125905692598437) (lf 113259898847256) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559289) (lf 131954281152576) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 950357389318963242) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816699))) (node (node (node (lf 4764852231) (lf 3178773) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 100066161770526) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 131955623329876) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 7674674273965792755724) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113260302033034) (lf 3162439) (lf 113260302033034) (lf 113260302033034)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 9150512904345811009594) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 1153029269497610302) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080595979) (lf 3187075) (lf 2080595979) (lf 2080595979)) (node (lf 16980091067) (lf 7822239236948668891180) (lf 16980091067) (lf 16980091067)) (node (lf 761931) (lf 9298239989218691383372) (lf 761931) (lf 761931)) (lf 8523800691)) (node (node (lf 100066833784966) (lf 136349643374616) (lf 100066833784966) (lf 100066833784966)) (node (lf 1026937276964864197) (lf 139651802185806) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925349) (lf 950373883335802942) (lf 1925349) (lf 1925349)) (lf 139104664527037))) (node (node (node (lf 4899151881) (lf 3522847) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763625100) (lf 113260301500446) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 7600896327959819272246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 8707709957593427836942) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 3539279) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 123156577386536) (lf 136902151184567) (lf 136902151184567)) (node (lf 8117540287063797563540) (lf 7600959383852160712768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192074449)) (node (node (lf 1810581) (lf 6715326495137909162008) (lf 1810581) (lf 1810581)) (node (lf 69823216672799) (lf 1638472) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 9372062998708729348180) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 7046766629) (lf 8855274908481676066840) (lf 7046766629) (lf 7046766629)) (node (lf 15503777927) (lf 112162400469046) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 8559928836122088685576) (lf 6778560549) (lf 6778560549)) (lf 140204310388927)))) (node (node (node (node (lf 1138823) (lf 141303956250817) (lf 1138823) (lf 1138823)) (node (lf 58827831861259) (lf 8855355973274968883224) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107132035209) (lf 113262583201856) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 8707709954294892953608) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3227955) (lf 9597722763) (lf 9597722763)) (node (lf 133053122240658) (lf 9371783745845017919518) (lf 133053122240658) (lf 133053122240658)) (node (lf 5436465225) (lf 9371873831031705026614) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091621) (lf 1153051257985663012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563219) (lf 3228003) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550600218) (lf 9371864816135868874792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 9150666030031676768320) (lf 2023635) (lf 2023635)) (lf 9224480056519836713138)) (node (node (lf 1843359) (lf 9297915701458217795608) (lf 1843359) (lf 1843359)) (node (lf 35738356260921) (lf 109963645616186) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353229) (lf 950360685974847502) (lf 16980353229) (lf 16980353229)) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 9298275989428408090648) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 7674485122781442850828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3244351) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091735) (lf 7822347315643144585246) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 9150485882748046737466) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856929871) (lf 1153035866164822072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 102266124582956) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973286937) (lf 9298113886230101524552) (lf 5973286937) (lf 5973286937)) (lf 136905641205973)) (node (node (lf 1026915284316102788) (lf 136349643374616) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55531042086981) (lf 113263120072776) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 950367284923760682) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3293461) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 113260301500446) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 131956428636256) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 1153024868095590412) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 122893) (lf 3424585) (lf 122893) (lf 122893)) (node (lf 31339772715033) (lf 109962437656616) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990867) (lf 9298113878533520130106) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1153049061109858372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9298059827641410191404) (lf 16980091053) (lf 16980091053)) (node (lf 1007699) (lf 8855392031758801862734) (lf 1007699) (lf 1007699)) (lf 17114800375)) (node (node (lf 126456052375686) (lf 7084369463003828371480) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026937276964839556) (lf 139652204838996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 140752455336016) (lf 1990891) (lf 1990891)) (lf 9445872513899808129212))) (node (node (node (lf 92919001325703) (lf 3309861) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834157) (lf 136350046027806) (lf 7583834157) (lf 7583834157)) (node (lf 131405666967755) (lf 9371783759039157452854) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1153055654555844622) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 139649252048936) (lf 106115288604825) (lf 106115288604825)) (node (lf 729171) (lf 9298059838636526469184) (lf 729171) (lf 729171)) (lf 141303419347153)) (node (node (lf 12684796045) (lf 7526983234382605828120) (lf 12684796045) (lf 12684796045)) (node (lf 106115691405471) (lf 1835104) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 9372063005305799114848) (lf 1663131) (lf 1663131)) (lf 13872496542763149099064)) (node (node (lf 7046766601) (lf 7379562404179991855128) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 131953610063926) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 6936714436824497684488) (lf 15638241445) (lf 15638241445)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 8855364980474223640600) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 138551351017536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 3178809) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930803) (lf 8855301933377975222302) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 9298167919530025418806) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 1153024870108856362) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282175639) (lf 3178857) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 9150593959243499175976) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 7600977402648716738632) (lf 1630359) (lf 1630359)) (lf 68727597867109)) (node (node (lf 123158188507288) (lf 7600833261072361553944) (lf 123158188507288) (lf 123158188507288)) (node (lf 1441187619047702584) (lf 123157785346106) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319)) (lf 8523833451))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 92369580261406) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 139651667968076) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 7010501415318493364236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891447050372) (lf 3522881) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841255) (lf 9150666011339979096094) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 7822338323837052616762) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584176538450182222) (lf 7231979464182001549372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573028832560971784) (lf 3309941) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423205656265465914) (lf 113261241024556) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885013) (lf 9298276015816687157320) (lf 16711885013) (lf 16711885013)) (lf 1117027414004498644)) (node (node (lf 56628540137479) (lf 102264782405656) (lf 56628540137479) (lf 56628540137479)) (node (lf 11953940565911115702276) (lf 113263388508236) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9445746397716005191888) (lf 1071972721200316458) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 14020088513050675216444))) (node (node (node (lf 13355835527) (lf 3473689) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 136350046027806) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 136355548954736) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 1153035863212032012) (lf 7449976939) (lf 7449976939))) (node (node (lf 106505) (lf 3375437) (lf 106505) (lf 106505)) (node (lf 66524816023593) (lf 139649252048936) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632900) (lf 9298167921729048674362) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 1153052360450097232) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550660251) (lf 3408255) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 8265069181109560524844) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 9298239990318203011150) (lf 1007643) (lf 1007643)) (lf 16577880247)) (node (node (lf 57727112241189) (lf 8264961083723387158552) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912860231) (lf 138554572243056) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 6272523563778688778248) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902529118))) (node (node (node (lf 110512261111941) (lf 3227943) (lf 110512261111941) (lf 110512261111941)) (node (lf 925737) (lf 7084369466302363254814) (lf 925737) (lf 925737)) (node (lf 131405532717199) (lf 9150449851752004452406) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930605) (lf 6936741473815424745508) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864792845495894168) (lf 7379535391378320605224) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680007) (lf 9150503900445091135552) (lf 680007) (lf 680007)) (lf 1085498367919587536)) (node (node (lf 10551960965571011592206) (lf 8855148807692109463576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 2080894) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 950352988990685192) (lf 6510321741) (lf 6510321741)) (lf 141303956283577)) (node (node (lf 101716168335497) (lf 8855301930079440338968) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 105565599039546) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1153012773199069192) (lf 16443547845) (lf 16443547845)) (lf 141304359002305))))) (node (node (node (node (node (lf 90119) (lf 141304358904001) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 7822320290746845429784) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 123157785346106) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 6936804508817045258248) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294652502150) (lf 3326251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1378164162030911539) (lf 9371765731446508404766) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8781650092566125265038) (lf 8855355989767643299894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016382146554406048989228) (lf 9002839860469435924516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876933) (lf 3440993) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120665752) (lf 7600959370658021179432) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 974871) (lf 9150512907644345892928) (lf 974871) (lf 974871)) (lf 8255348851)) (node (node (lf 10671579279) (lf 92369177608216) (lf 10671579279) (lf 10671579279)) (node (lf 864796144299327646) (lf 116560447045686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 140751649439752) (lf 15101305045) (lf 15101305045)) (lf 9445854497302812360920))) (node (node (node (lf 4630618117) (lf 3195139) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204810) (lf 9150539907251877609496) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12175328513094859710474) (lf 123158724870216) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 66528037642343) (lf 9002947931467330224136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 9150485867354883948574) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192777) (lf 7600923351756606799930) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 1153035865762168882) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 3195245) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 7822347338732888768584) (lf 5973385289) (lf 5973385289)) (lf 13724936101522781798484)) (node (node (lf 1315106069458231300) (lf 105563317338136) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 17248559295) (lf 109964048269376) (lf 17248559295) (lf 17248559295)) (node (lf 2089183) (lf 140752454975524) (lf 2089183) (lf 2089183)) (lf 16980598971))) (node (node (node (lf 1006706695) (lf 3293453) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 9297915704756752678942) (lf 4094009357) (lf 4094009357)) (node (lf 100344827939107644646129676) (lf 138552290541646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 8707628891700623392780) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86871016292486) (lf 3260741) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 94569274638376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670284) (lf 9371864826031473524794) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735759) (lf 1153035866433257532) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139101174472891) (lf 139649520484396) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711885001) (lf 9298086866831360507980) (lf 16711885001) (lf 16711885001)) (lf 8523817079)) (node (node (lf 100616656707719) (lf 116558433779736) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 123159127523406) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 1004407183125233724) (lf 942187) (lf 942187)) (lf 139105067245757))) (node (node (node (lf 1677795335) (lf 3440927) (lf 1677795335) (lf 1677795335)) (node (lf 1062944631225090188) (lf 105563719991326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 139654889193596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 7674674275065304383502) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3408207) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 112161460944936) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134704738771093) (lf 9372062984415078187066) (lf 134704738771093) (lf 134704738771093)) (lf 141303419363565)) (node (node (lf 1548443) (lf 6198817661073102192664) (lf 1548443) (lf 1548443)) (node (lf 34638576148511) (lf 1490998) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 9298239993616737894484) (lf 1810587) (lf 1810587)) (lf 66528440295481)) (node (node (lf 57727112241161) (lf 7527109335172172431384) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 6124958618387998687240) (lf 7315693605) (lf 7315693605)) (lf 141304358985975)))) (node (node (node (node (lf 1106053) (lf 141304224686305) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 9371846792941266337816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 139650460008506) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 7231970428395444469768) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3326257) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 7822257243650597011486) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 8855364996966898057270) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873069) (lf 8707718976887310499876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 8265060171711282511912) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 9150539929242110165056) (lf 2023641) (lf 2023641)) (lf 16443662515)) (node (node (lf 8191210140077751713934) (lf 7822176175558769311768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287656606) (lf 138550679928886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 140751649472524) (lf 14832804045) (lf 14832804045)) (lf 9445854497302006923448))) (node (node (node (lf 9463472261) (lf 3260675) (lf 9463472261) (lf 9463472261)) (node (lf 4094009387) (lf 9298167903037351002136) (lf 4094009387) (lf 4094009387)) (node (lf 15772278987) (lf 139651399532616) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 1153055654153191432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270128132100) (lf 3277117) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091763) (lf 9150503881753393463326) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 9371810782835944980538) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368015970476) (lf 1153024871048380472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 9371873840927309676616) (lf 8120967257) (lf 8120967257)) (lf 139104664576213)) (node (node (lf 125905424130181) (lf 116558433779736) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 136352327729216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 950360687853895722) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846315707))) (node (node (node (lf 2617434119) (lf 3195157) (lf 2617434119) (lf 2617434119)) (node (lf 59927477723173) (lf 102265185058846) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713566560397) (lf 136353669906516) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1153022669072302092) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113260302033030) (lf 3342663) (lf 113260302033030) (lf 113260302033030)) (node (lf 1515577) (lf 1376296) (lf 1515577) (lf 1515577)) (node (lf 942163) (lf 9298086856935755857978) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 1153035866567475262) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3959676955) (lf 3219847) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 7600959372857044434988) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 9372026965513663807564) (lf 1007709) (lf 1007709)) (lf 8523800679)) (node (node (lf 126456052383911) (lf 138548666662936) (lf 126456052383911) (lf 126456052383911)) (node (lf 954875284611965060) (lf 123159530176596) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990885) (lf 1004417078864248894) (lf 1990885) (lf 1990885)) (lf 9445872513900345131228))) (node (node (node (lf 4899282953) (lf 3178789) (lf 4899282953) (lf 4899282953)) (node (lf 4362444841) (lf 116558836432926) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644900102929465358) (lf 7822257256844736544822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 7674701296663068655630) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 131952670539816) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002018649834406036) (lf 7822320312737077985344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303419363537)) (node (node (lf 1548429) (lf 6862900447727854010392) (lf 1548429) (lf 1548429)) (node (lf 11732417495893935570974) (lf 1671244) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056403) (lf 9372081013107238862932) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 31338833158153) (lf 9150422813661565763608) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035941177416278150) (lf 113261912113206) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906709733) (lf 1152999579059339272) (lf 15906709733) (lf 15906709733)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1204359) (lf 1204359)) (node (lf 1342104577746755594) (lf 9150503878454858579992) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 8560262142083443769540) (lf 116561118134336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1153024867827154952) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3359031) (lf 10403029131) (lf 10403029131)) (node (lf 133053390676114) (lf 7379562407478526738462) (lf 133053390676114) (lf 133053390676114)) (node (lf 62128917192783) (lf 8855392018564662329398) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 1153022670817132582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080563207) (lf 3260771) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559987) (lf 8855364989270316662824) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 9298239982621621616704) (lf 1728663) (lf 1728663)) (lf 2007157)) (node (node (lf 1581209) (lf 9371702677753190219800) (lf 1581209) (lf 1581209)) (node (lf 4362592317) (lf 112162668904506) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 1004403881503293454) (lf 1810637) (lf 1810637)) (lf 8389615723))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 9372062965723380514840) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 131955086458956) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 1152999579327774732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11610988677) (lf 3350935) (lf 11610988677) (lf 11610988677)) (node (lf 135802505339063) (lf 9298086841542593069086) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 9298059835337991585850) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 9003074058645175894072) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573011789929414664) (lf 3178869) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311917) (lf 105564659515436) (lf 68723839311917) (lf 68723839311917)) (node (lf 8120901657) (lf 9371900862525073948744) (lf 8120901657) (lf 8120901657)) (lf 139104664461525)) (node (node (lf 125355601207428) (lf 138548666662936) (lf 125355601207428) (lf 125355601207428)) (node (lf 46734412128261) (lf 136352864600136) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 950373881993625642) (lf 15101272273) (lf 15101272273)) (lf 68727329366077))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 116558836432926) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 8707718963693170966540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435940877) (lf 3457353) (lf 5435940877) (lf 5435940877)) (node (lf 66524279136297) (lf 113260972589096) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728659) (lf 9371900854828492554298) (lf 1728659) (lf 1728659)) (node (lf 7584211053) (lf 1153051260133146692) (lf 7584211053) (lf 7584211053))) (node (node (lf 1532059) (lf 3506557) (lf 1532059) (lf 1532059)) (node (lf 1135012671898730668) (lf 9371846803936382615596) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 679963) (lf 9150539936938691559502) (lf 679963) (lf 679963)) (lf 16712130791)) (node (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 133056612319460) (lf 140753863868499) (lf 133056612319460) (lf 133056612319460)) (lf 9335178535360133824700))) (node (node (node (lf 110511187370119) (lf 3326245) (lf 110511187370119) (lf 110511187370119)) (node (lf 925741) (lf 138549069316126) (lf 925741) (lf 925741)) (node (lf 114912858300559) (lf 7600923349557583544374) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 6936804515414115024916) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184553) (lf 6863008542915004121128) (lf 136902151184553) (lf 136902151184553)) (node (lf 729159) (lf 9371846814931498893376) (lf 729159) (lf 729159)) (lf 141303419314385)) (node (node (lf 990895282450497676) (lf 7600770210677578252312) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200686117051) (lf 1966192) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 9372081019704308629600) (lf 2056347) (lf 2056347)) (lf 136905775554745)) (node (node (lf 101716168335525) (lf 7527136356769936703512) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 136351656640566) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1409359877) (lf 9482770504547611443392) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 9150512885654113337368) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 139650862661696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1153029265873731592) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3211577) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 9150449838557864919070) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 9371954895824997842998) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 8707718980185845383210) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546515) (lf 3211625) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 9298167911833444024360) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 7822338331533634011208) (lf 2023575) (lf 2023575)) (lf 68727597867093)) (node (node (lf 1351717) (lf 9371720692151699734552) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 131953878499386) (lf 106115691421881) (lf 106115691421881)) (node (lf 1040479) (lf 950362886474530852) (lf 1040479) (lf 1040479)) (lf 8523833403))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 6862945487022662680606) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 116562057658446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 8707601870102859120652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 9298239963929923944478) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353741) (lf 8265060181606887161914) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 9002866895261339729980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876937) (lf 3252619) (lf 10268876937) (lf 10268876937)) (node (lf 1423205656064114732) (lf 116559775957036) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14564368537) (lf 9372062992111659581512) (lf 14564368537) (lf 14564368537)) (lf 1135041812513980628)) (node (node (lf 1324087979945549830) (lf 105563317338136) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1098994318964588586) (lf 843877) (lf 843877)) (lf 14020088513050138345532))) (node (node (node (lf 11208417415) (lf 3490073) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 138549069316126) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 138554572243056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 1153051256375050252) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435924489) (lf 3391821) (lf 5435924489) (lf 5435924489)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762089264516544363790356) (lf 9371954898024021098554) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 1153055658985029712) (lf 7584194641) (lf 7584194641))) (node (node (lf 12550627475) (lf 3441023) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 9150512896649229615148) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 9372026966613175435342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783975)) (node (node (lf 3825541159) (lf 9297978751853001097240) (lf 3825541159) (lf 3825541159)) (node (lf 5302181895) (lf 139654083887216) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 6936606350433440595976) (lf 7047258181) (lf 7047258181)) (lf 14093884496544902398014))) (node (node (node (lf 110512261243017) (lf 3326247) (lf 110512261243017) (lf 110512261243017)) (node (lf 925761) (lf 7527091324072197799966) (lf 925761) (lf 925761)) (node (lf 131405532684431) (lf 9298023804341949300790) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 7010528450110397169700) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039678052057092) (lf 3539291) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1116998273120780456) (lf 7527109343968265453608) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 679959) (lf 9298077853035035983936) (lf 679959) (lf 679959)) (lf 1153054011731837136)) (node (node (lf 10551960982613777399830) (lf 9150296712871999160344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 102266795671606) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389402717) (lf 936823494854443016) (lf 8389402717) (lf 8389402717)) (lf 136905641238745)) (node (node (lf 128105521160359) (lf 9298023787849274884120) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 109963645616186) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 6936741458422261956616) (lf 16443547813) (lf 16443547813)) (lf 141304358969585))))) (node (node (node (node (node (lf 155655) (lf 141304224751857) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 8855337958876459368472) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 131953878499386) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 7010591485112017682440) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812294652502148) (lf 3178801) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378164161762451474) (lf 7084387480700872769566) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 8781650092016033906830) (lf 9298077847537477845046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623227781164) (lf 1153022670682914852) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14295441557) (lf 3473761) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 7822320299542938452008) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 9298086860234290741312) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7852679219)) (node (node (lf 12819095703) (lf 6862945483724127797272) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287689398) (lf 123157516910646) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 140752454746120) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812360888))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 128655344099466) (lf 9371900836136794882072) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893214411) (lf 131954818023496) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 1153035862943596552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5167489035) (lf 3178813) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730989123407855638) (lf 9298059819944828796958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223433) (lf 7822284280641524072506) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167116) (lf 7010609525898806263864) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6715326495144419672198) (lf 3244397) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150619963546) (lf 1409068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 8855365006862502707272) (lf 8120901717) (lf 8120901717)) (lf 13724936103172250566740)) (node (node (lf 1315106069726666756) (lf 109961363914776) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953559225) (lf 113262583201856) (lf 12953559225) (lf 12953559225)) (node (lf 1826975) (lf 950352991003951142) (lf 1826975) (lf 1826975)) (lf 17114816755))) (node (node (node (lf 2617319431) (lf 3375377) (lf 2617319431) (lf 2617319431)) (node (lf 7315365933) (lf 9371702681051725103134) (lf 7315365933) (lf 7315365933)) (node (lf 100344827939109294114897932) (lf 139651802185806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 1153014972490792972) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927828394254614662) (lf 3293509) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076626847213796245654) (lf 7084324435803647606824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898670280) (lf 7822347331036307374138) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 1153049060572987452) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 6863008545114027376684) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 8855446073854818779212) (lf 14564270233) (lf 14564270233)) (lf 8121147495)) (node (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 136353267253326) (lf 125908377247941) (lf 125908377247941)) (node (lf 1594336947366314084) (lf 1062965523153518652) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304224719085))) (node (node (node (lf 1677795333) (lf 3473695) (lf 1677795333) (lf 1677795333)) (node (lf 1062952877763674252) (lf 109961766567966) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 7084387493895012302902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 1153022669206519822) (lf 16846266603) (lf 16846266603))) (node (node (lf 1543675923) (lf 3440975) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 113260972589096) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704470204565) (lf 9372080998813587701818) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107217)) (node (node (lf 1220749) (lf 86871619387416) (lf 1220749) (lf 1220749)) (node (lf 69823216705591) (lf 1523770) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 9372026969911710318676) (lf 1827019) (lf 1827019)) (lf 66528306077753)) (node (node (lf 3825541157) (lf 7600896311467144855576) (lf 3825541157) (lf 3825541157)) (node (lf 15503843527) (lf 105565330604086) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549)) (lf 141304358953151)))) (node (node (node (node (lf 1138821) (lf 141304224686273) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 7600977376260437671960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 109964048269376) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 7674692286165279014920) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3162419) (lf 2885804043) (lf 2885804043)) (node (lf 102266796662930) (lf 8264979101420431556638) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436465229) (lf 9150512902146787754038) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639757) (lf 1153029267752779812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080579607) (lf 3162467) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 8855355982071061905448) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 9298113881832055013440) (lf 1777815) (lf 1777815)) (lf 16577880243)) (node (node (lf 1302681) (lf 8855193843688383250456) (lf 1302681) (lf 1302681)) (node (lf 1144019321196298398) (lf 139650191573046) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16980353237) (lf 140752454778892) (lf 16980353237) (lf 16980353237)) (lf 9445854496202495295672))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 9298239960631389061144) (lf 3020251149) (lf 3020251149)) (node (lf 13893197963) (lf 113263388508236) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 6789041407241773760524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11610988683) (lf 3162431) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957911) (lf 9298077834343338311710) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 7600959380553625829434) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007367613317292) (lf 1153025970560024632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759285257) (lf 3375473) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 136350985551916) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288921) (lf 8855392028460266979400) (lf 6510288921) (lf 6510288921)) (lf 139104933028069)) (node (node (lf 94569275629700) (lf 123155503644696) (lf 94569275629700) (lf 94569275629700)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 950362886877184042) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846250171))) (node (node (node (lf 9597689991) (lf 3227925) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 138552693194836) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 7674692288364302270476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927828394254614662) (lf 3375433) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (node (lf 679955) (lf 9371873833230728282170) (lf 679955) (lf 679955)) (node (lf 1144045712696983758) (lf 1153055657777070142) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302683) (lf 3375485) (lf 1302683) (lf 1302683)) (node (lf 139101174472877) (lf 7822320301741961707564) (lf 139101174472877) (lf 139101174472877)) (node (lf 761883) (lf 9298276018015710412876) (lf 761883) (lf 761883)) (lf 8523800631)) (node (node (lf 126455112851590) (lf 139648178307096) (lf 126455112851590) (lf 126455112851590)) (node (lf 1026932878649892996) (lf 131955623329876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925351) (lf 1062972120357503038) (lf 1925351) (lf 1925351)) (lf 9445872513900345131196))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (node (lf 368681) (lf 123155906297886) (lf 368681) (lf 368681)) (node (lf 100949364644900102929432590) (lf 8264979114614571089974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1153025967741452302) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 136350717116456) (lf 136901614297257) (lf 136901614297257)) (node (lf 9002984002601856041108) (lf 8855337980866691924032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419347177)) (node (node (lf 1810573) (lf 7084261376612771282968) (lf 1810573) (lf 1810573)) (node (lf 11732696719620923932726) (lf 1687630) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728667) (lf 9298240000213807661152) (lf 1728667) (lf 1728667)) (lf 113643491687329514818043960)) (node (node (lf 3825541129) (lf 9297996766251510611992) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 116560447045686) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 7674512142180183867400) (lf 16443580645) (lf 16443580645)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1204363) (lf 9482770506747171700960) (lf 1204363) (lf 1204363)) (node (lf 1342130966965354539) (lf 9298077831044803428376) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7969930299079227113608) (lf 131954281152576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 7674701293364533772296) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3424567) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322962) (lf 7527136360068471586846) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510223439) (lf 9298113876334496874550) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823917) (lf 1153029267886997542) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 3309923) (lf 3691241495) (lf 3691241495)) (node (lf 103916399583387) (lf 9150512894450206359592) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 9372026958916594040896) (lf 1827015) (lf 1827015)) (lf 68727597867123)) (node (node (lf 1843353) (lf 94568200896536) (lf 1843353) (lf 1843353)) (node (lf 4362592313) (lf 113262180548666) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 140752454795278) (lf 2072797) (lf 2072797)) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 9372080980121890029592) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 6272631652368769122316) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472325) (lf 3375425) (lf 13758472325) (lf 13758472325)) (node (lf 101717107859607) (lf 9150539910550412492830) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353743) (lf 9371846811632964010042) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573222) (lf 1153051259327840312) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573028832560988180) (lf 3228021) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1423172670715281452) (lf 109962706092076) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272277) (lf 8855446071655795523656) (lf 15101272277) (lf 15101272277)) (lf 1135043461982863588)) (node (node (lf 125355869642884) (lf 139648178307096) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940561512800755716) (lf 138551887888456) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17248821465) (lf 1044951123436044330) (lf 17248821465) (lf 17248821465)) (lf 14020088513050675347548))) (node (node (node (lf 10134610055) (lf 3408153) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 123155906297886) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 138553498501216) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 1153025967607234572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 122889) (lf 3539273) (lf 122889) (lf 122889)) (node (lf 66524279136281) (lf 123156577386536) (lf 66524279136281) (lf 66524279136281)) (node (lf 1744981) (lf 8855446063959214129210) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 1153049061915164752) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671579283) (lf 3359103) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9298113889528636407886) (lf 1007691) (lf 1007691)) (lf 16712130743)) (node (node (lf 31338833174565) (lf 7527091320773662916632) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 136354475212896) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 140753864646772) (lf 1876069) (lf 1876069)) (lf 9445872510601273245884))) (node (node (node (lf 92919001325701) (lf 3162407) (lf 92919001325701) (lf 92919001325701)) (node (lf 532521) (lf 139648580960286) (lf 532521) (lf 532521)) (node (lf 114912858267791) (lf 7822284278442500816950) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478797) (lf 7010609506107596963860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46730922074117) (lf 3424599) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184537) (lf 9297978760649094119464) (lf 136902151184537) (lf 136902151184537)) (node (lf 974937) (lf 7600977398250670227520) (lf 974937) (lf 974937)) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 2031736) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 9298276037806919712880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956300009)) (node (node (lf 92919941079177) (lf 7600923333064909127704) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 138550679928886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153011673687425032) (lf 15906676933) (lf 15906676933)) (lf 141304359002361)))) (node (node (node (node (lf 2483101701) (lf 9482761497348356702400) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508746) (lf 9298086838244058185752) (lf 102266125508746) (lf 102266125508746)) (node (lf 8560262142083443753096) (lf 112163608428616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3227961) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930791) (lf 9298023791147809767454) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 9372062982216054931510) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 1153025969620500522) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 3228009) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610987) (lf 9150666016837537234984) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306045013)) (node (node (lf 1315075283132653572) (lf 1245208) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12953575613) (lf 136351925076026) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 1004406082002976804) (lf 778271) (lf 778271)) (lf 17114833147))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 7379454321087469649950) (lf 4094009381) (lf 4094009381)) (node (lf 100344237589254090412032012) (lf 123159127523406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 1153011673955860492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080497675) (lf 3178821) (lf 2080497675) (lf 2080497675)) (node (lf 105015642742935) (lf 9372026940224896368670) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 8855355991966666555450) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1153025970828460092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 1423205656265465900) (lf 131952938975276) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101272265) (lf 9372081006510169096264) (lf 15101272265) (lf 15101272265)) (lf 1135043461982748884)) (node (node (lf 1324114369164148775) (lf 109961363914776) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125907840344261) (lf 136353133035596) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 140751649718314) (lf 942181) (lf 942181)) (lf 114852565098911132447113276))) (node (node (node (lf 13356032135) (lf 3522841) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 139654083887216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 1153055654421626892) (lf 7315742763) (lf 7315742763))) (node (node (lf 663565) (lf 3457357) (lf 663565) (lf 663565)) (node (lf 66524279021593) (lf 102265856147496) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974726248130400632852) (lf 9150666026733141884986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7584161873)) (node (node (lf 12550627467) (lf 3473791) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 9298086849239174463532) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 9372062995410194464846) (lf 1810643) (lf 1810643)) (lf 17114783927)) (node (node (lf 2751782921) (lf 9371765728147973521432) (lf 2751782921) (lf 2751782921)) (node (lf 12027736546106405347334) (lf 138555109113976) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149)) (lf 14093884496544365527102))) (node (node (node (lf 756688309476966532) (lf 3162411) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155863667114024) (lf 7822239229252087496734) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8781650092566125297862) (lf 9371810780636921724982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792429645) (lf 8707628904894762926116) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1243039678253408260) (lf 3318163) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1116998273120780440) (lf 9371783751342576058408) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778263) (lf 9371864829330008408128) (lf 778263) (lf 778263)) (lf 1153054011731804368)) (node (node (lf 10551960982613777399822) (lf 9297870665461944008728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866551) (lf 105565330604086) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 950373879711924232) (lf 6241820749) (lf 6241820749)) (lf 136905641238713)) (node (node (lf 128104447402121) (lf 9371810764144247308312) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 112162668904506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 7674611221371986198536) (lf 15369543845) (lf 15369543845)) (lf 141304358969569))))) (node (node (node (node (node (lf 155659) (lf 141304224751841) (lf 155659) (lf 155659)) (node (lf 828755251310133384) (lf 9150485864056349065240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 136351925076026) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 7674674271766769500168) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3211569) (lf 1138699) (lf 1138699)) (node (lf 1378164162030886930) (lf 7379535385880762466334) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 8707709969688055742500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 3490145) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399027) (lf 9150485872852442087464) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 9371873836529263165504) (lf 1777875) (lf 1777875)) (lf 16577896691)) (node (node (lf 12819095695) (lf 7084306412609045069848) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588751548574) (lf 131953610063926) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16980386013) (lf 950352989259120652) (lf 16980386013) (lf 16980386013)) (lf 9445854497302812229816))) (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 136352864600136) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1153049057083326472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489029) (lf 3195197) (lf 5167489029) (lf 5167489029)) (node (lf 93696104703966975552176150) (lf 9371846796239801221150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7583965257) (lf 8855301948771138011194) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167084) (lf 7231970454783723536440) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 102266124582956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 9150512912042392404040) (lf 5973385241) (lf 5973385241)) (lf 139104933028083)) (node (node (lf 95119098552453) (lf 112160387203096) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559293) (lf 116561118134336) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 140752454991910) (lf 1843297) (lf 1843297)) (lf 17114816747))) (node (node (node (lf 2617368583) (lf 3522833) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 1294366) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899561) (lf 7010591487311040937996) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113259295359110) (lf 3342661) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 8855211866882985787432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898653896) (lf 8855364999165921312826) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773452495) (lf 1153051259596275772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080595987) (lf 3539321) (lf 2080595987) (lf 2080595987)) (node (lf 139100906021037) (lf 7600878308063751618604) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711884953) (lf 9371954907919625748556) (lf 16711884953) (lf 16711884953)) (lf 8121147447)) (node (node (lf 127005875298439) (lf 131951596797976) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 138552290541646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 140752455172156) (lf 1892581) (lf 1892581)) (lf 141304224719037))) (node (node (node (lf 2751668233) (lf 3490079) (lf 2751668233) (lf 2751668233)) (node (lf 8707709974640019669132) (lf 112160789856286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 7674692289463813898254) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812111379) (lf 3457359) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719513) (lf 116559507521576) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406084) (lf 7527172407557188288576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419363561)) (node (node (lf 1548437) (lf 86871619387416) (lf 1548437) (lf 1548437)) (node (lf 69823216705567) (lf 1572928) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 9298276022413756923988) (lf 2056415) (lf 2056415)) (lf 13872496543863466164312)) (node (node (lf 2751766537) (lf 7822257240352062128152) (lf 2751766537) (lf 2751766537)) (node (lf 13893165191) (lf 109963377180726) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (lf 141304358887615)))) (node (node (node (node (lf 1204357) (lf 141303956250849) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 8265060162915189489688) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 112163071557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3195187) (lf 5033517067) (lf 5033517067)) (node (lf 133053390700723) (lf 8855274911780210950174) (lf 133053390700723) (lf 133053390700723)) (node (lf 53331750412361) (lf 9298086854736732602422) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 1153035864822644772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691192343) (lf 3195235) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 9150503887250951602216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 9371900858127027437632) (lf 1728711) (lf 1728711)) (lf 16846315699)) (node (node (lf 1581215) (lf 9150341748868272947224) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 950352989393338382) (lf 1810645) (lf 1810645)) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 7315234859) (lf 9372026936926361485336) (lf 7315234859) (lf 7315234859)) (node (lf 1053955576194228362) (lf 116561923440716) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 108807751488355205487820840) (lf 6936615359831718608908) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13758472331) (lf 3211583) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091751) (lf 9371864810638310735902) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595533) (lf 7822320309438543102010) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 1153029269094957112) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846101) (lf 3457393) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 100067101294636) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901705) (lf 9150539933640156676168) (lf 8120901705) (lf 8120901705)) (lf 139104933028053)) (node (node (lf 125355869667493) (lf 131951596797976) (lf 125355869667493) (lf 125355869667493)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 950363986388828202) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372081034555501134010))) (node (node (node (lf 10134560903) (lf 3277077) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 112160789856286) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 139652204838996) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 8707709956493916209164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1006739465) (lf 3408201) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 8855392020763685584954) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 1153035866970128452) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 8265042159511796252716) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 9372081008709192351820) (lf 680011) (lf 680011)) (lf 16712130803)) (node (node (lf 1035927981128999046) (lf 6863008534118911098904) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276696404100) (lf 136353669906516) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990887) (lf 140751447679056) (lf 1990887) (lf 1990887)) (lf 9445872513900345000124))) (node (node (node (lf 79791760605869319544422404) (lf 3260709) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 532525) (lf 131951999451166) (lf 532525) (lf 532525)) (node (lf 100949364644899552838074382) (lf 9297996782744185028662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1153035863346249742) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 138549740404776) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 9150485886046581620800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507057856721)) (node (node (lf 1810621) (lf 7379409281792660979736) (lf 1810621) (lf 1810621)) (node (lf 106115691405495) (lf 1736788) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395)) (lf 13872496543862660726840)) (node (node (lf 7046897705) (lf 9371783742546483036184) (lf 7046897705) (lf 7046897705)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 6789140484234552836104) (lf 15638241477) (lf 15638241477)) (lf 9445881521099197104318)))) (node (node (node (node (lf 80273610948740) (lf 9482770506747171569856) (lf 80273610948740) (lf 80273610948740)) (node (lf 1342130966025822218) (lf 7822347312344609701912) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 8560226109437932765320) (lf 136352327729216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1153025967338799112) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3506487) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 7600923336363444011038) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 9371900852629469298742) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091597) (lf 8707709972986590625834) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268893331) (lf 3342691) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 9298086847040151207976) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023623) (lf 9372081002112122585152) (lf 2023623) (lf 2023623)) (lf 68727329415253)) (node (node (lf 1843393) (lf 7379472332187444281368) (lf 1843393) (lf 1843393)) (node (lf 4362575929) (lf 116560715481146) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 950352989795991572) (lf 794719) (lf 794719)) (lf 8523833459))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 92369580261406) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 138552156323916) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 6936714439023520940044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758734477) (lf 3506497) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 9298113863140357341214) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 7600977394952135344186) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995278) (lf 1153055657374416952) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11658900736126696767532) (lf 112161729380396) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564368585) (lf 9298239987019668127816) (lf 14564368585) (lf 14564368585)) (lf 1135043461982863572)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 139651399532616) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821457) (lf 1062965521945559082) (lf 17248821457) (lf 17248821457)) (lf 14020088513050675347516))) (node (node (node (lf 11208351879) (lf 3424537) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 131951999451166) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 139653010145376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1153029266142167052) (lf 1925227) (lf 1925227))) (node (node (lf 663567) (lf 3342667) (lf 663567) (lf 663567)) (node (lf 35737953443865) (lf 138549740404776) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 9150593969139103825978) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1153051260938453072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579275) (lf 3383707) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 7822347323339725979692) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 9371900865823608832078) (lf 614427) (lf 614427)) (lf 17114783987)) (node (node (lf 22542605918217) (lf 7822239225953552613400) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912811079) (lf 139653010145376) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 5239505895649074839560) (lf 7315726437) (lf 7315726437)) (lf 2089087))) (node (node (node (lf 110511187370117) (lf 3211559) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583834153) (lf 6863008537417445982238) (lf 7583834153) (lf 7583834153)) (node (lf 131405666967695) (lf 8855301946572114755638) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 1153012775078117412) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243006692703223812) (lf 3359067) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614182553) (lf 9371765736944066543656) (lf 136901614182553) (lf 136901614182553)) (node (lf 729111) (lf 8855355995265201438784) (lf 729111) (lf 729111)) (lf 1153054011731837160)) (node (node (lf 34636696870927) (lf 8264852997332330070040) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200686117047) (lf 2064508) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 9372081028500401651824) (lf 6510321749) (lf 6510321749)) (lf 141303956283625)) (node (node (lf 128104447402149) (lf 7822284261949826400280) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 139650191573046) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (lf 141304359002353)))) (node (node (node (node (lf 1409392645) (lf 3162371) (lf 1409392645) (lf 1409392645)) (node (lf 128655344107691) (lf 9371873814539030609944) (lf 128655344107691) (lf 128655344107691)) (node (lf 1663051) (lf 113263120072776) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 8707800026287440527368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3277113) (lf 11476885643) (lf 11476885643)) (node (lf 31339772698647) (lf 9371810767442782191646) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 9372080996614564446262) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 1153035865225297962) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3342697) (lf 10671546503) (lf 10671546503)) (node (lf 7010609527555859234970) (lf 9298275998224501112872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 8855355999663247949896) (lf 1777753) (lf 1777753)) (lf 68727329300565)) (node (node (lf 1315106069726691365) (lf 100065759117336) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12953575609) (lf 138550948364346) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 1004407181514620964) (lf 1843423) (lf 1843423)) (lf 16980599027))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 7822176178857304195102) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 131955220676686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 6936741460621285212172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080497671) (lf 3195205) (lf 2080497671) (lf 2080497671)) (node (lf 7010591510958326464662) (lf 9298275992726942973982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 9150503897146556252218) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735783) (lf 8560172059089269456956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 136350985551916) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711950553) (lf 8265069198701746569292) (lf 16711950553) (lf 16711950553)) (lf 2023543)) (node (node (lf 1324114368224616454) (lf 112160387203096) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 112713432342661) (lf 138552156323916) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 140749837066296) (lf 876647) (lf 876647)) (lf 14020088509751603462204))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 100066161770526) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 138555109113976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 6936714440123032567822) (lf 7449960491) (lf 7449960491))) (node (node (lf 663561) (lf 3490125) (lf 663561) (lf 663561)) (node (lf 11511056563710617518104) (lf 105564391079976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 134705007239381) (lf 9298239979323086733370) (lf 134705007239381) (lf 134705007239381)) (lf 13577312605488510992464)) (node (node (lf 1269909) (lf 3506559) (lf 1269909) (lf 1269909)) (node (lf 69823350956087) (lf 9371873825534146887724) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 9372081009808703979598) (lf 1810635) (lf 1810635)) (lf 16577781943)) (node (node (lf 7046766631) (lf 7084387477402337886232) (lf 7046766631) (lf 7046766631)) (node (lf 13893181639) (lf 139654620758136) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1152998479547695112) (lf 7852630117) (lf 7852630117)) (lf 14093884494345342271550))) (node (node (node (lf 900803497552822404) (lf 3195179) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 9150404802561591132190) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 8855337975369133785142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 1153014974101405732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876947) (lf 3375457) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424628641944) (lf 7379562412976084877352) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 974919) (lf 7822347334334842257472) (lf 974919) (lf 974919)) (lf 1153054011597586640)) (node (node (lf 10551960982613777367054) (lf 9371657641756916432920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 112162400469046) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 936823495659749384) (lf 8389369941) (lf 8389369941)) (lf 141303956185305)) (node (node (lf 101716168319113) (lf 7527172385566955733016) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 113262180548666) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 1153014972222357512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p29859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1634277482d8eee388c7d08e0d0eea387c3d985df039e37b47cd81ad036638642f884d7004e2b2470e872308721b6449a8ddd1052094c4928ef71bf91f562b784608f9b1c8c07d883112711e06448893b1101194e0e786531c3a1dfe2f881b28ca71ddc7118fa11c1a387c3d986211bda03e470387771c4635f47cd8aef1c32105c26b8c29189a18b4276878118bd073e7d08e0d0eee388c7cd81b30be217dc70e84171c3e1ecc0e786ff16ee03e47038805101a04f418141cf8eee388c7d08e0d1c3e1ecc36c8c5b184a2bac31681df18b237dc0e788090ca31f342b087d4839f03e47038fa11c1a30541c98e15055e04f417c40f98eee388c07c85e51f36386207cc8bd0eee388c6be8e250efe00f401c8e191bda135c4288e1d0dda35f43bb8e230efe00e46f6803d1c32135c4288e1d1f42383400c8e25117a17dc1cb8d811eda076c6fb81cf0c26194c32883ed0ec20edc46088c301f220a44168e01115224dc15c83350e42385438083090ba6199c6fe4f6d807200f47b68ae690a300e401e81ef0eca2106573885115d91dfe45e87758bee06ca0e7c613039e194402d805d0efe1dd428e405980b2147232bc08b114a22ac410882d10fa210410b80ab0cae197c2188e210dc61a92563c05d0a3922f67cd88bc958b1f9c36448bd9f4238341cb87771c46387c3d988bd158a377470c8ac71bda3d6601c81b295930ee439188c3125624da563c43900461ecc2ef84d7067a0ee47ac88a8958b3e8470683970eee388c01a8ac504ba387c3d988bd0365248e340827d1f46248a45ece1f0be2387436c81ef15d62b7c45e8aee958b3e8470683970eee388c0d885f10bee387470f86d903de1ecc5638ac5159222f640686fe81f303a438288bd11862084416888d109e24dc142872105aa03e27d0c7771c463e6c70c85e51f4217c42fb8e1d1c3e1b647d38ddd08be10e459b82511e8e37f27d3c03504b206b27a3c65d011610e47a34fa18eee388c7cd8e190bca06bc0d9825104b2096c00c80391bfa377470f8ded0116197421c84d7042e0ee443e894911791dde3bb8fa104aa094c6ee8e1f1f36386422f843916d53e9602b81cc9f47252c4434fa18bf606ba3bbc5fb035e17ec7d08fa31bfa3e8470f865d0bf61ddc12c8f9b1bba386404584390bc23d1e7a382169f47099401a81b29f4337f42fd825b1c1a3e84182830d1c023d5c00781b29f4337f45658f9f84ba377412d8e0d04ea3dea7c0c0eb1ead249e6fe81d303e608046fb8e1d0c0e06f47c08216906b20d44934f9d929221d27cdc03d0bfa06ca3bbce1f0d9e1b647718e1d1c4a183c3bb86509f3324843414f93910a24647c94f4f8dc6389243cc82910f1245e7a78f42842b085432e88830b8a20d448b4f97844e003404a81b51bba17dc1238e1e9e471a0c21884391e46386210ac65d04293e561558e149f2709f4317838f0ec204f417e4f918d9e3e3e36487e71c493e0e1138f82915f221c457827d06da1b3c36c86d50fae387c71086630d913e3643a89491109071e2e98017038e174c00b875f1f17048c1634f898bf61c2c0da800f05213e1e7118f858e161cd23bcc7350ef238927c1cf83042a377432e825d1c3d3e0e045822d04253e0643b894b10fd3dfe33382209efb03a41404f7b811608dc7b5c33504263dac4524f7988722cda7bbcddd006a06d241fcf6b107d3dd601e85fd07993dce01e85fd079d3dc6333822290a314e42764831906221427b7c5f1035d3db62c784ee9ed7252443e4f6990ee252c4474f67812a08827b2c0050509119628682c688bf11942af845e9ec710a42304f6180260f8c084854508353d7e78e8172908723f44214f5d8a6e3d6e2c784ea9eb324ec4604f578e160a4a7aac03d0bfa06c27a9c6710142088a7a8c5fb0e160a4c00781b49e9f026c0da85c904413d3641489110b893d2e04d8f498cda08827a3c68310fa25244904f45851a0a3c00785cb03693d0e6ee86ad81a2379a355c6ab0b921ab27a0c047037d3cfe4ab885e9e7b1414431894311e90326064801101953cee38587389e7327240348c269e6f011430381be9e6b02842ba4f338b3e16d42d987eb0ade11f2469c93111a53cc60058f2f8bf20f3a796c27b135d3cae2cf84cf0a6a1472794c59f095a109423f4f118b423c42793c66d0d953c963378220883b0c9c0abc7ad0f56174a0aac1550316055c00b4417883a142420b4f2389ca17e41e84f218bfa06d2335c66b0cd215d278fc54502853c760a78151002d3c6e4808f1992a223b278bc95112013c56210843c8fc7168c28e87e30ae913f628184fd0fb53c4e2d083df084a12ac23f4f1187be120a787c7a90fdd12de2cf84b70b0a16e2786c7a30fa53c2e212845a9e131ea438782929e0f19b41124f058b3a14cc08682db02fe3c0e09b8f0190be255c4294eff8b3a052c3cd817d1dfb1f6c77dc8671212257a77cc75f0ba50c8610e822102a619bc3388574862b0c5404f8222863f0c842b9831e9def19743404155823605540c54ef58d1a1a742e94ef38d1e1a7c2e94ef18a660b543b54eef86ba3b9a776c5970a4215dc2d64eeb8af2127c2d74ee99392305c1668bf29dcf04540bd4ee58af2127c21e4ee39c421b4c70f4ee18b2e12a429685b08b5315e42cb849f012f14b42d440938126025c2ba4edf807206d276ec0eb0521) (ReplayFast.packedGroup 6 0x12c70a437584262d8c00b828904a62d9c1ba80c2809737dc0668dfd0032074c07385bf042e21fc41288770376012c023887d1042226444282830c12182c306820d0c42381c6bf8d7b072a09f417082df0a661414479883b108a24b407080a30dbe19cc32b826488ab174441143a1819a37dc6fe80e70032074c2df85c10c0e085c70e887f1102080441288291c0e21dc448829b070b3d940dd431f819a37f40738f83042e0c3432e8e0d04b6387a10ac25b1c3e00640668df71bfa039c1468291060a0cfc18987010e16385471185df042a181c70e82011c0e0e5414e8be48427021c00a80cd1bee37f4073801905060c7c70382011c3a181c10983851c1a096c70f865d0bae085c4938881052e20a414889110e0217121c2c213063e381c1418015019a37f41c28f83060a0c247ca828c870b0cac1098df700320c7c70382011c3a181c0668283002a37f40e9887f110220944148877122206f47a082971bce0a3414880910132173c2e887010f561c2c13283251c4617642e2865f1c423d3c7c742139bee006418f8e070402387430382830352021c0668dfd01ce074c70082a31c1a0c345b2821302ba107443f8881064e173c41288290f4621dc44881bf000a0a1c38287791c450a8e00c82011c3a03346fb8dfd01ce096c70f85bd0cba1b644938b73052e0a8c37f8e1507421f9c1a28384863f00641418087019a37dc6fe80e703a61154700829b16c60c7c706825b1c3e197410b887f110220944148877112206f40dd85c11ec90c7e195830d072e2d945b3836f063d115600c82830352021c00a80cd1bee37f407381d30d5a1c947068397103e0a3414982970b9e06f443a887710422094442887f08aa085c32f8e20903f383404380cd1bfa039c1828f6a8e4b00640438015019a37dc6fe80e703a6096c70f865d042e21fc4128877037a0a5c14e828d06263852356c019050606a404380cd1bee37f407385bf0c02182410b8e2110fa208444284551c1a09647a186ad067e0c4c5b383951c291ab632b839504a6385232bcb67074e389222ac015019a37f4073801903a60cac1cb8b6704fa1b3c22a8b65051a0a4c18485d11c2a0ddc3644455802a05740ab832506de0c661b98291050317443644255903e0022129c38f1c4a061c3f3838884a31ec4073830506860cdc70640cd8506094c6ee80cd01361ab2066c2531bba1ab41408df70032094412a8e1f03ee387436c8d811afa06a40d3845500ae18643368f0703a203342e9828b0f56005c0ad8322819b015c30c81d11e0e0c6418e831b057a0dec066801708f203bc0b4857485030a0470382511c1a095400c81a9036e083432b87251e0d208e71287778c1e1b9c56247258502381c00c81a904aa094470681b7041a195c336860f072e2d9c2e987251c020a6c5b1836f0eb20b02392c3190516385414e8b628caf0e5c70f80e70032074c7108ee30c1209f45b98b67110a192c37d8821101a21d45bb81bd0f660a6c7118f851c010a0614083050cae19b4112872504a6026c7a147258cae19b414083050446003404a89168e47208c00442818502195e14182550b790a061408e010cae0a0c1298f428caf19b400c82011c3a026c1108f0704a2095418c8e0d1c3e385436c839316e62d9c1d486fe85030a0c12a85bd04a60a047a145bd8032080470e8e1f0db2115637c8b72850300640f98df705020a8c70a8297086b10d47124437909a24ec454443587421f9c0c3838a8507039c5924281886a00641008e1d03e637dc30380e703a60a0c7be82810b7a170c3828ded000a388c01c81c10bf606d443a825504a6208470f8ddd12421b6479144358032080470e81f31bee181c0e9888f104a21dc21a8e15054606f221ac01903a607cc6fb82011c3a181c447882510ee10d414b81bc886b00640e981f31bee080470e8607111e209443b888d104209fc0738d7d037e01040238de701362d94592831b034e095400b8e1f0db2175c7c980ef0313062406140e7844e039c2e485f71c3e091c1178ddd1ece37f2073c22701ce387c1238f76839f24ec49240e7844e039c7bb40f988ae0f42073c227045a37f43338f970441039622a84490ae9006600c8227035e00642fb8e1f048e09146ee8fa71c1900663bb8e231f42383407c81cf001e006401a803d0072377470c8ded01ca1ecc70f85f71f4238343bb8e2301f2073c0078019006a377401e8e19007237b40728e250f66387c3d88e07086a1c0438280e71c0238541498393035e0c1412a83350cae37f221acfa11c1a1ddc71180f9039e003c00c80351bba00f470c80391bda039471287b31c3e1ec426b81af04aa37f432b84371c2a10d470080e9061a03ec14388490e072524446443787260c2419a44358eee388c7d08e0d01f2073c0078019006a377401e8e19007237b407287b31c3e09546fe8e2509ae381c6be83a105560a3417d83050ec23e7c42040e589ae17947038d7f1af6039419e833b07260c1470a80e70f9a03a470082ab0519039e38087051c020aac14840e589ae17944548829109a230449a80fb01fa0edc1dc872301ca039c2988437086a1c0c2ad88fb0ca704dc41c885c839f38943bb8e231f4238343ba8e1f0f66177c0e78ded1afa194c41685c31f3606cc70c85f109ae009c70e86d90d02249441488c1126a0edc392862d15ce)) (q (ReplayFast.packedGroup 6 0x3c5c4a746ad8ea2168c31a85d30f4e1aec3f546a7899e1cc433585d28d031c9c39685d28cbb24244334657920e24244a2461d8732186e42f89571169183608c875d0585182e3c887b88c0314e43c345c387aa0ffa2dec029034111ee29b858f09d111662c583bb09d1115616d8533026d113604a8f48886b187430d851c877319b436443b78f520bee3ae87ec8097012c15b828f8a3a1874147404b83960bec3a9804a862b0c5479a8220874325141bcc90910b50dd62fc84e50e790dc604f8574866f199c10f431f8a12142c7994319925622aa184c60f0d910a8e0c3838285431d5414fc5430c9e1e22147c05d03990a3621c83b885071c2c148428191fa2312129cf9d10d5094622684590ae9084e225857484232fe41b38a6281cf0f8c00b40cd89ae0eda065c5370a39012e30e851c803300640e980e7019a37f402581f303ee381c70e8283019638341cb82111c2a0c247c1887d10fe2084412888504fa1b5436c8e211c3e186412e8ddd01a2379c02b81d1052e22ba108c019009607cc70380cb1c1a0e5c14181f71c3a03346fe80e703a6084c6ee825d1c3e197436c85d7124609f43d988851c46208443e82111f06380418282b9042b1c2c14742138032012c0f98e07019638341cb828303ee387406680e703a6028c132821310fa2084442827d0daa388430c86631f21084e141804b019a37f41088f831c020c1415c828d051e004c2e781d08197006414181a70352012c0fb8e1d03e6381c0668dfd01ce074c12d82591c3e377432e86d90bae022c7a382171c3221f44108885124209f4341839501a210c470a8de71eea0f440c380570a6e2dcc065841b08f61be20adc7850a161e32097c93b1239038e0ae815b002d012e0738b25053e383400c81d301ce03346fe8df70096080470e8607050204bc41089211232038c0d4821304ba387c36c85d70d0218bc3d887b30ec23e1a109c29f1c1a09441c98e150032074c07380cd1bfa37dc02582011c3a181c14082131bba022c10b887f104a21dc49481bf1e8201046f38187042a388436a86b708ce031210ac29f0429094614f801903a6039c0668dfd1bee012c1008e1d0c0e0a040978821110a09f436a86d91c42387c12980190096080470e81d301ce03346fe8df70c0e0a040978821110a09f436a8e210db2387c33185f70d9e22940718b330d4e0b941288f44853f0a0c00c81d301ce03346fe8df70096080470e8607050204bc41089211232096c12c8e1f1bba1b642eb8f470c621a0c70c83ed08623dd2140c0e7164a03346fe865f1c42197470f825b04a7097410acddd1c1a03346fe82151c2a0c241c98f7a842b012c0718f43055610d2071c2830032069c0d480cd1bfa37dc0e9804b040238743038e0101c621fc4128877037e01040028003110220a444882130546383400b830d050e2d94380870502b6388c19387a30ef1038e1088282809737dc00c81d31c0e08342f8804b01c6380414d81bd10ee209443f888f042203346fe80e71dbe37b407482850b86085c0458f76842303346fe8f83063e0c340458e0d04b23772071c04b1c0e03346fb8dfd01ce00640e980e31c2a0a740de8877104a21fc1418f830612383412c825b1bba387c04581b98cba085a071c0e3050504be43a887d037e000c10b40e38096381c0668df71bfa039c00c81d301c6388432f812f037a06fc7a082970542000c0208de7042e21f443f8821104a221449481b9071e0e5c706825b0626061c77183870fae1ad20dccde7019a37f4710865f00320d5410980e703a609f4771825b04ba38947068ddd030e0e8c0628a6308ce1ae477f8f7a825f03346fe8e210cbe039c00c81d310ea21dc4108825110a21fc10b808b1bba096412e8e0d1dc60e5c13e40e38032012c10680cd1bee37f407381d30c1e038c14b81bd10ea21dc4108825110a21fc7c18305025e379c04682170cba387c12e8f42825f0a5c00c81a701ce074c1ba825316ce004c13e837705261b3c14040e3803208340668dfd01c63e0c0978211053d04be00c80cd1bfa038c106860f1c0e039c10b865d1c3e096c12e86e11c1a37741cb821301a20c646f340e380320834307804b1c0e084c6fb80e703a621f443f8821104a221443b8f411bce038c706839704fa1b3c18c40e386261154147404b8032083470380cd1bee37f42df86091c420a0c0258297053606e414e8e011c2a0a7c43e8881104220a44428827025e0e5c7068259042a377407180eb0116002400f8dec853f03346fe80e71f06085c182808b051e37742e8870b04b209747118e0d1c3e1ddc3d9865116ed04be7038df700960a7470a829b1c020a7c14b801905061824710860b0c1a18042df8213019a37f407381d31afe35ec13e86cf0632379c04680d1042e377443e825904ba20847068e1f114a38943f383a318361f7c4ad883711ea1414097828d05220c1438583370f66388a097c51f1c0e03ac0768ded028604bc4dd431996ce0c6400980c306f20dc436485d1051d0c6618c828c8097006414181a71bee182471085c1041a03346fe81d30096000c003808b011a06ec6ee8de710ee09644128e0d10fe223c7c18285060a0c247008e151c4a0dd43bb80130ba20a4a025c0190506069c6fb86091c4216fc0668dfd01ce074c1d082171c0221fc4128877037601040238de706ea) (ReplayFast.packedGroup 6 0x17121eec94907b909564a48254915b252445645c5921a171246bc9150b89232e48785c48ab723dc2ad48c991f2156a282c8f50a09108e46b842287bb23241ee483391960f72004c833001120ae41580089fdb1d0c7d0c79b02963e827f5c60703813fa608a817b8b3a05ea2d5c52d055b165c2d540ed8e1603b41568290922f14dc2c589168fbf166c3ef4ef18e8e3bc2777c59d1ddd139e2c684e68d93168c3644fc38a8e3f0a23dc4cf08f50a8617682a09e4f18647934f0f8b463c3a388c4d10e2103be26980ee8b73167c2dc44ef899e13ba274c4cf09d113b626784ec88ff168423f44818b42120223ec5a108f9120e2d08482890b168424247f38b461fca3f5c5a30fd51fbe2d187ee8fdb168c3f647f18b461fc27cbc37b1f2d3eb63ce8fac9f1f0ddc7c744b78a7a12da0c5c5a503153f9e39787869fcb0f8428e4fe382f2155c2344fe1802604227efc10f012f14b42cb81371bba025a7eec52d0ca63bb27d8cfd11f620f327edc42508c1194e329890a9fb3150c4028fd78c921e0a7dec02b00f9139e267873309cd1b263ad86c89c2b1ccc39588908d0f1a1c7b249098b420f7c28e49078fae1e4440c87b90c921c4c3c448c186f6048416141cf839e230246fc9531212237a42bc59f1c2920ee2cb883b120e240c4848943128a215c29982dd00da18b47de45ad8b2e16b2169c2d30e8e1daa160c2c10f713e8e0868fa29fab1674086817a9fa703c448e4fd18f421e7c2e94fcf8ae61f4a468c94311a123566ee813091771a447e7485d90ba0ffc45d88d49f6f161c7db4fbd9f7a04da7e7c6870ba53dee2cd879b1ef53f363b7893d12ab255c2cd89550fb53f2e32b876e9f930b2c3c34fc78f36166c1b2874d0fb51c963928fc589ee13d477e4fc38eaa0bbc3c54fc18a561e6c1b387249f7f1d1c3b742fb8b4a0e0417d48cd8272233226dc4c909b52ca60608b289f7b140c3b74fbb8cc63d9242fc85f12ae24f43b744eb8a7213aa308c78b0c2214727dcc7510f0d3ea61d783fc9f270d843a182d90b3a04342998fa91f2520be00488fd105d37b62ce8dec9dcf043409a493580ce04da470c59d06d23b9a1dbc5a3076d234e1ef893490b3234c42c48479176211a09cc95711c104c609c84f702613ede4058f44924b1e0c49286ac89d7133c2754917899e245a22cc4cf08b124be498892e9f6b143428d87869f6716447d8c6970f953ebe3a986350f05139e1e084e69f5b168c3fa87510fd913ae39784ea9f57201442d4fa992ae24f4429876f03e204da788c4b31e213e8e3ca87431f4118762ce861c929f1dac160c2c1129d186e1ac810d0732186c40f4fa186ce3bf62cd8efc9f2314cc7c848398b3620e27cfc0f102653e5e2d2812102b2062a7cac4250ae93bde2cb857b0f223bda7c9c85f12aa05ec2ac87da9f2304d41d0876a8583254449f42bf857e146c1604e1f9c3e1d9a77ecefd02f53e3e3ae8f338b461fe47994f878ac2158c1914f8589921c6c26e4f83865e0e621dbc37d076d3dee3a1835b10713dde36887b48f0b1d0c3c246b98b2e14ac2bd86b89ebb133c7ae48a392a2228a7b6c4c9075e1362449c95711253dae49f876a9ecf21d449e48f392ae23cc2824f658eae1d6c2e94f5b8f9e1f4433185f30d5120b61ae882d12213d3e2678f5a9e9315644204f478e261daa7a2c59f097a14f42dc482d90be0cbc41648b9917622e2442c907065e22127a1c95d11cf24c44734f338f3a1fb2791c069026d3c5e2cb87470f360d9477bc7db10fa16b2771cf4b0649388e314876e9c4313442ba4e1f89fe100270ec7550f0d38663c888409c2b161425d85b892730d0c49c4913913e171449589129c0f14040994e0180d204ca6fec529094a16aa275c58d09d537de4ab895510a137b641d810d121605ec434c8bb10d122564a188949bcf04d46eec9031b03250c42b4d7f8ea635f63a785d29af7162448e4ac98b2a1e8c1a487ce8c3b18740bd4885910a0e6249cc7a30f9d24de45a88b712ae242442f890702f615342d6483786be20dc42849358d8611f2496c10f06c624b2447c88f10bd24b62968597029623140bd49278f4e1e942e9492589a21e9438849238b461ea41bf87f29243133c2c584ea923b133c27549178776139a488c115103d1b6e2bd859711fe25342d786db0f7523ee26784e691df242448348ed8b2a1f2a462cf010269230e086881e917b1314230408587c61472041c08300160212356c63f0d5922be31082cb0f1522ae03483fe91331fec3a885a30e4e1cb43ce8898914b1e5419787b891331fac448c6bb0d7e174a392c59b0e49223e4ab88fe8e4b16b447f895710be255439248278b36209a3bbc52709921dda446ceed0732241c442c909116d22062a186490f151de63bc88ec90ff1e44776884110fb23fc43ac95712a9219e32486fe90b7164434b87d090a3166c3a6835f0fb5213647f8eec9083166c3a683690fb520ee29685ac90731f6c41bc955105b255c45a839890530d842ce88278af6182c3c2894f09ea254448085ac904b040c07f801690471ad43dc482192a2253a40fc59d06b2052c0bd47ab928623ba3c6c4c90a42137478d8eec8f0b166c3c8860b0fb6253c3bcc95112b11dde26e813511da254442a472582f6140c3ed47018f521d442d187ff06e61fb2364c60f0fd51ae63dc85ad0d6b))) (q (q (ReplayFast.packedGroup 6 0x44c67f8912f8cae3bb2896c3ad08b944ae4088880a25315dc15651278d8611f2892c6c30fe1448e4478eeca2431c4c49c4efb9df61f7a7adc79d073e0e947ad87eea23f0ba4404834f06de0eaa821c0690c52410a88ec289002d446e30785ed0ba544663d2873aa22f249c3f551159dda444e1b1814b11fe3cfc7f451118aea0c94887c67101420882886c3732209442e4ad88e0a213052c1b3879b0e49441e3a1876a801320cc0045105a2060d3c3ce87f90b2a3eee3e885f31e663eec3f751038ff21e742ca834f0f9d44062f98738a1ff0e941d4839f0f3a3ccc3f7875b0eae16543e887cf21fb17cc33185d2a1f7019c16e8096a1f31d7436390e8a1ef00347af50f58f520c8a044c8b3104202221bcc379026d3d7e2c980af1ebd43ce3c887430f6a1d9c36887d8a1e33bb448188db0ed6140c7ee50978182425c23550ef8c9e1e2a415c0e102f2028c0a28172811319dc3df87b50ab215543ca817908820cd404480bf105543b606080e0a1d703040bc50e986ee249c3f6508982964222873c677166d43960338fdc9297019c4a548c7918e21ca871c64b02b51b1636386c50ba543763f587ed0d5e0d5486e846ca1c30fac28e5073822a41ca86fc0c1203d237626c88dd08894376474886902f9436e1d68462a13f427c0bc50d98bf20f224a3c869128d435e4a290d591de16b2869c7090e6943463d487f2a19f421c0b950cd87be11f27e0c58b124213a438983ad1f81432e2aa8440a193236c4688fc0a18f254c47785aea18b1b0c3f546878d221a1a861c037079543062b88460a17f03040be50bd8a8e192c17b878aa17715dc2908499075e4022478c8f109b942e61e785f508c142de1ea906ca0f341e43e94f0b895e3c2a7ccc5c51f3142d61be87f2a1671fec858c7510f1542be44782aca15b1fd43ce90ab8ea21faa388c28b0e2142a628485190285429e3a690048c8f191c2e9501b91a2236c80d50a58bfa0f427b1c5950d2e12e40578f62a147118405780c2a143239c482509f8a0211a284ec36302963fa284dc6b3213311b42358501212f155c0bc50958d5e1fca849c6630d51424628b8484a11f03c481d508d905e188c46b508b9bce0ab2844c3671fa9421e01b83cca10b04340608133210736044725029896640a2840c3d50182239446884009c0f100c20084d71c0d41fe22085550f6920ae18c882aa0fb04843ae8381058540ee298871309de0eb4201903b07fd41ee2808136a0f315bc231461f838a1d7c30f5077806201fa83acf47123941ce0a59002a0e3013403f506f821a41b6060892aa0d70dfc834c7a90fd940360a987a92019419e3d490658fda1fac1aa86af02fe11ac831c8e710c9021602a8084a0c33f442ba505f8c42100282ec5030ed5416e28b878aa0b300c4015845ea0af15bc230905588b600dc1e750538aaa1f62828c5590fb5024e04980b89e933cfc43a88e19e92238249bc535126d413e2e9904d88561af423e504ba03a3b3a824c791208f1d0c3ec504590823d9c7785043a0420e847df504182b2062a81fc02d00fd40f6015845ca04702bc81148e590c62394495501586d24054420503b8a0240e63b28136a06f3d943f550358a020ffa819c02b0172004403f50318f3640be3a187daa05b0eb422f4fd38e263f4a23cc66b08f210ba7dfc2d51f7d40ae16582c6a0530f7c23f50279f5e3f443e75025875e403a811c42908b9408608782d5026d407e1ea8468919718bc465891aa03b00c41e5501b8e36387e3148e1ea0331c6c39b8edaa02f109c2ba4931824624c280ac95f0cba05fa809c53f101e16e2403c53f100e16e2808c7910f69403e2bb871b1dda3c6e78d84d890fb21f42d648f19e3224042d648dd91ba23c2806c7eb08e215d2805c1b70415402626d8f1912020ab208dc11b002d401e3a190058f221f6a7b5c5f907991cf6212847c8e6f1cf42e587368eef149c38d857f09ba1ddc78c85031ed5400e3cd83631df9400621084689fff155c2344ffd855a3c6c26e4ffb905e235a7fcc75d0fd93fde2f783cc9f17070c7c54fc19f821d9a7fac7131de13fce12a88489fe31c6c7784fef9fc604da790c03d1e413f8e6c08f609fbf195c2d84fc189fe0ff27d1c6290ee13d8648185b09e6f05e478bcf3f11fe16c277fce150fd53bae01d83cc9bfb17bc1e4495782ce1f3a4a8c3df0825252e1688fde929300b401884e89287048c4a0c0530a3924ee1e288fa926f160c2dc4931823a005a483c7b1120d1a9e39486a6925716647f1491f8b2e3baa48ac597126d243e0058f6082ab16940aa490d82963e8a47ec14b1f811ab63fd86ac8f1b15dc3c648f98a563c5a47bc3671dfd234e25988d28bc3165c6fe45bd8bd216f2146c5e10519078e0f18f3682fb16740be45b18b2e16c2234c59908d1137626484dc89b3132426c45af8b2e16ba3edc59b0fb506062ce818082f316740bc417f8b3a05fa3eec59b0fb91f662cd87d88fc3166c3f0446f8b3211ba236c59908d911ae2cc846a913b24ec44e48cb9296232a391c94b0e4522fe4a588be914f252c453484b9296212a436c94b10d9237649888dc8a0b250c28248db92862502464c951119122ce4a888da8ab7255c2ad48a192ae2282211c8b3084520ce459883291eb22cc48f48c79166231a41ec8fd1079227e495889e909f24ac42745c59292) (ReplayFast.packedGroup 6 0x26e21cdc0890b1a46fc1d48793032e2dc417882cb073626fc7dd90e71372271c3a3852b213a2d0443189bd11b63d1c48b439ba37e1e4c3a383a9032e2dc404482cb07362d043b68b6b08b244345fd492d8b1a0b2c46d8e231de2142c38991a08edb16341658363213a41d4431850b11b63fd48d0439b81120ea41cd8c330b1a1e741a787d10d463d6a1cdc79d07520e6c1a7885a87370ea41cd819716e21e74044858d0f2646fc3a3852b05963eec5fe892d06c64274078886311b6402c31086430eda3ccc38991a2a01716348058f7522da13ba1cdc79d0112163429b84e71e660e6c3e88eff0f9d46fe1728b62a2db3bfc70a86f69e671e7479987ef0d763d92873c79d1f66216c70a839b0fdd3f7e25285b09fa7121c2d84e2391b636047e94b418a56128c7ef8e2288b314dc48b84590e2603c48b646258c4a19e48734625986e19ec5a043f18c4a0fc242cc86511ce218c2ce854e880714cc3148069026e2164201454f81820f54282854f08d146f62998134a37714cc8214fd38a663bc47e98134a2db1d1c8b651b79de61f428c5c7350bf213a28c0c5610ac60c9283ac7470a6642740a58863118a236c0789074a2031e443b58f670fb143c626284c3211714dc22c4033806600dc2744eff8f3a1a1c77f4fa39eca1fc247cc035230102260cb808916e1235e3ca87b88f270bcc5ba47778d86109437e847d0c72190c28b911681130bcc0448b748e8b063c5384129894a462a052c4b30d861bf2044c08911f22dda044cb6f0aee0294880852d05ca0b2c1c7871b236e3bb43bb900f21e223fc480890301ea03cc1d6806102523cfc09c88b31042236c7d1876b0ee22f9c27f8621082e121c0c78a5f20de2fac2558be90cee02243a0c7b50152432a38ec52d0b5902960528b6e87e312642bd852d0b2e025c09a801b07e60fe4479854f099a10ec33a88d7106203ea052d1010a5a0b2c0e985771dda24044818f191042236c052871b0ed6136426e87710a061d043a280f507e20fd41fc809687e3176c31889191236171445f8793076a19d43da40a59dda240c46d8901116623fc43a8f3f09924404296859711f20b9416581d317ea316c3a3810f1de23efc479871d014a0fc4285818f14e642744708c0918c63f763d483731e2b200c3f643f187a618842bb8fdd18520fc48dd40a58c0a316c2bb8487237a30a431884b3097224646218c3707b6422c07a80f309ae09540528f14a37b121c8ddc3f3012d3f7620d80611fb946e6318912f91ea21ca880c2f311f2065c17882e5059627244e289c3136e272c51087470e3644bc3b548f985e2065c17988f905ca26dc4e28f3b1372063c4b391151385400e3cd895491f3065c17982f105ca23e479d818f18060e7c8809002a36704bc31848f985e60b9447c8bf318963cec0c78c07222a29c2891d1231fd123e617982e511f22fb48d98713031e29ac778893d1e7e3cec84e8c00a367063c47c8a6b11f20b945f682f3021e3cec8818c011fda313a47cc2f305ca15dc8d9871311f23cec0c7910317c6297c47e8bf691f346cc38982f3220646e42bb88f91dda23fc79f887511c23cec0c78a60a3733cec0c78c0b222a29d28d9d1b3236f44bc77851b594ce122c534500b821e360444a81370552018480551b38aee0bcc1728f3b031e2f8c52f88fd02962fdc880835522463f52880c7f9220146c63a68ef691e315dc478508b8aee148484548c7918e0ed279dc3410b2a0e7c1d481530f463cea8d7c591235b1a8c3e851ab88ee130a845c49f211546a624591a7884211aa8d2c6990fa1047e2b787ee8237047c08d51a18f3a46828d1c39b0f9d46863e7839b1e65467e33b87950f751aa62e886a8a287450c0c048dd8afa0ebc46e519d82960d8c462c115118a3fa2842c3d52109087610e9194a33719fc3dd51998e36311a8cad195045208fc11e8e3ea32b465471a82431cf1465e1148241047a3a5a8cac22d045638da7f0c00b1fc1464e01c91918bf606d28c7c00d002a0422880c595069e440c3ce8f330fa21c1c880500394da052c8014a218a5628828c6c4b30df9462e0348096a10b01a484251898a9616b2510c5250a6628828c3c57d09b946162bb84dc9ac3288c2968d60a30717ec39c51478bda451a801ca6d18ae300c6298bef138a04343a1900281731a5c34c80b892ab255415651818bee09740da517f8b4a168c1c6517d821e04d255bcc95156e0da46b5517b875e136a8bcc76b0caf195c15651778f5245943f6870d1db945d63858edca2e7095c7bf51718a9a152c77e516f8436174a8b6c10f1f2145ae1ef84b3083545a625485aea2cf0d7408a8915073145960a990f487870f0c083847aa0af3edc2c384bb0d2e415c42d51638d2e3c2a8b0c6af0ded457e1748755225525564aa88fea2bb223c894515b85ba019c098515990ea40c28abc9031dd9455638d876aa2a70ef4349845aa2a33c0484e4fbb8f3a0d0c1b98fbb12713d6e3ce839f074a3d6c79987cf0fa21a342f98f64a29f2084430514d85161cea8a5c00d00fd38761748e1ca293026c00b51478bd619428a2c4770989450e831846ca08b1e4482251418abe16e279dcac90fa20c8c2f98f3a926b0b7449a513f9e9223fa89ec4af090144ee76e829102e6005400780b8a27318c409788a8a26f0b941d55135a22616b2899c3550755)) (q (ReplayFast.packedGroup 6 0x48d61ab835b15051b560f486d4a2031d0c880519f8b02467a82bc80b20ad24d62998934a04b14a48125015822a40528e4c2f324692a161af8a84a38700b48e44ffd8aee3ff20c1c5dd030535865108d60a01f14848074fbf8a663efa810c533204113962fc84e490a31e4442850238b0a470a15ec05b0579234e2c99022851b168c469402380460a32386c70d0ba2173c365870f0fe54026290857720112d3e29a8b4e900f161c40344e78a6e139a921c79b06b640ba25ec4bd0d9549063c883610e491fbe3ad8757124e22443f740cb899e032a91fcf3f0b3a1e5440f814b09f6156a23cc4cf0b1e02762ba809d08f1253e3a1894f0c15101e029840707d548f6197919e87e314e41f850f58682054c1b990f4a3a3163c8e8523b8a6a160c47d523986ce1f6c91bc50302f548d6325820ca467019c04b523183364704125824886370c6c2ba48dd89362372917d1d304c148b60a9922b8f4615d285fc367217d474629d91d0a453163c27451e78a7213a28aed15d02f52d6616d91bc8d4b1fec8554665a3ce1a9433287ea92a312cc4a84b4f8b0613a2272c4e5079d1efe3978ac88c8f18f432347b78f6e152c3df4b4b8b42167c5a58b5909222d3a5a5c495094a2d2a6e3c54b0ab237b207cc0370bea03e26d1cda3047a371a913cd0f06d231d2912c32522e702548b95223866620a2910c095064d487e028807ca38f00d48e341b18be200d40d8521d87160c8a6cec23f0486367290dc14b1fa948662f88203005e06c2208c4110101482e9058dc6a407480c54f521786ce319290ac0c11749484e1b0836916f9483e2d185a5241e2e84908c3611495483e2d185a506b20d6c52e48898632222413e50738e9a41ca906c36106be0d6c53b520b872e3702904c5291eb5481e2bb9108950b0da41b28a84a40b168c2d28b8f149a0d9c5d74609808a1822901c363195546e62e482248cbf197c10b46d58bba1b5430191b9033d480636a86030c6147fe5678ad906ce28da8fec36115f921e643c81be8c1318240df4b13892a12a458951298a4244a28fdc4950b6147e6447817ea3ef16842d28a3715a7030456951f58c6223d443d51f3809a03128f8c6191f4947be010819ca3db151c3c551eb80420682341cf75079a00c410745bf8b7616fc34151e98182125478b817c8a370f542478468857b146c3f587ed0c320af40e851e78cc61a928f2c5390b1a1cbc47d51e38d820f9423e51e18b1610942578693078a116a830c59120c1477e20785ef00620f3a876c48d21d9237629188dca3bb17ac2f98782a3b714a424782aca3b314a42d8454f80ae153a8ebc4f30a020ab4447817aa3ab164c05b8172a19314bc31490c8a3a7087c112809504d1474608284e8a39f17d42fc8650a39b2bac3148ae0a397164434e87d0a383472c8e08e3f046a38da8e0c23b2381472e7278e8704663a5a124d1cb046e092473e51cb9c8608c471d418383b2067a02fc0c900bd02660c180990185472609d807ca38f17dc0d84ffd8a423ff28aec52122b947160c991a2a38712b42dc51c1849a39e28dfc08905fd468e17882fea15f034406e90af02f146861b18a46a2db38f41238e908caf195c3b7513f8cda087a89ac52b0c563f2c2d6512196c60b544ce47458bee3b7a0d7c5f7035d0e6e24f84a914210bc617887450736063c4b34eff9dfe1f42873c46b20eb1524156500b81e2422a7b2c7ef0fe21d6c4934b418af20ab23a2c39b05ca1d140c78a5e8e8b0e6c1798745032e2dc41cd80890596063c7998a650b1e2d02799c52d094a01a42d88ddd20412d06087853708b2388c5338793920616a23bbc039007a13a22a7c1d10eb618643f9439b832e2dc43c991bf07363fcc5bc44ed9fe627321cdc2f1073626721f8c58f11f50e6e1d4808909aa065c5b887930a5646fc3a3811505960e6c2bd85ad1206360409b88ff1e7e46f4021835507e242742a784ed1c45153e28585370fda1ea46028b4117f513b62c7808887e3065c5b8839b0af61e4c8df81150e8e0ea4295808909aa0bc4165854f0eee0ab447f890112063cfc45988db1b021dac3b787130e321c548058f33237a04dc2b080f100860d543f687ef0a161aec2768b6b1eca0f041f88b68a0170bc44ce4777890e1d1c29585ad1206236c3b786210dfa1b0c5b5848b16d9153e295858b0a9e1ddc79985ac8eef1ddc24a89c08a9f162c08a87470a56165c15688ff120604e446d876b0e26245c79989bd0eee153c4e04fbb818211a2799c11511fe240c6c08f3f0a56135471191bd026e4274285804306aa1fb43d48b64925b0d543578f0e8eef12bc3bb439b96ee0e6c7dd892d1e66065c5b88793237e3eec7f98c39032e2dc43c991bf1fe614ac04482cb0b6211642528c2a9fe704543a3852b06d245c47ad4fbb811216348df81150f261d1c1d4819716e214ac17882cb139a0da47dd91710b593cce8df819716e21e4c29582f10af23ccc7ad89cc9f771d1c47f890310ea236c7e3876b224226e27add13f0b593cce0cb8b710af21e4c29585ad125b065c5b88089237e04543c9852b09aa0b2c47f89031e7e36048de813700860da45bc439ba37e04541d4819716e21e4c2958089073615e479985ad125a240a021c01b1faa05fc0a4814700863fcc07d4f33832e2dc42bc80890b1a46fc1d487930a560bc47dd876da26a) (ReplayFast.packedGroup 6 0x21d479f876106160ec42ad8c4d012e30a2185c4330f6e0c2c5b747b7989e409461544338ec21ec439b88ad08650dae3db8bf68093012452340b990064312024c5790ec202e4024858f1eba11ec1e0836b11162cec3ec88fd123315e448c48fd9f1e26d23ecc76113da1cd447e87d914692cee3b087b10e6a1f644e68919a2122682445c5a911fe240c79f88751b02222c1d8c10d16ee0d3c1d8488b8e260fb43b087b10e6a1f645bc85ff8b52240441088ff1e7e15e42ff47d98eb2173c40190e886d70d040a9836f02e649ac40687a32449012605c804906d61f642bc89cb13723e3c47e89cc8fb31d844d9855b86de054c1a0880d0b2a0f743d187d106461a44145873886d70dac4dc926f13850dae33e89cd0616270a024c0b907da01241a7834106962ddc2d48901104215e42ad871b1676404460040498b52240c6c088ff10ea3cfc08680b900920dac1d8c3b10e8642249328355181224d4406913715b90ec608689350762486c1aa87d915e2318c40691368fb3200c7c7913715dd0ec66048f8f18150dae2d489031b0223fc43a810d07da0c143ec874324ca0dac38983dd16ed0dae2d4890b108e240c46d89011e3223fc295876b0ece0b745b785790b2e127c08684c9230e1364479812d07621814318891911ea0dac445827c8fb319f41b78c63101a24d489b8af080930fb402488ad0ab71d843d887370b52240441088ff1e7e15e4219855b0bff42243ec455b97a249bc60544338b52240447f85790b2e0ddc401875d1ba63b343f687f10f1e1b0c0648e7102ee10cc2ad84211781012645685ff060a16a4480882107da15e402487d98f2244e43ec40498b52240424f8741164a04342d489031b0224d433e836f12023c641f6852b0af2313c57884c91f0a03cc07a82e50c9a01247c3918105160a2410d82190ba6071c0e281a7041101260a98173014602cc056893100921cfc7c5911d0585012624f85a91216211c48188db11fe3cfc086852b0b2e1dac3b388f3025a49a4302804921da002605e80088bff0fb432085ff115b1c6c5b745ff8baa19f418285a912063604480810d0bfe1f6648088210a5615e43c887b50cfe1f622ffc49f126a1d0459286950ec21ec439b8c4f15e2403c0d483ad0bfd19f640183b681730fb433e89b708f60f041d68f5d0b1e15e429585ad11fe3cfc3b08f1501720d3c1a0873521a6327c3838803115a1fb205cc58f1eba11ec1d683c11e2a0f0c2bc852b0b5a240445988ff1e7e02e45f1908924360d545a28b8a8173163c218815302e649ec406872b0f461f4434c80b92276488293dc7610e6a434c385927a9e2b15e429585ad120222cc47f8f3f0ec21ec439a90d30e161c1c78a8be3068249ea78ad08924362fdc1aa8f14a4f7054c0b9832301460d547ea85571dc919f633e899ea2430d2c1d5467d8af214ac2d688ff1e7e19f45fa834f22421c4c88183dd17ee42245f1512197ea15e429585ad1206236c47f8f3f0f6e49ec5f1921b06aa2d168828b8c8f6f14ac3a191210ed519f62bc852b0b5a19f49378bec8cfb49f448088210cfa0cac1a0834b0f6e19fc5a2527d8e362fb233ec901104214ac2bc927d0f221ed433f867ca4fb2f8c93dc761237e10dc5fb467d8cfa1f6289cc67d0f6940463ca91388d171a2c2e943b38b46200c1b987a91e1e01e42ba86bb0d8610ba185c5790a5616b4480882120220ecc812830aa44b48943e8409780d2025a89cc33123350c2e2bc852b0b5a240441088ff10ea165c38d900f200e1e4430583b108660c2c3ecc90311b6240441088ff10ea1d0c3c8860b0ed61d9c3ec833505ba180c89c50118e3619fc8084f4785963d1a1d9c71b076549e61b99068a4ef1b0c3ce87eb0d0e1f4293ac67f0152110264fcc6f150223f464f48ad86aa486c5bd43dd901a2b221b5c8ad0152038402483dd01820daa21bc80306e60eaa04bc52b0af2126415689031b02234478d83af1c0e0ffc3b28501012d0ece3c8852b0af2165c2d6900f24de1ae448083b31e3220842198f850f6a051c33f8335086e03da3b8c5371c4510ce4108f190b02149438d84d908661dc278dc499075e3c6c15652738fe615bc240848507be131a03cc5a30f523cd4192403f80f200fa938c71b189149be2c0852b0b5a1324807871b1202208447f859d0b02052c3ca855b086710cc3da526d80a207423a0c8211166160433f8740a4d7434c39a828b06452d0624f8b40a48b14ec9225269821a03c4096882aa4cf14cc09b876f00c2188410652659b8e1f6a931c9c705aa2fc2930cee71bba1c7292fc2db137949761388994a41b04347d04e9f86ba0d646384a91a41a3a7c548525b865e186a92cc00b001a030a92bc27504de2b0a92ac421018205e48318468a49f3cfc43a924ea4a704341b0900712b6257c6c092528c3b0d8430e85591071494e32e845501aa05fa462c10f026a2314429855910ea2102865c54b219549460808107002d493e1b0924da05e15647ea524b86b2043490d8f0108a9492679f887502fa156481752478a660b6c3b752358c72190c4934ebb98321c6c6094eb9a3a214ec7b59244822f045c0774ea3984a1acc60f4e759cea3ae426b8eba9d3f0d6491a4d9384de2cc2186ce9f1d460c347614d919b26364428e4771899215f446447698ed213d43b85245820a3d3a8bdc57d22f5)))) (q (q (q (ReplayFast.packedGroup 6 0x208483f518785aa2f92823c4a10182411a8c0c673087d00ce29a8033193d45de1398b32a2a302a472d513b90020eda636cc6d16c918763a1861c98db2d9c13d8c6ca2431c4c4a34c6d98da44847db8b72a2432d9c925806916d1411e35991a711d2239c434895d02f2156482344038942100a7a7c1671e9d100e1d7840298db2d9c8908c6d181244ec9254bd984f62f6289dc58904f601a462d910b185131b68908c6c9b9f0b6c299874306c2373a89cc361174144ce0568930a2432d9c16d925b16c90c7e40086c3096a0c7c2dc44f98b3a13e288ec89110021faa27cc4210182123492a817909f22324430510b90023d121d0c40307420eb4389923a874314cc0348629026e0e843b450ed8c9a1be2867c2291d1143161988bf8a14b1e443ca8caa9e6b3cd4190508d8e8e0b3c3b546278c4e423244ac2db11b6360444a8fbf1de22d6422a82a505521c1407482871ed2078a7c3c5611f0d414638d87b8a06f03040bc9063234d3bfe3d183490b2a1fdc77f8ac8a04b0ecc808c175033105a63a18595021a14cc808893d10a61dac09a871301e205a43e950119e7e21d49264ff78fee0eda7f6c79d0fee46927eecf0707c605442ba4f878ae605ca78ac0350365032e49880ca9e1f0b6c92d4f0198c63b3638d8c4e9d971214375847e9bbb024402680c2931701ac4c5403d807a4292372c6e50fd5374e8e783c8963709e458d4dcf8ed624f479f887520a23f522e5c5c90b961eba6dfc03702e505a62c784ef1eba05a48674cdb8ebe1d6477941c9a1a615d202dc1c90396016c21a4c9f8a6a35ec7b58b4e993710344a483cc98db04346048fed18c51fe6141832287c7028411240cb87c6032a354c5cb0d5111163fc87d0887f10fc2a48444968b2d141b3836319352d1666d836918d9251e77889472139165e3fc85969677102c7fb48c58a4a3e12445c7090f5d2226026807c8bff09e4574411d857e0b1c08e829284130824936820e87bb17e401b83d08767065c5b8436b821a43aa185c75d0fe105a62f985f509dd006e00d8b7302d20dac1ee801b02d20dac07883b306150f7607883b3052e17fc27640a5900602921d9c1150b520b546ee91bc86d727145b9801b02d20dac08a874701e214cc16a83b311160f74444488b852e17fa444c8891ae517fe1a0880306e645da1d9c16905aa14cc5b9801b06d603c42ff83dd076517fe16a81150e8e46f47c888530e263cfc881909d19b10ece16a811519b6427478091bc876317dc0da436b938a03c4218836b0762054c1a082d50a664664267858f0766315c1eec36911890ec63a382d5022a3e421b5c0f105aa14cc8ce8c0282d32dcc00d8b71133a16a448188db076205a42ff8bf507ba4434389836a8bff14ac07885a91206360477382dd06820dbc5bb880d226e2b2a0b4c3b116c614ac07885a912023c642bc8f8511162dbc29580f10b52240c6c08ee705ba2b2c0b4834106de041c29580f10b52240c6c08ee702a604340998061059601a42ff8b690e2614dc32688fb041e08341e081c5038606d40ab9251114f0864192488b8cfa2de21d8c52b01e216a44818d811dce0b2c47f8f3f11160ec45fa8be3101a0d3c899921a876316a44818d8111fe21d479f83b0911714ac07885a91206360477382cb1202208447f8f3f021a15e444588a711fb3fb45f148a797c62fdc90d901110060d548908b2e91170434445889b9fda2d92445c52b01e216a44818d811dce0b7447f81391e7e04345bc880306ee1d743f886af0d86059c89b8ae5093e425a444cf910e260f720d9c5fb03651f6616583aa8f9b218c88540a58d8602923dbce99047a39fa3a0c74116351dc6431876d9b0224d23a0d1511269165e3ce87d0899706dc93343f38b1e15d200dc01b16e10ce63a1920c82ef16841ef80ca8093163c021d18b1e9d006e5b980490036259c0218f3314c9010e021810f05aa1d1c2bc8a73093e16a487d880d069e23fc4818a391126236c6c082f124ce0eac0db83550551010e08782d50b5244c44818a6b0b1e1dc200dc04916e626740bb852b05aa16a44818d811dce408400d88db1de21c4c7df85d90e8e045447f8f3f0af23d6c2cb804306720fcc47984c9099613343e64339a13a0ce465a83dd1a790ce68818bb4808716a448182d5022a23fc79f909d027215e42958f5b0086163c711850b1e662fec7ee8c2a82ef16a448188db1de21c4c14b876107da3d748df852b05aa16a448188db1de23efc3a3811511fe3cfc84e81390af23d6c0218177069e0d0460441778e2605dc63183dd181505de2ec852b0af2165c4018eab1b7e0ce447988a90c0a127c87d91b2808714ac16a8d811dce408484e88db022a3fc46008043189e0d540bb40a5851a02942b7842b0c8240da2adc3731e1d0c2e29585790ed905de24f88031e1e1abc36190971781012652380491339025e453889a80932dcc5b185a91206360447f88751e7e240408680490a56025c0bb830b07620d041b7855b021a01a409b82cb075620345bb455b985224d4406913715c10c2e24f830b0b5223fc79f8b79086742245b24177893e15e42cb843106ee200c3ae87ed0fe21e3c36184bf0192373c7658e6f02ee23242108b6c8617163c33e83050b52240c6c088d1120215e45b4883b16f22084034903b0c161d044448334812f16a44818d8111fe) (ReplayFast.packedGroup 6 0x51c7bb87150e320db67a68ffb11620194810836ca5d7164c05b86a104d217f42314f779eee1d9a5cdc425095643325c3cb9b213a2e1a974c1930a563e3c88191050e260d545b984a90b6223fc4818f3f11b64b6c4d092e79de22dea962c4250b2a1a8c05b87d10ca2118425592c4a5cb165434b8425095e3c2c8f1846102d6216c8e78fd0a0eb219479f88e711fe41d423452e38b42478c71052e185963b9a96fc179021a26d296ec56f08c212e4962c5730ade4b140b952d9a20a0d547c7852b25b63cfc47f8b4125b14b6e84e921b133d4b663ce885b088a1a1c05c8bb8a1431fac3f686af06aa439c0be854d0aae0ab4850846aa5a712542bc82ad11fe3cfc09c92d2a5af052c24a852b022a42741b1915d10b2304c9518c0ca1bf478486f504d895e10948f185a107be41347108693077a3c2a710c5d302ae3882496c495018224b487388ff02f21534156492d81823cfc09c817f125a425a96ac75d06ee1fc2969c4210182427a892c75d224a2f1a91ac59324694b462c98487092a12946af8d3d084a48d61dd908b02ca1172893d0e7224d454e0bc90970a9a04e447f85aaa24f052c0bc810d13650a363488517051a02e2873c8651e7e239c47f90e6a1d30ddc3ae87f10d861afc3f6856f0ac2121c24a84a521d2454c694428d895e15bc36191e3051a1bec37e8693246a1952348c425095e449a20ecac91fda1f4496886910b9e13443858f3508394b463e887cf0d221ce277cc1190a760f1428e87591df14b3e1f2851ca59b1e743fb885a8fdf1fbc3f643d18bea0f42965cd150672329a964c9bb05ba2b7a960c35d258142d63ae90b4a58f301462e920718914b16231803b09c9497692e89aea3fb128c2d8482d927a20b44a250bb987242ec62750d791fe47627b5c35923f924762748f6b12392c2e1d98b0a880f101c28e50d5a1aa22da7e6c7431f9a1dbc2a590d69f9b1d0c7e652c385b20b6c4c1488f911e486a960c36117194afe29588b5116e20b643a88ef10594af61d98c3097cf0b3c5f34e9f86c23a7a95dc35906c232d295cc23d0da918261d989fe83bb077430452b781763c4a7d9c7f70f3a3eca95ac3d509120ffa20ac3d3082923a6474886902f123ae47584d8a5671d741be889121a14ac61b18deca0ff15ec2958175003619dc24e82ad20fe2402957d0070ef31de495252ad82ea4a2e00d8c32a4c304347818178a2ab0cc43dd4ded8af637b285cc57b24c13da60268016926714948aa4849821a04544ed482da31240ba129d0b908b9060e0c182531fd5171622890c2854b17144994287894a0ffa0efc57f0e3622920dfc08d0a564a4448188db11fe224c79f8747059e0d7408a82a525363bbc154876f02fe1c540a380470c0e077c1438f69037d0236416808c89df0f14277408d8a564a44480882111fe228479f857b02960d641978795114a48fc40f831102fa0c3c3dd87150cb604440468285045e4a2a07bc84901ed4aae0a590bea55302ec0be529780ae030a18fc31f0d8612d42af856108fa145c3f5524f8a560d843a1810d249e371c47f92971df94a9e2959290a54b15fc46252a387764742950c50f0ae94a7e1dd8416a53b15fc452529985b6186a416c2cf1059225e0608c3a81970f0c0659250854b1d1c08a82a5112e23bc32e9298a537423449e89451e7e23bc94cceef252f15342d6529586a64a4e34d80b708c14a462bd85aca2f314ac8bc46eb876e1bac40e528f8272425a82ec4f720b94a361b08ef6a5171e0410b52898cfe02a48659024a34f2db424f80c1234d4a1e1b08b78a0030b3c16d89b68917122c80051678a560b3c8b352858d8649ba1d9c3b3032a2dc2941c35906ba2f8a90bc369242d3ae61d78c0c874310841d04bc397a61b0c5e14dbfa3a23ae42c781051b7d4a063af8fe4a44b03042109224a4ff089c049527b8b1e14ec75c8949028549c61a281728dd7205c375926f8eba0df4868526d8bea0f228cdc595233549ae08c82eb0285499e2268324a4cb0d447f6525b8f3a1fdc1c187eca4a7311c38d8c54a49b046403d82eb1e3d466e0a9834902e540962c083332335100e2c088a487670ecc201902487fb14bc2be83af09b21d941fe4d7b818226a24abc5350b12255c6bd524b901612d449b524786923c32258c53d096216e2912c17f20c60e82910c671085d437e0ab857484ab02fc12a504386c2401a4cdc9ef068a266a27dc0c1084216042ce814b06b21e540be84f910c213ec4644c6d872205f2201c12f13390e86246846882d3126c21090de825f2d9c13d8589025e05a48858b7282d304bc5b382db18da0434299876102d20bf491084a116d2100c82183a1170548862c48b7305b605d4400831f019239948dec0c116d905a613d8168a33b19b479a844d0442133c8c781729df722b45bb48d98a6a35ea22ad27118b505a61db880116e504be5b3827b02d20fb45b382db18da0c140868b790e860d847c992531b9e1874927826f067624f442988a9248e115409785d901aa18c40bf86031df5110e2aa844282d32d9c13d8c6d233a1e8c1a48b6705b6054c086858908622de41b08dcf249e05a4389885311b22b243e9845516b2202c339806901be036421f84d71a5946ce40591a4a33b2d9c086919d18c6493c614885300d211528ced25316f146661998b42a31709bc5a1507f9166)) (q (ReplayFast.packedGroup 6 0x387c8478132838f139c1e181c681eb2de4079c10d113500261da8b7716de0d042ca810d1dc2240c485884711a2236c47f8f3f095214ac2ce84c906da1d0c47982071c3e3ff43b5876701ea03cc9348623018202fc00442079dc214ac3b08f3b1206360449a871315960d040a9836f0f460c8c14583250b2a064c3e9917307b2466c77981c5040d0f6633391730442463c8cd43b59dc223fc79f843306d9081e0788fe1231e03ac099801700c200e4103436d807e2de20d5c59303550a9e2c986a31f9e47520d5c57102c2118a0a4c59301e2059486d9008819f164c0788165225a136a065cb971f3d01e62bd852b09923e1480788f3004e176c30283ef0c620ed4032c8bf123500fe0c9803f1339018e1398b24807f064c1c785a702924ab40318149021a14ac6a492911206236c0678193007e06ac7788be8807f00fc267837302a60d042c780790f520c942d185750ce210bc29592911206236c46884a91c3e04348b281930eba42d414586c50356307406583c108f500fe01f810d032606ac617403f8a564a4448188db11a212a470f8ef11b02043449a89011e3215ec0c98f85201e03c41d6803f03562fa201fc52b0f520dcc948890311b6019447f81391e7e054c1a0832522ca064c3ae90b505160a243578f9f04e62c9410c81ab15c63e2c153803e835714ac9488901104215ec1c785a70cee41fc3da8559215d00fe60e8c2d002e1b140d5803e854f02cc00b406585960ea43b5873f0fd9018e0a48193071e169c9568d49029204342959291120a24bc4818d81019e0d041b9916504fe12a403188ad16c6133c1b981530682163c03c87a9064a168c2ba8671085e0edc85a83a90d5e11e42388f370eca189c36f40638e36043429592911206360446d88ff11263cfc2ce8f330e8e0b547df9021054e42e40f1862300c6019443b887b109603ec266814711e605e40608832829314ac6a492911206236c47f81391e7e033c0a987a90b46064c2c98a1119060524778836d1926133c2ba84251916125483784ff24c61daa1b6c593021a14ac948890311b6240441088ff02723cfc2bd87a902a6168c25483d9099e15d421283db0182425c837817909fe0db21edc8db1de22faa1eccef117d90db62ac8f768293033c6418a111a921c4c0a48bf118923ccc48b8c2482931c6438a87130b2614ac94889031b02043449a88db11fe04e44498f3f06820dcc8b2827f0f52054c18285a30fae064c1c784a90996133c48b8575084a3504060909720de0f6c1ec86b102fe05e40a4814706d9350660f8f3317d5132e3b0927d237e132c5734c83942214ac6a492911206236c4808f190af6033c0a983411f0a3fc407891d5164a09cc5f84a118a56352494889031b02043449a88ff02723cfc067815306821ea41b9832522ca44340c9876102ea0edc85a828b07521abc7cf8c8314223fec7fa8d411aa13fd629592911206234446d84a91c3e09cc7fa4ffba2ca0a2c3d490b50eba164c0a983250b46133c03c8575084a3c9c163850d024649440244ff582a60d043d48373064a064c592821923aa3f840618c3b1e263082508c5930a564a444808f190af6168c7c280f11421320e38d8c829f3f125484b4c83a2ca0a2c3d490b50eba164c0a983250b463e7c26780790aea10945728f8b24a2320a7cfcd4118753d36060909889971d1c16a84cb054d3cde7fd8e629a93033c8868b769a83164c2d184250d8a4bac8ce4c838b26054c1928a11a3aa4672458c2dd2269033e0c980cf133918a61bb899e819f2d9431480cf1162486c1aa910516ed22c64318f3f11b623fc2d48ee11a923e3c8818ff51905033e3148193071e169c0ba928b16ca052c086852b252223fc79f8179120636042bd89011042241449788b31bda0d543ca88b10c52169c25480cf0f6a189e33b8b6a819f02ec5b5919f0cee0cac31386af24e6145c242855f083e15c422080a3019e3e7c0b946278cee1b7c06a90388227140c08981110c4e1d9a458c62903260e3c29585a702ea22c40a58f4d0036350450884950182043479b4ffb81aa04da7a6c52b095216c447f8f3f0296064c7a6852b13824b4c4df4f4d8296043465bd1bd02f122c61c785a702ea22c400d8cbc91631f5c29584a90b62240c46d89a111622e7c7c791030e264b9a458c57b0a5612a42d889031b02236c480882111fe04e479f838f17fe030408681790ab222c43da8677196e41bc84b84ff1eed22c60868179028e05240bf87150e322ffc837909707b60f64358836c8c53064c9748b731162267429584a90b6223fc79f814b1206360446888db021a05e405d80c116da3c4c7fd8bb500d218a470f8e071e993fee29584a90b62240c6c088d111b63fec5b48e1f80d2387a7fdc71b1e9b164c5b48069026603c481d8b6e9163064c45889a0972f140423648b18fae0e3c4588ffb173e043429584a90b62240c6c088d111b6164c5c880690c5204cc200901b01e213fc7a68b96a5db49a40994ffb884a043429584a90b6223fc79f84ab1e262e6c05d86af02f205142a68559173e14ac25485b1120a24bc48088210b2609cc592834b016e475423080f10ce642e43da87650dbd22c629584a90b62240c6c088db1202208447f81391e7e2e7c2bd88b117293d3681d876691630434060906f212e05e40bf84ff07b60f6435885590292) (ReplayFast.packedGroup 6 0x19749544879a3362b2407887132309217e1a892c4909711e462248339a1a1294415d1d1077633c240ac4a5095233b23ecc49519fd185e3f584270c2e1b2a3b7c46308be109426246e58de21b923b4c7691d6e0fe40a08e2a80e349148e883c521a6081a02fc1190e4601c40e1850900bd1c8e038926a8e3315ec30547158c323c9c77a85d3084a1f4c2fc8462822f0a2408b46df82a605ac05b92668d6f00242d390108d63164c339869b0f762ccc19590c502a605ca33ec8d111b614ec7e04415802e0cac7af427780e6005a05fc5930a5602fc20a8ff3067606fc8b3929b04ee316c195871318ba09bc3ce8b3d0d461f4a313cef11375188e25485b0867700245b34277859e14ac1ae9167037e1d1c13b8271055216b42d8854d0dba217c77742a98e8e045447f89031e7e224c46d909d02fe0aa43b7833b008e181c43c88a88c0b054c9384603821a2d622adcc771666319463d83310cf214563ca857b25221ad43dd4415882a02fc13d8bf08897164c26791d1248a0f14228844b21a637442ba44d98aee1362266c42525421212169c7950cf2455207fc4a9092a322a05fc593001214ac2d3817505a61a5c26680bf1fe6459c94d832b0e264b343e987a3033249146279115181502fe05f82d3099a2fdc2ad92cc817f133416981750b4e00240cc80ff0d2e164c05f85150c062fb42bb910917c5180e08281730ab70d44273451586c214ac0a2857123d211842578bea817f1d0c16984cd02ea169c004819901fe14ac0b2816b017e491484587130a2a24f447f876b0b6212945f3451590ea490c5bd40bfa59a3a7c34b85930a56145415380b723aa1c4c2b880bf1fa6118228ad2cd1d3e1a5c29585151dda23fc05f88750e2640bc3c787d28a2b09bc5a440ff85a605d42d380090332164c34b87a306921f4c96681530a2a466c07f8283243914562ad84cc817f23fc28a80bf2491156e05b84e68a2b1d0c36788ff1202240c79f887524923c6446d902f0fbe02ec06080bd0ece15642a587990d5e180c35b817b1252044423d8c8909b213740138722899b002420a8ff305a605d42d38199099a306c92d85170d221d1c5fc92d7182113367f98349259a306a169cb7705a606fc16984cd011a2f8a266c52b25220b4c4808f190af605d42d380090332054c2738345099a4752273c26f165d13360788105118a2fb2169c52b252223fc79f8009099a0b4c3a38be4899b2f9484e8bf885a714ac94888ff02723cfc0ba85a7001206643678593086216740a98415022a0b4c60981052116303423c84a5216e304220ac00917c90f0e21284af08c1081e2c984cf04264742080c127033103ce6788479091e341203cc9a1240e26aa00dc95f094a23bc2d8400987b600240c980790b4e0e3c0ba86cf00362daa03cc10100f20d3c004880d10b61e8c079407980120404079810d0a562ddc94888ff1206242c79f8d81108e24d403c83c302a6164c1a0908b021a11e45b48b6d00d2081a1e1d2911206360447f81391e7e054c2c9810d01e204cc030806908f210541e18b68882b2b945708495018224ac25c83bb0a6e105203cc1010e862ddc086859d00121b3c2d38193071e05d400d807916dd132e05d847b884a44f203cc52b2522240c46d89011e3223fc38d87670ed60b7403c4479899e168421284af23c6437a169c52b2522240c46d89011e3223fc38d82d2820304041ed44338b423e52216c495018204e479f85590aaa427a1f7c3c709d10b4e16980790ecd0f6e0c9899c878712e4326929e820304045bc43b59f0a313a1b6c5a1084a12bc8f18f0b0d261a247104207892a030441541c79dda16c49688d6a8203169c0c9838f02ea0024367801b020216541a7910d259a081c5c941018202002440185a703260e3c0ba86cf003614ac3b081c7076a0f0c1a092790a161d5c1b68436878700242d38193071e05d4367801b0202071c5b243b5900604342958c0902a60d043d4837324f2156c8b283250eae1abc36186bb05223b7449680151a86475411041c78296071c6f6828d86c62d8a0e3c14b100614ac3b081c7051a2e2c1b191e918850db616591bf217203c40244207a20a0d54401852b029647a496c41c78a563214799814b190a34841b180a523d2350a080c009100604342d38193071e05d4367801b0a5619f43ae83771f1e1fc435786c30202071c94885b121d233020e3c10d11fe3cfc09c8f9f17fd040640183770eba1fc436186af1f1e14ac0e38101177d071e295929111fe3cfc09c8f9f16d9040640183770eba1fc43578f8f224a43a40609126801300245b940f5884a12ac91a40e7894a01a47f74009832600244ce403f8182426a004c0090af600fc3b085a70f622054254810d0a564a444818d8111a2236c480882111fe21d45bc890d200e43cc1aa871b16de163c1038b6516d20d04389852b1eba03c43ec90b8801300fc0048b791fe62d8a004c52b021a00242c784a91dc2240c46d88d11b02081c49a803f01ea039c5bc8b69021a2b2c1b7834102a6163c26782e516d62ddc82387a316da0c8c2d0828b051215d4216842b038d039e295810d0b1e12a4770890311b623446c0820711fe04e479f8b790e862da40a9858f099e04341e185372116245c1dd80f102021c4c099876700c2188420c83d30a2a0f7c073906f188610a4915420780d2))) (q (q (ReplayFast.packedGroup 6 0xedc3ae837d21a21b8c230856908be1aec3d481531dda4a442d181730c0a0c54194828b2566146c1de8fdf1a6119f62d38009017e017c3b0867d103a0edc5b247238b2602dc350846108c60ef4262467d92023c6405f81750b4e00240cc805f06761d8433e80f102ca04140b3815f0e6e1c8c3888c01254a30223b4c69b08c2109c1f182648e231a6c3ae87a90dd61c4422f92b30bfa09a2391c7611b261ae63ae85a30b260edc1be87a90dd6434419286e31e6a15a4230467d82ea169c004819900be0cec05f85930cfa1ae40b98723068a2d92391c59302e61d742d187610b4e0d4c1db837d0f521bac86886e308c2117c2b48429075a0c84194828b0a362dbc8078b768d73054c5b2467d816e364c316c75d06fa1ea436f90d08a3714ec02444a389522f32247d1d5076309ec13bc26f1655044e13d8cce80e31a6c230405f96f2044c038833b00121d842d3805f1036071c13d92c6838f164c0a987a306922b243e891cb0d1a1a8c39c84d10e160c9c1108f3522e6003404d85a11b1a36541d88d9d1651017e19d807100be1d0c29581c711fe3bb42d88c01094a125447b8c21256e30ea0e3c3610e8614ac43a9249205e490c3ef80bb0ab21abc8f4847b17fd017e05f833b0d6e01c4089869706c21d0c2c9852b0f460d243e9871300be16b477685b10a961f6c4ad88db0ed61d9c1658621038e1294610405f8b260d2434b87a30fa61c4c1b087430a5605d447f8901120621d49248f1911b61f7c05d876b0d5e0b6423d8ad300be03c48c2889680bf054c08b919b015e02d402f8016838f12e47b181c70276243c41241c782a6046408b919b1e3e02d413b411380e20cec29581c702260ed44808f1918c60234247827b19c1123e2bd8593189e317446280f104e22d0c05b86048227164c295874306c23bdc14388ff10ea492481792430fbe02ec3c786af022611543598c430b421094242850f0aea054c604411386c214ac3a18ef7050e23fc79f8875205e15640bd87990f2e240c46d89011e32492462d8c4d017a1e3426c802702250a1e77685b10952358a0e3c0710676071c78082870a5601c419d86b70ec2169c0048817038e0ed448188db12023c6447f873718c6129476d84af02723cfc2958c4f188a1364060842d0ed2146c35c855718d90a1e29580710676071c1da8f01050d0ed69488eed1ad50a1e05f833b0d6e01c43b085a70012205c0e389011206236c1438c63011a302a143c7610e6e3c6408c85930a56054c615854509723b6c247857b050e493407883b4891f12548268d5e850f3b6c6ea852b050e1cfc484849518890a1e3b582d915e1071e295874306c23bdc1438fdf06c21d0c0e342878a561d0c1b08ef7050e16b477685b10a9a152c69884950fb635544af842510f640a2143c3610a561d0c77b81c791fe21d492487df01761abc23d80c1188501c605f86b702320cec29592a300e2071c1438c2b1fbe4a8c9228713038e04641438c2b23a20eb4481848f18b90a1e8e883ad248a1c4c082853b0a560d841438fdf06c2226a143d2a30a560a1c2d8844b89523092143c7432546041447f8875205e490c3ef878f1d462fec2d081530393081c8cd41c7a3a20eb492287132546041429d852b038e0a1c0e4929123fa35da0e4c53b020a4a8c922871323a20eb40e385f9099e164c3b088ff12063cfc09c844b091e35dc6ad808d0b42109467081530391123e25190c8850f14ec08292a3248a1c4c8e883ad1856071e295874306c23bdc0e385b1094a12a469b41c78a561d0c1b08ef7023223fc4818f3f10ea236c468902f0ed61564165817b028614040308287176901c635b833b017e14ac038848f0b6212940e392a31855123e05f833b0d6e01c40e3869723a20eb492285f90e264a8c08284cf0b2623fc4818f3f027230ac2258c450b42109425791e308c20584830444b91a2236c29d81190a56123c1ea83ff00c2050c165905d20d9071e92291d1075a1c4c95181050a760464295874306c2112c2d685b10a9a152c24387db12b6257c46d865d0ed605f416c84a523a20f1c92285f92546041429d84cf15c2071c39185a1084a478c78e906088970d843a1852b11fe240c79f88752492236c468902f0fbe02ec3b585590d5e0b2c0bd847b028614040308287038f030460f40718d6e0cec05f852b112601c494881c680e30cec35b81052546491438991d1017e224c45683c7099e164c45f8071089624142d08425095e1184344888b0aea05440a7801707ce3be2225c90311a247441d692450e26041429d85930a56123c1ea88f30cfa0ffc195862d00c205cc93581451ed647a2038c8bf06761adc08292a3248a1c4c05f8893115a1d842d38009102e05842258071120b33340468d5e917f0cec35b81052546491438991d1017e224c45683ad0b26054c45f8173065611e462288f39206234447f853b0a56123c1ea867d07fe18b4030926b164610b435c48bf82a60cec35b81052546491438980bf112622b43b085a70012205c2258bc900e31684038444b891e112a456c5930a5634f4948808d11fe32d40a984791a5610b435c832b066647545a94893a3a20eb49228713020a14ec08c852b06c2224c7ef889b8a561d0c47f89031e7e21d446d88d1205e1dac2ac82cb02f6050c2808061050d224e295874306c23bdc9518c2890f7) (ReplayFast.packedGroup 6 0xcee0ba85a70332002419d834106de2dd420ec81105d20eaa1fec5a1084a12bc8f182d91c4218fc349815b06eb17e422d433b867623fc4ce852d25222dda19dcf3f10ea2d8c4708b78865315ec4e5431581824052175d04d08f234ba16cc7ad0d7a017a167c8751e7e23845e442a782723cfc060817f02fa14047ff41bf821a05fa0bdc8751e7e23845ef40bf8a5a4a4202fc5a1084a12bc950873c80130cec046800900be14ac05f81510eba1e743fb87eb0d5e1b0c5b585790b5a23fc09c91a6817f1ec42958b6b0af216b405f8b6282a309ec5b9407b82a60d243ce85a30b2a1fdc77f841c8037461c4dd400996f205ec19d808d0b2a017c004852b0ec2169c3a18361257e0ca400d8151054e1dac1cc8713065601ec2bc85ad221223fc43a902f0f1e1f3c3e9881b0d32364a03dc05f067605ec0a887430a560d84194801b054e1dac38992451fe600240ba8be9037e0bac03d924d02ca0e2470280d91c8d0a9e1538579055344245b242a79fe60c545fe8105221201d62bb8c2e80370cec1b08329257e1d0c0bd808d0b2a017c29580750ed60e64389832b02a2491400d85790b5a23fc43a902f0f1e0b3a0a8d24f123226fa03ac33b06c20ca43a1817b00be14ac15382a902a2006c2bc849f0b5a44244aa890112062fec60085591e32234403a401b97fa481c00d4151820a0542154cff30216046447e42a7a49e2464154417b867602342ca805f001214ac3b085a702a61e8c1a482a70d6e05ec40d8ac90fa219cc2f982d906ea30e439c85790e161aa42d683271202095c78c8879189d0dd629591d1020a0eb48cd80a306ea15e42d689011166127c21f437584f6352a16cc52b0ec2169c40d8ac90e264a6c3d1859506921f442f986730a8a054c0ba874306c20ca43b582cb05b21ce426887070e161aa419383230432095c1c5920b23360464162851d00ba209216cc52b23a204141d6919b062a028c2bc85ad11fe240443a88b3088640ba0bdcb790d6e0a9c04683490f460cec2ca805f0a561d0c1b08ff306522dac2bc85ad11fe21d492487df01761abc788817b1f9a1dac31087130fa61a641fe925705d601ec1078745249905ee295805f011a0cec35b82a706ea2dac2bc85ad11fe3cfc1b08875205e15640bd810b0e861f7c357924901763c444808f1906921e8c2ca82cb05b22b4c03d864d1e3e03c40b28b6f10f2461426d8713075a1f4c378841687fb03045f5437586c20ca47f987430a5649148e881050e260eb48cd80a30ed60c542bc85ad11fe240443a88b3205e155477243298a5620b218ac2d917d2493457142a985b626fa153c08d0676017c35b834902a636fc3d185950a562dac2bc85ad120222cc15482a7059f14ac2bc85ad1206236c48088b311fe21d43a18361249240bc3b587130fa619cc24f80d121950aa629585790b5a240c46889011e3222cc47f8875093e0a9c1b0902f0ab2475c5b783fd16d10a9e2bc83490f4616546278c2b217612641d78f1b01e21c4c8cd87d3014646020dfc1bf04ea2c420dfc1bf0aee442413a8afa837f09d4584401b8a5632e468d801b248502fe29580be829f19040a7408d80be00245bb8b67037e02345b241bf96ce1d842d381bf054e1ea41db90b5103a1abc361852b252223fc09c91a716d50a9e295929111fe21d48218b78837f2d9c0df8b62817f0b3c1ae80bf22cd05469228f4724f5053e31b85d2817f09d413782a880eb475c1fe405f80be168c2c980090a56169c0ba8199062a1e741ba86b900ea0594082810302ce057c05f8eed0b62121c15384250aea118412984d10d3a1b145cd40bf81e20c1429589011e322dbc8c287130fa61a8c3a28337232a2c9203ac6b900be0c543ce80bf02ea169c004819902321d742d185930a5601d477685b1029e058c0a884250aea133c251415189461e742d18593099e491429d85750f8e185c28e414f8a5601d42d884871dda1ae418a80bf02ea169c004819900be1d742c9814f02e615c4230815109461a743ce92450e561f1436287ea82a3164c24381730ae21184346845d02321d742d3815109450a9e61d8493189105462b8856d0f3a168c29d83c70652147478e87eb07d21b2a0a7c52b00ea16c477686b900be0c543ce81750b4e00240cc85a302c2081c25140758d720cec18a807506a20ec203ac33b06ea0d640a588ff1e7e05f405d881f1206236c35c830500be0c540ba85a70012066405f85930a56123c0b985710cfa0ec4789814f02a215c428181190eba0a9c42f87131eae41743b382cb05b2183416291cd0fce070c242801700ea42a233ec7110cfa493435188bc891f0584247467d86b2052c33e471186b2052c47f8f3f02fa09d456946b986760dd41ac814b00be0c543ce80bf0eba4b347d987f706a21fac3618e150cfa3bb45b7467d91fe3cfc0be826f16510dd602f8315017e05d42d380090332046419d859306ea19f40b28167027a057c5b2837d8eba1e741be90b506460c9414582c70cda1c5233ec0bf00be0c545b2851b8c5a466a1bad2cd1fee0d446c943298b26491487887c508c10c5619d8315011a2dda18ac1750b4e00240cc805f017e14ac3b0867d25223bb42d88329076e0c5440e432999a212949518cb2862b16c4243875d0b4e054c1db837d0c5a4344371845f062a059c1ba87110d710c562c985b1090e)) (q (ReplayFast.packedGroup 6 0x23fc7768d55209a1bcc698490f9e922e2a3dfc17d02fe156427e46b182ea1ac447f8eed192a2adc3df46b19e9231ec2aac49506c20a9a103c1530b264a8c2aa82070d623d2447f8479118b34a4379c4a523b11ac623c8c8e840f081c1b0890511fe045c2a580c1092a40548ec8c80840f31ec67880f31e92435a039c2510326169c40b854702a6164c2bd82070eaa0bbc2b8807310961bcc44d85211dda240478c88ad01e2059426d86b1188922b617787550a8e054c2c986b90926231244dc4931aad1bce42582510326169c40b820700e615c417787550af6151c48780f102ca1bcc1b087910af6164c45e92910b5e13dc27a8529090e1f6c4af865d02fe02ec44d869b08c210945e0489b9136109445648bd86c21e4447f8f3f10ea13f43ee88bd1781243e1b087910d72243c2908eed251a23fc2818f3f10ea05fc3ee80bb0d5e11ec5b6490f86c21e444878915a52213dc27a85290fb6257c32e8bc102fe109405d88ac921f0d843c888ff1e7e21d427e87dd113622f60bf86af0995212e12887b983262d9a358c3ad084a12bc22e44938b42109425782d923c6388431f869306ea1e22039c251032615c417787550af6151c03984930d6203c40b28bd10de7148477688f112021c4c78c878909b61bcc376902c8d630bbc3aa857b0a8e1ae48cc86b11dda23fc480882124ae192c3c487130f711ac61378b60892715ec20ac361022f12542d782a711fd01ce12881930ae2306c12881930af6119c470890b108e240c468890110423c6447f813905de1d542a38ba70a4201cc078816511e2136c38983ad00ef1e2437986ed08bd01ce3c882ef0eaa04642bd854702a6169c08b81430d62124c039807708291ac6030857b0b262e8c25283d5018203841ff846901460eb420f86b108c515c60a98593248a041438986b908f222f42bd8b670ae212542d788ff120220848cc87b88ae320a41998b24840f09440c985a7102e054c2c982070f1e15bc3d683150ae213bc4258909231602dc34d86b908c2121c0a4490982a6164c6ab84af25c61a4c230826f016e2d82425c57b0b26212c43f8f5b1e92405429488ff017616bc2439293115b226c814826f1699226e1378b5690970d8442585211dda4a3447f85031e7e21d40bf87dd01761abc23d890c9097054c2c98c89095e4b8c349846104de02dc5a444ef975e13a62bd84ef16fa21fc82684e88ae309440c985a7102e081c3c783150ade164c2b88907109605942bd918b0dbe1a6c25c84609097462c35cc153068a47522b8c57b12110c560a98593248a04149518713062a15c4273884a8ae3054c2c985710d7215ec7ad8529181915c623c8c72862b15ec18a86df09cf15c405b84e68dbf30ac44d8bf689cf20a42738333251a14a459a431598360c545f2420784a2064c2d3881702ea081c1c586df019222b445b890d1922355c167884c921b2f0443f8b80916f05d41c5857b120e22dc77688ff092a0a9c1ae8b8c916f325c45b80c1092a0d7425c8e6a920f1e44909890d120e3bb2486c315170522b62bd890911591b7e0a98593084a12bc02f86e30dbe1182277c4ef19fd242647e846711c2241e47f8905892a0a9a47ed213175d23ce6878f4918e9238677687d90b5d139e3a684e6918b09bc5af48bf8a52148469148b7992e226c69948ad99fe341c277c87f18e513a663a920919d5081e128819302ea0e2c2c98153099e10cc12892450e2604142a38193117e491438992a30af62d9c9438207065622b441491db1855081e8e883c7254604142c9817323aa13a4103845709de372c6e68d9f116e370a45fc8bf02d630442b88c44917f054c2c991d508f222f659c8c112446311245bc24b169522b6480882111fe15ec3dcc42d0f7113a62c9817308a213a244dc115092a030429485e107aa23fc83a81391255225e2f084951a55224e31a86fe8e1b1c3476e488b8c961e2a43dcf3f10ea1f743ef8559246d21e6414871306c23bdc43c873f1f920e6243cc361116a22dc48a887511de462427e482d84ca1dd412f4825848e38da40ec7530f151f161d183228f7f030424a9015054e152c3ccc8ff0b5d1e5e1e7845e8ecf1e8c40491ac8e2b01a4582471190121efa383c63b0f1513be8c884ef03691bc63c887ba8d7311e468346b79a1611e468146a981b238c234ec069160d1a3626984d105211556631855518c119f63fd87511f721e0c32582f88c830d745ba8b630c6f1fec1db46178e261e32306c8ef252115c62c98173091e0cac38988288677214c6c08f3f12060cea2aac7a306923eaa2a2c853026d13661d684d884a3094400485a702ea06643808b748a7715ec2bb8d668887019c22143d991de197419dc71d0a9a3f52141c52d021a0da43a68f5b1b8e153477e425186761e8c1a481750b4e06640a9859300122dd440487bf12721f4435183d9164a0c94193836f05063e246d184d304a24652251c74d1df9124e4408543120d123e29c892086770cec0ba85a7033200244ce834102a60434296849311fe240c79f81391b022dd45b984a916f2123c56580670945123e086803f16da123c09980f123aa018a247c06100d22da42a1864f091d128e09980f123aa09e41398ac2892714b4770929118b50a1e9488286891f0f7c255841a88870b4409b443f821a242c42389031b0223fc79f92ed026d) (ReplayFast.packedGroup 6 0x133428780bb08ce1cf41aa848709d23bb437985af0b621ac469944e991fe3cfc43a817f02fa156427e84e489cf05241a487a31f56139c77684e9022e355c6a884ef895245a435885b089d30d845e844e796da23fc1a487a31f5624141b084e584f62f6a18ac14906921e8c7d581530b2605d4167c315059e3bb427281171aae32246a8874d022a45c48b444e586ba0d8464b42cf91fe13941678bea89cb23fc960890480bf00fc02e87a304a2064c0a985930b4e132c219805f099e071e40d81c68997094400484cb1dda1bcc273836109c9139e6b492a31a75132e0048c4111fe24141b08bde89270d243d181530b2605d42658493062b0c542194493892623fc77686f309cb045c69392a31aa5045e0608495022e16c42a6854909e605f48318fba8927241424944cb86ba0d8464e44939aba3d24646403f80ba0d243d182510326054c2c9800902ea2eac7d58149007e16842198b9b099a144c288881501760c54177846706aa124c77691d919d5124e128819311fe3cfc43a817d02fe156428187db175d119e19282c701364a5a18ac68d243900fe0a483490f463eac01f88ff1dda23846848d0f19fe1f642a685490d6616c427b8314807f2e9409c8f3f092a2ea401f8bae882b34547a48c768293041427540779a164a8c677405d8292017403b8bd8862b0304474846a840f23149518d54829301742e140f38f52168c868835501e5017603b815100b903ce219850f099a1cf405d8487082901762bd805d001209440c9807716ea1d443d480cb029242d45d2859302a61ea4079414984a2064c02e807700122dd43a88149062a164c0a985a30f5215ec08a820701e62e6c2668815017610568fc85ae862b1ea42bd80cb1749081e02e87a9001209440c9807716ea1d442bd80cb02a6164c1aa87f3174a03ce21984cf174e03cc5d4414984a2064c5be40f38952164c0a987a90866134421286c504e62ccc35c86a10291032e0608495022e16bc1aa88ff0fe63cfc09c86af019501de02e87a902a6164c00480f300ee2f743a887fb21561abc5e381038fda0d540608495214213dc27990650aae450a03bc57b00ba01dc10382510b26054c2d187a90ea21fec85586bf217a151c18a9257016e1a6c35c8103027a42cc440863f0dd21e5a18ac6a72489081e2bd80770b26054c02e87a901e60024620857b0c82045a079c6c300bd01de02e87a904a2064c03b87510ff642ac83486c306aa045c5d240778012119c128405d84a200240c9805d16f201dc5ba80f30a8e169c40c81530b26081c08c875505de3f0c3c385ed0e262d9c4148333062a4534162861302ae1cec268843304f630fa18ac1050d7209ec59e4207862a054c20a820710fe2d8a103c7910af6081c24991690bc2324c69692b72029124e47f8f4917d9081e2bd8d51040e322220ad245020a4a8c38984e6862b0c542bd83fd10fe2df21fecd0911e612a43cc43158af64a8c40a85af11fe3d245f242eb878a434a103c4a902f73d243cc407780ee03ce5ec8c1880ef15ec20a8b6680bb01dc02e8be080e70f5483a405d80ba01dc0048c5e80bb09442a3807700e6064c0a985930012081c07981190eaa0bbc7e190bd0f0e220431a863f229a0b140e6801100a201747988157028605940b383270e7613442e8851d0442159434d846280ef01cc128819302a6164c004807702f60bac63085470eaa0bbc2b887870e26226c29088f101e20ff44568ba485d704642bd831517bd05ee1288077023201cc0c981530b2600240bd82eb0a8e1d541778fc30ae242f444087870c6a18fc389914d058a07341fe8051117e2e940a19291117a03c43c642eb801209440c9807300ee05ec3c881530b26124c17588ff1e7e21d423383610fba13f4357817f09963102233c193182d05ee08c857b02f60c562a3875505de3f0c2b887870c7e45341618355022d05ee2bd8415182d01de03982510326054c2c9800900ee119c0bd831509de139447f918b0d7204f41fe82cf192113960a985931dda355c21282d912110c560a98593099e0c543c78433188905ee64e8d5d08f20bac0bd88fe88cf05d423384e509d2032445b44e98af64a8c36f44e58af623f408b407780e609440c981530b2600243c8807709ca151c18a84e90a521ae4486813d07f914a61b087910a523bb448a452986c21e4447f88bd1e7e21d47a485210fba13f443c86af02fe0ccc05d847b168d139603b81530b26124c17588ff1e922fca175ceed2522354c29482ea8927054c2c984d5248a041438986b90d6e20a4199847916b501de3c88077062a241a03bc57b00ee0da408b4077882a31e2039c251032600242d3881700e6081c5f0825105de1d542a3819302a6164c07985550926243c2c981530a8e03c40b2810300ee1394324904d0f12185c6aa407786da35543c6871300ed139627283cf0c7e1e22487c54702320bbc0a985930286243c8268c42921f1d5448786b902a6164c1b6826f16b9243e8ef8031079e17e43c44493892634122aac251032603cc2aa8eed1a1a12541b085b10b5e1ac627b84f522e1155647f85550b8709440c98bac81e70bbc08c854702a6164c8e8810525460eb435c814308f2018462185c301e612548ec826f16a103ce67880f323b1170e47f890311a2155467880f30a52170a103c1530b26081c5f086b1121e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a49198af881731d443ff86910d8602e428487f10f4a0e7c356878a80e701e402e875102ea169c0cc87ff0a5a043416c83b510c63cfc6c088ff00e6150c18a846506ee0e7c3c5864f09b215ec2d58b13088603fa26ccb170886323a232c5430ea21ffc29687f10fda1e943d386cb0b8e18ec3c5878305963b9c805873a862b150c3a887ff0182125487390a10d5e1e943d387f1073e1e2c322863b0ba501ce1da8f3f11fe0b64296807309ca0ab42bd8bc680e73cfc47f849500e60c5415643b585b201e402e875102ea169c0cc87ff021a00fc23287510ffe0ed426c44658296427490d817906aa03043f887ed0f4e1192272c4a9094a3492232cb810d960ba4307861908ca1e2a16cc07902ea169c0cc805d059e0b641fec495094a307a16cc52d02ea169c0cc807900ba0b3c2728f3f11fe218c6c087ff055a15ec16c853907fa310c3a887ff0182439c35786ad0fe20e7c85944e582ea169c0cc807900ba0b3c3a887ff021a00fc272814b196d0b3e3a887ff0a8644ac25c82cf0c920e7c3c186ff0fda17cc88c44e5838e13665ca810d018205e40bf854d06aa16ac3f888ff0d5e4a3a143cf3f11fe0a1a266c4951881132e2bd85e0894700245ce4493a1221fc221fc3670296030424a843e891f18ec3c1443fa17e475c83a42d99e7e23fc16c84a500e644a46aa42d99a520b6469843fd8a7214b4394874f091e1e1c07892e085b312548944073894a0304039425189723eac34b856b0ace15bc2b9865111261cb4830407980ba01e412883fd087e273402e807904a20ff421f814b021a0b642498ee111fe3cfc0bc80c101763c4c5e444939aca3bb447f8f3f02f202ec0608f131ab50b66086814b01ea317477088ff1e7e0b6221fd1090f360d9c079857b0aee23fc08b843f138603d41dd91e5143910fe1ec8ee112be1f743578b9b1aa23564397891687fb05d42d3819900ba01e41288b7920e64424079857b0aee23fc37983fd1406274c50481c98a7207221fec0f311fe1bcc88485770af641cc0868ee11f4231fc6968d370e7e0ba429c88091fcd0ed62548495198d0bde33c8c0484ab02f412a41c990121cbc70e407980ba05d42d38199102201e447f8eed05ee0724167915f076a13dc27a852d1f4228921daceed252216c424a837d20e60ed49728d5686fb32549728c8883930bdc03c88ff0de63bb40ba85a70332017440881c9140634cc29683672522045c69892e51a45072637981c906fa442418ac57b18510bde03c88ff1dda01740ba85a7033200fc17b82cf22be334c4f3828318d50bde37983fd13c207242969291196501e602e81750b4e066479f831500f203cc84e82f722be2e3217bc2f71dda1bcc69942f7a13a052c408890311a226d4086852d05ee05e421284af017611fc5db8b8d0a12145c1e984a500d20ba482f878a80f30c5402e81750b4e066401f8079097219242a1843f084a478c7898b9b12a245ac35e83bd077e22241798d7d225510fe21f8eed13ce331429691fa887f12e40ba85a70332204421f89e501821254233c0c91cdd10fe086843f1e922e8221fc52d120636044808f19087e0b2c17982e9026e019c579443f8a861924408912b02b6145c3aa8713082613646354079862a00fc03c83fd9dda1bcc6574079807e0c541fe807913dd0ff601f81750b4e066402e831507fa12bc21288110b2610fc0b58bfb08ba094c25280690062389221fc52d021a20445c884a500d2039c21f8e25059602ec041847f0c96142482d43fd9342071c09c8f3f021a2fec85b8bfe862b3cfc0ba85a703320174128814b01e6427418a83fd01764b7a1fed1e1084a12bc8f18539102211ec35e8b8d0ba61ca470e437d8de6282c05f8d3c862b3cfc07989cd05ef052c08682d982f2030462242cf8a72204425c86490776422c20b84130a2e014c3c582f32385094601f8b64839320441a786970e5e19420e3c495094a32b2079c14b10ea3cfc3cd923880bf002401f8b9c80bb00245ba403f80ba00fc1a492cd04a2054c2c9884b01e6017c08c851b0c5a04f41be40f386921e8c2c987510fea2b243e887270d463bd436491ed05ee495a02fc05d007e054c3d1834904a2164c00481c70866134c268805f0d8e1b1477a91cb0fa61f9c3fc405f8b26054c02e87a30012094401f81c7086614442d1805f189615dc079811517e5071e2d1805f0f46071c625857701962f120e3c5a302a61e8c1a485930a221d5c3ad8ef50fa21f9419283231e6a3b7435c405f8f46054c08281c8807f017401f86af00be094416783490f46071c7d581490eaa0bbc0a9811905b20d54272887b11fe3bb42778c48838f09440c9805d00be0d243d181530b26169c0e384ca859f017c0a9805d0f460d2412881930b2600240ba84931f560524167405f807e1abc02e83490f4609440c9815300120c5408c8bab1f5605243aa82ef05b20d541dc805f175d0ee647f8eed174d017e43a87dd0fbe2e9c02f8ba885b30c9416386190771071e2128433099e071c34b84af05b20db43e985f925c50c5601f86af00ba1e8c1a48251032600245d58fab029223f45d7831511fe3bb41fe8c750a9a152c20ac11509450c5643a841511e61f743ef805f89521564281915c807f01741a487a304a2064c0a9859302ea00fc02f8fab02920c5408c875505de139c2d084331736) (ReplayFast.packedGroup 6 0x14fc2c485b8877311f424083e701850df62a3878686531cec8f3873485ef00bc3bf42d3848208f411f8e4e855b0ab41228824855b38ec1218e86843f10d48704217871e400477442078cde087a0e3c5950f460d243e8417d899e134439d4179a3460bf20a4c46d08d613fc8294117822e1f6c4ad895f0a0a19742a98180822f15642a88f3d0301044e0bf817d0a02140c2ab855908de3d0c3f041038f521faa07fc3571f05033e3a887fb217902f61a487a3222101e640683aa80ef0d841e3405f8012017c03c8077032600fc3798eed017a033c07991090af603fc0a483b881ff3bb441983bc819f33cc9518d0e817b32849518ca480ef064c3798eed00ed017e3dc805e8173164c35183510fa5017e480882111fe3cfc02f842500e600242d38175033201e4067909d0c5244144d880b90ffe1d443f889b3133e26bc87c857b05a602f44ca40cf80e600fc4d040bd86964baa02fc03f00be040c0678495094a12a408b80bd01fe10c47768179038e044c10341c786b2052c2ce857b0f2a0cbc94884f709e209bc40f886111462324188808f0cc2085a0bcc0bd1dda00fc02f8103019e125425284a9022e03fc0a58179040e05246ab8d511a4641cc40286491f860df20bcceed092a15ec1da88972546355a07fc495038e4a8c7768cc4817b033c02f8103092a1294254811702f223fc21880bd099a2f1c07f8c3e82f300fc067849517fd045e0c9803f194633a468092a30c921f6442685471e7e427463982ef2166112a089c14901fe3542067c0cf16d902f60a5835911fe3cfc0be80bd12022084137842281ff22647d940cf82f2033c1ac80fe819f03fc02f8117020600fc1aa8fad019e44a42d786f30af632cc9518cd0819f017c08b83551f5a05e43a8803f11fe02143fd80cf04f6337a067c03f00be040c08b81790ea223fc042835506521abc3f98193085a240441082ad022614842b9856f0ad61fec78c85a30a8e169c2bd80cf250604641779281080e249c3c487230e262cc417b87b4819f1fec1aa85470b261314067928302320fac3f141138ff6044a156c2ad250505e607f805f022e040c0c983551f5a05e41ded1290b5e1bcc2bd882b1a1905e602f811706aa3eb42658363029603043a881030a8e064c01f859311fe240479f81390652021478c81790d5e1fec08584f70a021fcc234856b0ade15cc2a487e309b22e9c27283e10a9a0bbc1618407124e1e241de8f810be6050c204845a8a9b15bc2d3855b0e46249a272c35506c6064c2d384c5019e2f941f5c7510b46151c17782c70286014421a83ea89b30ab45f244cb807e040c0c98b8e880f191431d8926822f040c0c9805f007e045c1678407225213642728d5702924a8c6af84cb1a5513960a5879b1f8a16c226cccc525461bcc6564407822e23fc20384cd81e63112211c14b114215ec3ca832f247e1eec188865b042f108c4418216889703cc6834407807e045c5ff43c790ea3cfc3df42cf859e0d9c1ac8d06859f328c1b08ccc84a3201444041178206064c02f803f059e44a4128811706ce0d641b18d0f055a31f2128c2cf2252040c0c9805f007e094408b82ad19a60d846524251832600fc1288116859f040c0c988ff1e7e0a9c16792ab06b22eba167c03f0206064c47f82cf054d0ca609c8f3f1e990b3e89c8b8e855b0bbc3aa835502320b1c1618547099e474492292a3020a0f1c39482930286004c04081c509b2101a128ce9f242e32aa081c05f00e6169c0ba819900f21ffc0818495094a12a45008a19059e0d3c128410380e6017c4d480790ea2169c0ba81990ffe0ab43ce90ab0d5e040a156c0790b4e05d40cc87ff0ea2021447f80c100e600fc08b875106aa1fc4357844b029612ac0bc84f706520ab2255c86521ce239c279846c889727b42bd85ae810b030479f8139054e0d543f886af2131017e00484cd00122f1407f805f010a064c0048359175511161b08287892a03fe15388ff022d02160398009136101ce01f85a702ea164c093819900f201743a887ff00e61e747c78fad069e1f3c7d590ab088a0d541cf872f0d5e198c08180850d8e1a02042c6cb0c1e1e2c2a184e5010a3cfc47f91291781021696d8b9480e7049c03c85a702ea066402e87ff0ea204342968073017203fc7898b9b095603d42a180bb0d8e02143f68355050e05fa042c5a30ad6021406188d3077a249a07fc1750b4e049c0cc807900ba01cc05c80ff094a112a28dc6470f1503fe29680ff0a9a0d5428d454d8a5a16c4093807900e601743a885a702ea06643ff87f10d8e1fb407f80b9084a24044108b73124e15541a58b250a9a2dda2aad2eb00c515362bd82d28a531cc429440ff82ea169c093819900f2017403980b9021a14b401f80ff06aa0ddc1ce854d055a23fc4818f3f1b023f545c88b87028a01a409980f123aa09cc593454d8af62e7a07fc1750b4e049c0cc807900ba01cc05c87ff0ea2168c01f85930fda1fc42b987a50f4e1b1c07f857b0aee334435389270a5314e449d451b9e2e486a277d1bf05f913a674f8a9089cf148c8bd44d9a41e48121f1c67107c50b5616a8e2288cb14c470344598b4240321dac57b24810c5616a845885b3124442c41298b0248f207fc10d007e164c2d380ff0ba60b642f585ef02510b662c9815b0be617e4094c76f02d60eaa07fc2cb05e6)) (q (ReplayFast.packedGroup 6 0x36ea14ec1651b2d07060e081d5099e0e12000c1d5099e000443b886d053a0e162f485e31b6236dc07c8d87047e47ba14ec00110ee21b40e0c54d004a00840decd9702ca361a000cdaf053a075426781bd0e0621ac0008feb038236d42dd854d005200746d891df1af100060ea84cf000201142a681a31af217a46da91df1b6106f66d7829d03aa06f46d7829d03aa170448783851b51243e28882cb0a2606dc163868c921b00ac26980911ed124264848da104723662484c24b046236da483c22b1c9d23ce479823f048e08b473e48f391e638ec1148e4291e708bc1208e348be717cc0be48c785ae2bb2449c4a50952347a1f9c4cf07e50ace2918f6c85630ac415985668fd3164c12944a1894212a468e431d8a2e1fa423e401580260054061431b863a0c6a36fc3c921b21b7a3fec6c521591efe25a8589202511de04884770f7d18a6400862888030dfc200446b812211aa073c53101cd16f601485bc8f0f16043c347f3900a1fca3f8c53111e5193e2bc87f08acb14d42b243438b220d0a2f2c7510ff910ae215864e819b17940664867805e224a12ec25d238d028605092208a53162c2944627a11a189a336c66d1fb91d9e3fb927686870d0c3b3481ba5864b222c1c587236500ce2c180328d0b0d8490b45db8b8e173c3a9863d10361cea0e7c4b91022219a037c12d00dd008e2ed843900461b640e786848b7b17a446385bc87df162c1f741d79c12075c742439b8736289c2508a0e8f0f12343c343bf88c213141df8462920b396476b824d1d1d23f613e8f8d037923ce248908491e3161c3d183472365125e38d91008227125c08948eb8af205ea081c7510ff6040a474c7510ff641aa255c10d01821254255915291c30d8c08a915c86cb1e6c1b289548cab043432a48b786ae22da46fc26f16491f9e29982dd0fcd23565a791932475234e0a5810d24a915261c082fb02421522466c54305e643ba1b5c14b06d509269188248918b1ffc2ad44f9821a13e245fc53f101e215a45ec2d7119522de0a59122915b379c94848a785b61d0c499489b92661c6c49f882125390bde10182f68acf15ac2b3851c912f0d6467048958b1a23ea415c10d10551a2e34a868a8bb317641fc80cc8ffb14fc3fe8782912707fc0d9446987aa0ebc21092b5119a11a2444c8891302222e0348ad09113019c03589a48fe714e43f947f9900a1fe2441c74706ba045483988950f9921e60868f49059a21e243fc80b10ad1f6e3aa82ed0fb521ee3aa864b05da1e2a301c0f10c050c7e400831e90f3214c26c4859875e22aa3edc53f101e222a089c6b30fb60304089484d865e3dea0c0c0c103010b6616c85050aa643aa425c71311d520de2988e0090670f54365430b87020c2a416c0c109220f54086908309b11dde3bb9190905714c40349080843f2b1c10f48258b22458a2f5c293058501ee2f5807a903714e43c546178ea2185c8f64819805a042240ac03b07951fe62ca853923ca1cbc2758faf0f0617bc7ec81071f611fd62968443821e110a23cc58b08f11fce8f2872f0b1a473c81347f1893e252a3f3c067029649821dcc3b90191084e2288b3a812700dc1098092835b00d411381ac819b009c06647e5844e3c82270c76513910ca676f91910e760ca427087768fc71a642ce408d8f62023216ac10f05a91f7e3fa90b08fb721a44b0886511ce030435981488fb32564430879b09fa207a3dfc057018d1ee6406834d23491e66034849101c11e5e08d851c830304543a6836903011e3677d8b748f0f108493a47858b2a49923b7c75112491d6e2bb857b18991cd613a8aca8e471644351859c8e431d44834449385b641745ac411f823e124a098c491203d04ae81d80f1026204cc3b2812a8e2b16342ba4705829637b236fc5ef0f050a162c886a320f1001e2a1841a8007001c001829b050a17040e046cb86c20434912444b8e86112a363c699100a167235fc00907651ade30b86f48d6315fc38d87848d4f02dc96e437191aa16b2111cf530cce0dc411146a194ca0ebc535469189a20a4a0c0c2d9030119c632d8a728cd74a0c52483571495198675d8c168cb71c6c535445588aa3162217c66b08e210ba32bd1971d0e08bc73c465580ce149c781921a81c7038c453464f8d7a433202dc6e90c2d012e025805a8c53161c314464585d21d5416146418a5a3bda306c60d12a518ee40891368c5b237c3de4079869a01e2152c2a50e4118a6403879d0ea21b9444c87ca8c2f1ab43d286a481ff15ec29690d501fd17ae44c8ac88bc30b3441b45c38e860b6c41c45af9d8e3a2411a8e9886eb12ec34b880b0b0e1f4432890570ade0dd22d5c2db1ef516763d183470fa115c634985d28acb160c4a48c9e8ab71d443f845598c263e92272c4e500ce1c52272c98b1405103e2f783ce80970ad4025424f881e139203ec011001a01f2124d1c10492093c11c8e348aab1c1414241a38bba068a2a6c1d5034515262b9818a81ff0b3407f44f1859a45f2272c5ef0ca913662988f22899b05340c544cb9c260fe4760446f8a8614fc263446d80260054063446b801a026c416444b8a56195a21ac77504ca06b2216c593084a12bc9494423828201f2169c09b04490ab616982ac880305643d48ee3124504ae298850102561002204c52b0b610fae38d8dce878f14cc16d876a877b) (ReplayFast.packedGroup 6 0xabc6da8da503e21b642eb81a3008a181c8fa8fea800b134426982931b5200746c380031af200046cc88f91b6e00d46d6856b099e15740168dab00a236d401281f10db2068c6128bfb000a00a41978dbd185220148c187d280a308043bf402d800635e40008d99006a07b4016877f000900b66d68397000600046cc802903ee369414d819d17c900a66bc80011b3223e46db82450ad615746da86d9034600946068c25166a1ee40d4817d18521ecc6dd4025899e143c28384190836114401e40039b5a00046cc88f91b6e091401a82f71b6a1b640018dab072e07bc01081f51b4a181c14d88fc804336d40f780011b3206cc0dd40039b6e36b40008d990ad6133c2ae81ff10ce000c7cd8dbb0fa6365c6d887b309ae313200ec0d9005a35e2002cdb500c200046cc850f0a0e3e6c6d8841907f22b82001c02f099e134c09f81088003133c26980011b560074001819f1b2d000e0008dab003a05040288d8f000a36ec01280291b6a00840cd800303d200ac0d0886b1f3a01bc6d281f9243d01be3038f4080a300146dd801d0042066c486800384be000c13140058042089c01280291b6a17740d280051b6201446d280291b6a181c0ec801d006221cc47a886b1f3a00840cd84cf1e82363c06683cf07da103403786dd1b6503362fa890d04c5014600e8031000236ac0fc8051084501be2ee81d90c0e18c2002c021044e00940148db50bba0694438828110de213c4358f9d003a00046d584d109a6135c06683ed01fa074c0fc8da501f600140748feb1b520a5c1484029803a008411380011b56133c10291df1b6200a42f4806f1b2e04ec6dd84d7034a21c41408831019a0fb407ec083024e03f2037c01d099e00040de8daa803b35e40378d79003a03546c7401d9af207740fe8db5003a1ba41f6820f228900766bc81dd03fa035400e8d8e83bb35e40e08d7903ce03546c7820f03c636d4109801d0dd246aa00ecdb51af200740f381a110d63e740008dab1b7207740fd42138042089c10941e383ce00740d080d51b1e21cc47a886b1f3a17749008db908ee078c6d241fd8042066c0d181fd04c5083e1078d78842710c422885bd1b61083e107806e83f736940fd8558841f16dc6de41fd899e0fb41fc8db1089e49b20d0c021044e00046d581a10bce17746dd813b1b69068e26781a283cb133c0dec4d3033f04fc40c413b89a2133c2f6877d0e71021e2b680478aba05ca010cb25047e361c0b58dad047a2c92000c0011b4a011c0f28087004221bc44f813a833b0e8c6de413b833a04ec6c7419d81a2035406b8d871af236cc015805103fa104209dcdad072e015c30981cd03a207f414b8d7905be036409681bc804307940238dad047a06740cf80210bc636da043c1e5008e36b411e83971b6a17740cf886d110e021c6db86d904f900862678029004236c407c8d86810f04ec6bc81e5008e36b411e8db50bba067c43988f5106a133c1078087081a03e46d980dd1b0d083e09d8d79008e36b411e8db5033636c4107825f1649083e48681651b2e083c1f683f51b66114c1098dbc841f07940238dad047a17740cf8871050200046d284d1257203346dc8dbb0c3243f209dcdb503ca011c6d6823d0596066c2678061041e2b0c09d825f07f203e46d841b79b5e0e4416585110a2636a41618307053231920d1c3ed07f20fec6d885c51b6504ee0008da50daa03546dc91f11b1d021e01884cf1e5e40741e78dbb086217d43b28db70db216fc317404780023694165819b099e134c288850702ce365c01281b71af201440f280471b6a068c4388843027636ec3c487651896135c6d8816b0062361c00b823f010e2cfc055826308620f42023c4cf03fa477c5738db109ae36ec0b5800304c623cc02342138ad2143c2db84bf1d96131a0ddcdb5059614442838dbb0f121d9457641b782ce365c16584cf0a26141c030812d0286270c09d8dbb09ae36c40db81bb038303646c341bb806e084c03741b79b760b2c28885071b6a1e24270413b827605ac6c3413b8006028c09d85f902fa1f1c6de413b9b62361c0cd85690aba36dc231824d0872098c59b4047800636dc6c385690aba36f43e3817d0bf236c42318f7880071f242f94001899e00042f485e30bba36c46db8db501f2477c14e8d86800307040008003053636a4268829709a60a541898dad060a21bc18c8397047a0cd2001c0031b0e07044358f9d03aa011c6bc8045037501be06f8db2808f06ec023890d1b1d000e0ea8001038221ac7ce870310e201bc6d88029053a000c195802d814615b426784d30aba05cc01680db82760422001cdad073a059c6cb80db036e0b2c2888513058a36a414d800301d23df44178305008e0a8c6c740db89a2134c189829280df01bc6c3838510e623d400081d5099e036c06c8d7923be103480e8db51e5e0f3c22786071b76171c2e48db70eca18bc6de86cf0da22b146dc438580620a7606c8d7881b701bc6c381d51b660a7401880da853b36cc6c3887311ea15a4267855d053a36d4303838507da094c1e543858dba18c214ec4cf23be036e06d8d7880df21cc47a8871107a0754267803707ba36cc1c28db523be103c6bc83ed003a0114037829c87bb00dc267821308a236d41ee83cb0c0e36ec1f687650c650e1626780f91b6e00dc30386d70c6218bc1f687651e5e))) (q (q (ReplayFast.packedGroup 6 0x4487b442b896610aa095c52f025502f60a980bc822f166c08b45878ff6185a2afc5610d4d10be3fd876e848f157c217412f824e04ba011c247004515f624688d2865317ec194457186ce1f622aec4911055156616d89668a9b09ec52b454b946a3dec4f644e193de0d644bf44d38a2e1d64827415d82ba10a471044d191ce11da257c0d11bd5056679088d4813b05643d48f97013a49ba24ec5a10ebe4b3a23bc42108ed126624f817a891314e4398863f0f0511de244901e87070e0c2ad446980ce0b5c09b44538d861a92228c7531afe055c80b444f88661eb40ab8d7f259d110e291848908d101c62c28070886b12647d444238c92150c4a8428f851e0b1220cc78f1bed104654383af151110363508a66852b0b3414a401d8b0a00721fcc4ad0e790fb6400885687bb0ebc55143d184de2cb21c8c4ad1fb50e161308f1504c90e06411929086fb47742c3872d0f950dc649390aa86bf1a5432186fe86af23c45924071897601c2193c6f90b6e1bda18cce3301ae3962189c75123ba1992184cd8108850c1e28190fa85ef157c2b787ce855f03041ea849121b9084e2578825239e08020e6c2130df6073421282ae85bf496483842c1892239ba0e6c6ff08b607342304087810e1fba15fc20721550ade8898622856b03cc47f862309ee13d47d0429186b60cbc14842b385de1d541be42af884e1b32155c381010e0bea152c591069a1a8c2cb42a38d1215c214ec4b921d90a6e49a850311610a561af852d07320a542f042999e0606fa14ac54b21a90a4e1aa872085231e442e1857b0a5a209c9488ef711fe24043a4874b10ea20843ee86f10bbe1964152428d856e0ad410f4281814215d213ec52d06e1097e40d89c9118e305a102c2051d32090c72242598f6e08ac867424d8cae465c11582451cf908ee23e8f4b221e11fa119c57d056508b600681b284271bec30786fe841f16343cf872b0f9d0816116822b1ca108062b791e31fa107f60fe8201045a241a100c1fd1d2e090c72141fd848a091c1178e3e83f7133c38a402f805e48648c8815a83f316347908777112907de7b7815a83bb07e40ee82bf1ea207da0fcc75502b61e2c7a8850d0c8907de3aa8fb5058d07b6114823f1c8907a633186e10611079e1b38b7883cb38f41168e7e83c718d434041dd83ee3dba0e6c037081d070606f80d50d5106f68b68241047e396a0ddc153064906de0348a3c834b12a424f8b0c811302247fc41a38ea21fb20d0c70105fd00160028acc833f07b40f38e80833b177c7cc419b8af604a424e90c6831315fc3c882db0e861c6c160893282fb05f40c48e7b047638e20c4c24d046a39020bece531d1608cc74d41718a861d443fd8fd682831654923413f85e6191c0ad413da4763bac46c413b8a6223446c0907b07fd031e04d80c6823b164423041098b1610ca07ec5390a3903ee02a818881d3358451085210a4e28a206dd1a1051a297a066c99d15960b445b140898f4a1ea43ae811d25aa18640e68013024617aa043c7a50f4e22447d14081838a0b1a028c53900a21cc43c1406f82964ac2032c46d1e1100e617480391c3901462f785ed11f5011e0078080808b0b6c4e5404386ae2d9201cc5ed0f1500b629a804280531cc446c402584ea2b5a010c4d30d210076256842520aa3f6a002cad906d228da001c4d1223500060008d99003a0bdc0008d99003a00bc0018569099e15740028db10042361c0128dbb005207940ff8d970eea135c6db8463087230ba014c02900023664001801d004a36ec6da8dab0eca07bc28385110f1200846c380051b6215a42ae85f71b6e118c1238439161e06a45aa402980023664001801d004a36ec6da8dab0eca141c28887890042361c0028db1005e15a42ae81b504b636dc23184391869009626884cf0a22141c2fd88670e761ce43e3878a804305ac00140058002366400185fd000a133c0008d991ee60074206803d000615a42ae846104b63c8200ec0011b32000c00e8dab1af200841008fa7038100866bc8db5038235e40f880011b32000c00e8dab006a09640d18fa711f205c40da91911e4207cc6db8d970baa36ec6d88da50db2176430380650c6100766bc80030002366428985070596059c6cb8143025a00746da829d1b0e00940d189bc803b35e40e080011b3217c40018005806a09640da40039b5a00046cc856d0ad613442698003064a0c9c148829705720aac1b78da5000a361c00e829d099e134c01780da803b36b426984d10ad615b4001832705220a5c19282ab06de0ae46d28047000b36ac1cb81db0002366447c8db7048a001417b8db50db2181c47e40058002366401a8dab072e133c2698d79000a04246cb812d13750016289850702ca050a001cdad09a2134c2888513052636a40028daf07260c1c00e8003004236ac161829917c500866bc80011b3200d426780511b6a00940f881a315f20224650401d800a134426982931b5a00046cc84cf010e00e40848193027a06dc6d5400589a2134c14980011b3215b42ae8005003a00846d58029007205ca014cd870002366421a81ff053900866c380011b32144428982cb058a03646bc802f03ea10d200ecda91b5a00046cc85110a2600d40018d79003a36ac162802103ee1dfa010c3970002366401a8029004100760008d9911f236dc01a829700a2) (ReplayFast.packedGroup 6 0x5f213bc045117e0d1413b8c14808b06440228c5d0322011419582cf0f22305413b83450c62170c62c42cf98b60d241a888df0eed011616780450f2e0e22167c54b02d616640b384bb126e161425b832b059e0f0c60d8a750da231821e1c32b0786305c10886a487871ec419586d7083e29c2167c54b126e1ec439b82cf18c21acc19ccedb01ba3972167cb670f221ec439b832b059e0f440c485c306c22ac42c684911db50b3e3c8865f184e1a442e18361154104762748684808b1e5c08e8c1b065631842698044823b05ac19c85ab023a0d4460c411d897616142a58353164a1a5c08e83c308be0b3c7908491120916ae19588df06a2011462f43398a9605ac25d84b7065630a41a88697164a04742d58a9319de0ce4650479786920d14592878984de30622d5d2bb0b551d8e71280dd1bbd16662a590230a123ca425689370b0a109425b925902d6094a16cc3d509221664299810d018220b42ae88e50ec60b623c1d07720791dfe0298f288efb429460d87bb129a03cc5fc46b78322298a2bfc57f0d6d1dde68892cb15311b7636e8a30809f14d44a4804f00fd05f63cd8310823b047422f8f5302f91b663eb85d487f3301c5388c3509f631021c8c3910dc60fe21e8c34507a11b5e3c886d906c21b5a027c04f00a63caa3bac3610d611aa61a288de86f314cc16d81df1136254c28183788a970e9c2a58b668bd7277c4fe86a913f5044e60d82110bd6044a354c6a912d919768528cfd153e32ac683858109f3052c27c45eba14a17ac10887dd12be19741b58a972112328a1b5cbf906d6298a089cd17153a044c682476f92ce1d961d989be8037006c77446a981e627cc4a684e08a8b1aa460b44f5821a483403380f309ea15120a4c86912c2219447387dd02921e443cd8cca8303304c5fc8be5181a3044291814b03010da64b6836913a1175e2eb89fa8e7b0d148bb46858d0a480c63e472b981a304441689ba8d0b1a14395473b93be0d9c4b6473180d22a8a395ca8514f10c5e5fe8f0f14cd04a661a8a710252301a140c31705011c8638988d908a9138633b84e087630d141d8454b8a96054238acf3f0e07271c537908918091bee53b924314fd1ba6113835282fb3c840be46dd942a0ecc4be44d386a2237a1e0c3c109a502c621480b100e1152e2a5881316cd152e2a584c9901e2dd220fd295083e312c3c8859b099215fc60385710296232236cc6b10b86270a1e3d2431ece0f1a36bc7910dae0d6c35885c312e91b5e4b5818915151ade2c08c2e8a9706540c888010656152c46f8345133a1adc3688a748dab035c06e8dd68da34a6460546b785b60cac3a187911ef6484441c46b38e262364766454b9002202c19588df068a0116022854b0d662b0494c8ce48d673dec60446a5a00e1e444ac88210d4a304a354ca630766303a353ca9d241a32a2352c57f20a11a866f48de303b2378234ec69d131d1a462bf871b0a4a253a340c5090a2e477233cc6791c5e035c726467f8022452a33dc595245919e606e80d11ccd08fe6cd823f1b1119c62ca866e863b11f418e83e5222d19be0b9814d0331088611382208c5f013c4a0456d845e37ea2b0c5610fa9158e2b190c08943129c25043fb8b2605cc297856d06410fde580806913110fd61fa8ebf07f6382a1fac3f507ee383a303cdf11c2208d46fd45dd8c0e1774317912f23d5012e267853900961e2a15fc103057d03f626780fc8ccb0f9425f46018e52180230accf7194e2a64680814b206d176e2ed815a859f0b3c54b44df8b4a1e5a23ac6150d9911ce4c784ab1629037e06f8e0d01ae3792019c16500650c6e49882c4836302dc0d842d39ee6118a02cc3f90a12408a02ac0c500aa016207dc5a1013611d416980fb09be1472169c5a108e60c6c169405580aa03120c3c1870331037e06f80d51ccd185e0b681610ae902ae2c983208117022c30b80aa818f015c0634663893e224a2fac5f5210d15662ac8a708cbf497c61346098c1225ba015c02b02e5195e78c823289af135c27244cb89963b12323c66f05a5187608683b305b6187461c46098c12281a322c9f100d6261a0dbc1b712de01ac4b145ab954e2a8c2d58a86836f019c0db4643a42a293231fcb0b163118d66a383b31ae10f7655583dd156910462088a8a8a9b15345264633934e0ecc4d841298252453c46144e18b021bc2036c06d0c6618d41ad8a4500ce138231ac5b7150d18ce2f6896c80db18cc7b592bb06c201b427046338bda27f41b389de8c6318cc31888971a2918ce54c8abd06b62a3a318c36106ce329a30cc2cb0c35185e41f865e8c1f283c4bb83b3145117e633787ae8bd301a429888d11b0217a22fbc5f70cf219ec67d45f79a2619fc67b45f39d72303a2ddc5f3073e16ea2f9ceab07463a9220ac369082917c640988568bdf107c86d45ed80d2019c57f45eb8d662e922ddc3a91d79055e0ab85ba8bd340d441b45e796e61acc5b645e38f221e5467145e18eb20a2c46044d38966134c0bb45d990220eaa2ebc67713e502063af80808bab4a1c52345c5870e3ab22e0c1a904d116fe0608bc2868f0d1c34c8f0c8b7b00342de459d9de616722dec42904a5134626888648b7745bc19245b780d201ac4c2407b8fee01ea2c8c7fb0d6d157e34d855e848f15a4123458d8ce229c22c5c38f04bd00e63aa80388a5f)) (q (ReplayFast.packedGroup 6 0x152c0ca8029076e0bf410b81490c4a3ad2069c5a7003e065406983b30a9905a633083388117152c2c48f4500520c7c0ca801f0b4e022c17e819104ee085c0b489c9184e31044168a7082d308440b4427794c6006c3954211842e1cdc1d9858d1d6d05a660e8a67137e0b64616408b8b123d1418f81950b4e0edc0c880d302d201b4108808b14d6270c16c8c3a84230fe462f408b8ede0ecc5318a73011629820b4ca6517f630346138c291e1e26f2069cc35181e30dc18b89be811701a41bc4029832e00a2022d0d91bfa056a014c02906a2022c0b3834903220654157804500c613ac4038c151f6e12d4036c9bb14c630340368c10808b134c014c029055e034c0b4854b02d606440ca801f065627e402283450bd505a60ca8f2c81a7152c04583bd096a06440ca80d313fa28d450f897f04de13ec4cd40d38a960ef425a85891e8a06440ca821104ee27c44b689f502d2034c471873b11660d143c38b3284ef152c1de84b50b123d140ca826f04ee0d84140834513820d8427d80d313c10a064cb80d3133109de0c8819512c908464be89fb141228741b083d5244a09d442487db132106061c38ec8818b1604316843a80db01a41ea80c10afa110c652402d8e2608ca014c2af0052152c0b58191003e0cac0168045068a30642c08a63182a19dc3be404596661aac2fb9150805b0544014c0290a96022c1de84b50322007c0168d17008a1972016c54b01160ef436781910d52318c53a8c0b09f600b2014c0290a96022c1de84b50b123d1429f816b02ce064400f832b008a01b42c080c511b21c4c305894d1e7e0dac60840c580da16041088a630efa19cc062887b0301031609385ed01060a3417583870eaa1b7a036c6a7153a341465484ff0af901162a5808b077a12d42c48f4502d6058c00f859f068a2ccc0548d8b050239140228159045238f2022c127181a09dc60940298a96022c1de84b50b123d1429f816b02ce121c0c88127003e167c19586a9008a133c46c8b4f0052159464f87130016003400780c5024a00942c0860b129a09d412d806d00d206dc1538b0284b712bc6ef41259eea21ec325820b024a1a0c3b9821e808b0d4c25a81270116152c12d838709d2395406880d91cda011470b428d824e020c18c8e1684b7089c25a86cf024e14fc3b0801f0a96167c3aa87db0dbe020c18c8d831bbe0bac12d86ef1bea1e2c71382750bba0a346fc431980ce222a175ce1b1bbe10e471442af803e2daa016c02d18b9022e0cb81950115034e1ea8169244a239c281895d2009022e0458c17011626ec04580d3025e1ada13bc3af00d22ccc05482772066430c70d427780d20ebc6ef901d1cad022e5ba8277003e022a13bc277003e0cac0c882db0b4e187453a8f7b14c109de354801f0227169c0c8854481a7007c607408b8b4e06443b7402d896a311200fc195032e00b400f89ba805b09ec269802d003e152c25b832b01160ef429f88bf0ea2121c2568191140a28644bc8085116a09d44c680d313d2052c1ac82af07321e943d382cb0a35034e45f834524b9022e00f89c70a9606442cc84b70116269425d81131351022e2a584b712fa25ec4b7897912e612ec2488937203225d2016c4d3003e00b445f89c6805b06442cc802d0a6a022c0b3922905d62362016c01f01a60cac0168a1b143a287c3ba8a16805b007c016849101a603042a58191135e12ec2334113892203042a5846681a70cac2a5819112f625f44bf8979097624dc4ba85590d2100b62a584b70656282c50288bf0976281c49b81910e86280c4b7859906c2280435880c1141223dc1a489e0803f034c00f82770a9600b429f83bd095a064406984b7181a044c3a88a4d059f05f460841138a96007c0698191005a0ef42568112805b007c069802d04ef0d448bb402d8322034c00f854b096e09dc03484a706320b3c01687370cc238ac33f91f30c8639c219cc4ef00363ada18cc5850a9612dc2568425126e38940b5845d00621fa2167c01f01a60644089c73d022509de2a584b7181900b62c2808b02ce1e9401640d384f6007a045c54b0b3e24dc29a816302ce0fcc2239228803f152c25b8191003e022c0698ced15321664680882d05b215741658d110c4214fc85840d38116007c0c880d30a960ef425687510a7e12dc6128a6f187e05f641688af0ab9034e2cf80d302fa14d40b181672452236422383c507e61f0c869417d8322007c04580d3095a152c25b84d302920d4c39b8455016e397461280691c5619fc8f980d11ce105261a483b70e6e115417e82171d6d034e045854b02d6059c26989370e421cdc19c408b8a9612ec00f831f032212dc0698a63181a01a40458c1081a7152c25b8191003e22fc25d816b063e0cac0a480d302fa01a43b1867f23e60c6406880dd1cdd05f632f861b1721034e2a58191003e22fc25d831f02d612dc42b850b029224dc2c2855914ca01a40be83511f661a5c59280c908be3c84797890520b2377c0698dea82fb4a541a987370b1a15bc214869b1c563adc3f58f07010607fc1314149876e0bf410b80c91c963ac40698e64811703042488e251cde011633f91f2803f011445f8c5d0a9601141de84ad090e22fc0c884b7086209dc3188c1506561c54422826f14de309461f8c05167a1c0c03480c10fe215c40a583510292038400f88a30116) (ReplayFast.packedGroup 6 0x2451c8a6f04ae12a418342afa38a0b9c4e291c505ce0a6e0048966851b043c3a08cd885033b848dd890301f62a9213ec9cf15e631ac53b810d21c908b61c28225045a474a12bc52b0c563f2c311401180223f1a0e3c3630b7503b6844810d0ee10046184895a800b0e7c13e80050f4616543dc8153067e004419283230e1603b40c783a90e46071c2ce869f04ae065c8cd8edd05d2336c39c84cf24a2138c1f4849d0a3a03242618d9501ae374213ec00507522b2213bc27917a506ce32881b304d109ce2928496800b065c00242479c2e036472a41cd896e12ec34d85850399030e23580c2800b00145b8421b8c7e29020d0ca4500122c82071c97f001228ca002c18f000a29cc00280e305e20b2c01f81a115ad08660ee8d4c834304340ee8bbe800b038c00281a105e228e41748a71059615ec2968067252220ec13e890301e2236c6c0893503db4174389865b1eba29920d0c0e305e20b2c1088aca81c70014173899c800b0bc4165800501c606845408af5021a00fc64281dd8af208620d0c0e3000a068452d803f0a5a077414185791a9d0686071812705e20682071c00505e2038c17a89b2800b086c00282f10596297c2bd81ed00ce2b32002c21b238a1c0417882cb021e14b419f824704e600148d88ad884e7084410b42478a5a054c8ea80f11159086e8e282f51339086624f9232842f193c52742138c9e2aba071c19305fd0046008800d01c508462bd820980ce07b20fdc91716d507e613282690432086c0d385d3126202020f6c52d021a194c38e414388b645cc22e404786c62e2a009cf811eae050c009804683cb0cfc2ec41dd97163d6c5f040a5894a125455280a5156507463a98fe4836b3174630829b15e1002e871864b041217ec0da802f001607448e441bd894a17a2084c4cf021105a634a922e82c716141c841598c7a176a0aac21310b5006e10b801a82931d3c300412b803e0dd2094c01f0b05049622b85f482271684227410b8a221142081c2e903b903f63a9861081130ddc04440bd8b2a02f204ec5a5013903ee29b82d481a704ec48140c590fa3f1a045c659119501b6113805b066e06f202dc1ed03c901568a4815480a315ec1c040498af60122025c7fb227e0afa024c60d11ad00a6034812a804b247c35a891f093e24044599288803f065c2a580290b3e00943ce834906a22c940258049004a0d4459283490052152c0ca801f00a2015413989f880ab2c94089879d215a14fc3a8837d212623b439386af077a121c0c88a63021a09cc3fe861480a3012401283490052007c0c88195063e3edc31489bb00da2a5467c8ce705b233d2025c53512ae07e40b1816b0f9207ec7a988f28093134c012c01f0a96012402880550a7e012c607802500520c4c60c8c150cee1d4429f86df182617cc76940518a96012400f83bd004a0154260853f00520c4c2c4816b02ce1d4426780512452236422c8f750e520d4c36290ab0ab60dc42b787a707ca121407d826280ab016c195854b003e00a40ca80490a7e0ef42438589004a12c40258bad02ce1d442cf80d324522364202871301fa042c02a89f313f227d42c085d7011501562c480290092059c195854b003e06541de8487004a12c4025853f175a016c06988d90ea248a42cf840501fa042c38981030b02015433b80c480ab0cac2a5801f00520654024853f077a121c2c480250962012c5d681030b021d4402d80d30b3e059c914840501fa042c2058d010182108402a9065194e1e3c27c4103803e012c60740d38afe303c4dd8751021a305433b80d318220304210840720c9034e08687510bca1c4c062cc11011703040428421129a41943c787bc80b706440258a6280ab00a402487510a9614fc3c583bd0b12007c02881672452326c0ca83b70f520d1417c82bd02b2082a025c151004b162401480490a9606440ca8f45004a14fc18f8a6313761d441678c0c804b00a418f854b0b123d140248167077a121c29f81910ea2065400f859f0656016c26780512452236464f8565075a3dd438987290016003400786ad1122447402a80870f16040c3c78355024a0be402582b107a60094045854b0b123d14014831f077a121c3a8853f032a007c06280d3029226a427d80c10b6e1a844c240d3941a27fc4c480c100d61a82062c78b059604340629225176214c4034885d09b103160948d191602030403386a08117293c5288421018a19cc37b405b8a9616247a28029077a06440ca801f011615fc02d80d28293152c2c48f4500520c7c0ca8a0109f627841a2826f132d034e18f84870ea2259c4e089bd137e034c4e1405b8a9600a40ca81910b123d14045854b00521d441de8589063e3d1400f853f032205240b4854b00521d441de84870b120c7c7a2801f0a7e06440a4810d04220cac0be826f1672016c1a2878b0c322ffa108cc1f09f61084060906717f505a618f8a6914d62994206806900b6149c95a85e5119e1c4c32b4149983a299c094c17d1859022e18f87510a7e022a069c3af0a46016c042884b0bc9022e5398c29188605f44e54049811616242a58029003e167c26789370a6a058c0b380490b9e17443ab87a50fd615d42388247001a12f448e408b811606440698195003e316462f8c171392052409440d38322022c06981498e6e152c0ca8029076e05a400f83450d56)))) (q (q (q (ReplayFast.packedGroup 6 0x28e44668a6481db02dc1a5818f23aa3e1c0a287ed06aa1d6c4ce852d0b5a23fc79f8fe9148d03a67498df903d639da052c0b701d24752008cb75031e2dc407680110b1e029400480fb1e662a9429b831505aa1e4c55640a5832625940c984ed16e20294076c00914bd029600880ed001203ec295858f05023ccc55d8aa50a6e029416a8f6081f7163c2958f332522240c07d8a6481db064c14d40e98d36158a008c011031e064c07480ed18a6064c074818f002203b49298c5517de2714536904518ad03b6076853b0b5a23fc43a8c5f14e22fcc70c8c60802300440c78193023e069430782af18a6494c0b48bee834b063c0c980ed16e9047e008818f03260d2c2c980b7034a047c34d826904ca1da41f184b905a50696629925318062fbc4e28169928e29b208fc0e901da31645388bf3056e301a076c00914e6259c535913114bd00460c9815321ea00441b980ed01d22dc40c7805f0b5a240c46d8b75001216344b38ef114bd03b634687a90b261ae4219870c81c718f440e40c58b8207e2008c33f002101d62a181d080df1d4c2a18706808f07546fa4011886e00160c782f10696011c2ca80110f72203434c86510f420014116405f8af201d2008c193008e0d2c00280e3023e0ba41798197101203b402f816914da01bc0d281ab14be14b406280110aee28fa0d5c96b12e20e6c4bc897505d615e4290874d06c90696541897f0426291202fc11f05e603b40238809032e0ba4071819306960014165805f02d314e439791e509d6083c32891cf00760f343478ef31afe123a02fc05f168a300c4e28c470caa2ba202fc05f02d20ad45f88c33138e193c575416980be05a408681a515ee077464341a58a5a42744318f3f1b0223fc3fa8b41162105a60a5839b145e289447082ea80bf05a402f828304f9017e57e805f18e105a61cd89cf13c623ac4f7411f85e2065c08f8a5501c603b408f8193146e0b2c0b48279157105a65b984a90c560afc4b8897f0af2112a08fc19701da038c0c98005023e05a410d819301c60014076811f02d20b2c0d28d7109ea28a20d2c19301c60014076811f062605a60768169034a06ac59082b5163906ae0b48b7308120ad44818b11132636042bc81b482d309e45b9411f85960abc56e811f19ba0c5c4f5411f96e6095c281874305f227ba076c197008e16541a580b70d460ea48d7885f036615bc1df40e3a1fe011a037ca3b041225aa023c18f008d017e4f78cc3021e0772023c05f05e6011c565405f85e2017c0238aee80bf011c8e282e51472065c0028047238a0b9403780e300be06ac10d40e385ca0b9c40192d5032e0c6435786c3043628e4004847280cf17240d4816880bf15ec56e910915e1011e165800501c60ba417a819700be296c42480ed0296011c4e580671faa218c6c081370a5a3152076c9ed19b20c24637405f81c6065c037821900be29b417482f512ce085c2bd81d3069602dc34d82691f36117c243894b14bd017e408819705ea0ba40e9800505960e3c076879500be019c086811f039e2d1490d886310d230c45f78c571b022584146874d09b21f8461e8c230d5e0a9a0e7c10d03ba07b41b38c38823f0e7c408819705ea0ba400280b70d3601cc0e78b450106091a02fc9c5139a017c1b3811e81db065c17a82e9000a0b2c1c780ed04222e62153c64923190a36086848d054e489442984f3026d03b64e2805f01d908661cf819705ea0ba418c88c50d8608641cf88c50d5e065c16583db16e2043425581dd177108664b28a55042f085c52f4209951a29dc3278a8883db15ec104811f8af603b43ca814b0e4a2732076c57b13de273c24c89e281c70b2c0718193032e03b455f8a311ade0434039821881db0ea4071806f0d9e001453981970326074c0048cd9145603b43f3828d1ae616fc96a8c9881c7065c0c982b100de0b2c08f82cf03da29c40718d7109ea183a071c57b2212082407141ed832e064c17f8a6d05964a9c4818d8114ce0c1c0ee915b01e207b217fc00906250b3e0e981ab86961a6c05b826504d2164c0c9800505fe3e6c23181ab08520b3c8ea411f80de0ac45ba8319073e0ea40cb81930d9e291c00486bf0c1e1f9c05d80c10b7e047c69f4319873e0ea41a58005016e1a6c132808707c64baa189c60f01da18d20f6c52d2522240c46d857b107607b2183c9670af644244e642b1800a2d92157ccd705622a32037c18f060e0abc00282f315de0bcc0cb8ae905d20bd41798983159e2b6c0378a38860f063c18343098c9e01cc6604307855e065c17a82e9000a0b2c183831306122fc464c8a8110920be2184c27906110c4e13c8a2c860f065c17982e9000a0b2c189830717e22fbc52f8317821a0be2183c307062e29bc0378c50862f0c5c2ff430784f233545478073060d0c5e08782f886270bd413c89c686132aec6b68cdf145a0d8c19d87f4860f193c65e42eb93b225a44ee82b5139d0abe0c78197055e471417282e705d62afc6b78d7514622c7c08682cb05f314b403386531dc10bae15791c505ca2bb415791c505ce0b2c4e48c530af6314c1048a70859f0b948dc8f5885630ecc65d42af832e0ac415791c505ca0b2c1678b1b1ad90b3e0048abb14860afe77082571206140c3b642b1855e47141738a2b001225f2157d1c5055e0b2c17282b1057b09dc57442b18af6) (ReplayFast.packedGroup 6 0xd24069838f0f120094069408b89a6022c295832b16ee02fc4808821031e01240ef8713020e127c2528b6903f62dba083c107031f1aa45b241078656022c5bb80bf120636044688901104214ac02481df0e262dbc2c7802902ce3d745b4408b81860022021c10707dd004e52380130086063c5b340438186022c1088b630656010a108c0c301162fb460080ff09a63132021c2cd00862232061c18d1339022e0c6899d031a2d94104876106562dbc77688ff120621d44688d8104f609bc13a8b7301862b2c5bb82ed0f2a145402487130e2e1c7c87182a10ff62da45bc8069094a0d6c80287dd08ca1d2c04542098a4214b44e141198656272c14a8bf48027034c137834116cd000e3ae85a30232033c2a382ef0b0e1fec85986bb056622040018013051d06ae0d5845e8043089c0104207844e0872033c067164902960528b24839b07345924005800a2c92005c2270015012e113804a816302c459241fd844e0fea055c2270155055e0ab8b2483f30d1c59241f78fc62c920f7c2271efd01c60388b2483db0d7c59241eb844e08ea081c227020500be113802e83d3089c11141e5844e3dc20f1c68b1649024e113809283c31b1c59241dd850a2c920edc2270801075e113820683ab10b459241d1844e443a05ec2270179073e3028b24825304a459241c99fda2c920e3c2270e8906d611383368367475459241af844e3d2a0d5c227035d06a61139032834f089c22641a5844e3d520d1c1a7164902de05b8b24816702cc59240ad815a2c920d0c69b1649056e1348b248293098c592413f83522c9209ac227064104ae00f91cf0e6648ea091c01f0e5e47948e7813c823f00145928331038d0406121822b1bb103f67098dff046e377a07dc3f51c1903a61fe8b70808f03a40eb81e1008d03ae1d3834f074a0e7400281a30ab619a43d28329027e07da073c6991649038e3c28b2481b309841268b2480c72dcc002806281a70d1459240c589fe2162061c351164902e60fe82651649025e1338249164901e6442929080e7169c080406f80d21bcc25280d280bf410c6e7895b0e26360430188d8808b16bc0228e91047239fa022c23104963a8201cc03901a2035c72440399cc6037471640218136443c7928574801f003c075831a802304ac29a887e800b01e40088809069a00140cb8595004200e43bd80450d321ee42af80fb0dfd011603c802100721dec008854310120d3400283ab01fa0a5c0cb87610f62089c1c78045098e039c76a8eb11d8607bc17080970679011605b86a3235e217c2628560807301e401085430a120044404834d000a0eac07e8f8f03920d540c78193032e03140ad865105ee1a6435181e9098e039c0228ecf08fa3b642068b710bce017a010c079002220241a68005075603f470e872700721d543c5818f032616540628021017201bc071861301060b14091807301860362010c72705723d5c01080b9002a369c6e08d9501c6076c8fb40fd831e01e40cb80110b2a0314404834d000a0e348bf879d054a42b43c291030b2e1c9c10a80fd0a0e150c237866d01ce0c345b240fd8f3a1f7c3648ef280430aec01080fd017103ee39687a11fa2078c03786f70d8212fa062c0c5002201e438083430e22065c0c78b79148e03ec6178b831e9223fc48f8bca81f72d8c7a488ff1dda2dc2062c011223e01e60cb807881733f448db4079831e2dd40048193002202e47c7807918ae1d0c07d8a6c80f3002403c801101720d3400287a306de054c191828b023e02dc35180c4801300245234079826a00442ca80b9069a01e41d1836f03560af203cc13515aa0044002807904ed04d60c980090022165405c8f8f069a06840a483a3034a04d453781ab8d321ee432887a1045906960048a74829306840c98009002202e47c7800500f2052453781358a56188c09a88ff23fe456451d41a1801200442ca87a30f7229bc13c8a388293004405c8f8f16e609e40d040b981b602e40a4819717090516519907313d502e605c8149032e2f5205cc149034a02e40cb81448173065c008815307662eec3d1834d0d721c8c05c91750f8906960a4819300220a940cb910d02ea183c8819121055d05260048b89001200440a4910d054a128c84e8f3f02d323fc48f8c34829300240a4828317bd05165eb9073173104d63a1896505ba095a02fc05f136a2e84447871c81f726b49068b9881cf198c0734011832e004406d40e7894234d424d8d4480e702cc899401196e22ddc09a81450af603ec1ed8073002200141b781e516f22dcc002803f060a1d5414b8227071e15ec38e8791120220840868b6b0cee13843da83350e2622a444e827915960b8414f80e716d105260c989b0828b00441a5800506ee04d43ff83aa826b03ec5ba411fa57a29b207dcb7101db002406d4011832e2d8c5b8801101b7063c523401187b600441418b7880e72d948848b7880232dc40c98011031e1c0403989b7171614b494888ff1e7e2dec06d921b14bd01ce00280110ea21ffc03985390f16063c380814907b614b40768a7318121ab415b8c5a81db14b40c7870101da4a42039cb630022063c380807307b614b402f85ad01db23fc79f8b65213a291a06cc25b01aa03647194073832600443ff818f0ea203b4078899d01f601cc53940fb821e14b494889031b0204d41688073106e)) (q (ReplayFast.packedGroup 6 0x6000853d010614d40cb88bf0976007c2da802103aa02dc03881a101620294213845f00763dcc20783cf012e1bd42e382250d9a44ec18081cb008e2b2a010c0010a6a14f428385850976007c2cf80210b7a024c0559194804300042da84bb004209740d886fe8043007c00085b5006e0962000c4bb000200840d0845f1f36007c01080010342056a028c1d90305008600084bb0b0a007c049809f0042007c25d858510ae0004049809502be065c45f80110dda01f4041825f0606033c04d805106662bba03ec01f10ae465437684bb015e035403e81ee81ab112442b801f232a1bb434486930b0a12ec2cf841b0a1e0f840728e2103ad02be20b841300a6470a04fc46103a20922010c4bb003e16140008093012a057c2cf9195047e008433c40958a5e05cc0a98206812706940d54001816e06b40008161016e059405783ed0b0a004400f859f012a133c5a788d90126049404f87ad01a9027e384801f0bf2036204dc5ed0c8902560008083016e06441f68197117e004400f809f0d260424085825f013602547018ea909ca1c6c79c410b917e004439b4109832e22fc181409f800202dc0b280b503220fb40cb88bf0022007c1e78303013d035611080d8813f1cdc12f809b013e0ccc1368ade813f020c7538e031d52135c7394001816e059442b84bb0b3e000204ac7370129026e60c8a7315de272c62f8f9318c50006845809f000204242cf84bb0136069400f80d48213167c25d885702ca422c04f80b7003e06c406ac03701b1000600f80b70b3e12ec42b81652116027c2c2856908b6069406a89090002371411a8d9a81ab00dc05b409f81f21bb4209850f0137105c2098fbd0a2e18ba04ac333012a198474140958f620ccc12586611d65022604480378b3e025425d858503a2050c01b81030156141c0c880c90442172445f84cf079e143c2888513032e06542e681a722e6007c37c829d049e06c4061825f060603546c8408983a2161425d846103de022429e85350b79022625d81d10b0a118442b86ed0dc617c41f681ef013e199c0da869325c6167c0ae809b028622fc00f819503fa0644078800d038219e4199864302121fa41f0841b00fa02245d5810b13fa27dc1b492ae82172934299810d0266214c42a8f3f1e3206fc952922682130eec6088a63181a1fc44dd409983a207ac240850f07ce0264010410797361b9c25b410383a204d428781ea81db02cc0d1815a81d7169c2a0807f0a6a14f40758bbd17662f3c034849b075e412c71240eb871e0b6c069812f177e30e41f58c2e81a7297452d827314a501fe3198964805740fc015807e819f08f46f740c3818609041228df0818737cc11e8e10811f06dc1fb83b30d39022e212869325c5022631c861e810f120c24085092281015e0488057002d006604381c10031021e0e086d480eb01d43c1807e80eb01343bf406d8e1e1eba02dc7fb010d01460f8819e8097201443d40258f4a1d7423686471e120b0c164830303e607140f181488027007c5b8801316ce0d040128b7501da0142017c90311a223fc09c806902620f542f783fe804b004c5b3800500c62044012804b02de05ac075805a804b018c408802516ca00141ce816b074a01b40028103005e091c1b1836717ed0196174808880a3004c5b340438ff60c2c2a482fb20fa1b0c03240258026036c5b3400b85e20564005401380a200940218013148e267438283d91b8e2d944a980d3204a00fc5b5405189a62dda012c4d316ee134c0098a47071e0cac2bd808f12022084028830511ae1ba43898025018501460218013148e0cac047890b11720e64480882111fe21d42bd81270116014403a81d316f21e4441490050fba2104378874b0e92196417185df1225023e0098a4706563bb404788290e26030e9228b6e811f2de40098a47252213dc2bd81070a8e010c195807502961e5440f88611e7e228c41086db061e235c5b9827f0e2610ba03ac10700a2033c5b9827100e90146028807581a62d92028c26b1595010e0838013148e0d741ac85d516ca2d8c31b83b0804b1e540a583590af6148477688b70a2a012447f8f3f114248fc40f830f0622023c08885550f0206e2009c175004a004c0834025820e133c012818d0b4a0e3c00f87510a72054447487fb0ff2122437482ab010e19f439486ad11220dc437b86fd0342061428e80750cc90096012818d02ea022c1c7801f0656010c3d886e900a2004c10489c9180e318440b85e3189602fc1ad888d104e145477b88ff12060b5c2c587170e3e19cc27f874b10ea23443ee86af0da619645b988cb033a1bdc21a864d184d01460218025031a022c26a80511392301c1488c6080a3063406189cd004a26e41ad80430656014441340c3808602fc480882116f20cac38c80518e2614e47a7404382ea022c061808b008601445bb40c38026010a028c16709d5010e2698c5e804b06340a685a502ea022c1a480250086317c4e58c63186e004c08c85930a52133c29c81210eaa0dec089816723ce422c1d68c29043e40ac0374043804a06340a685a502ea022c0618c61139a30e4009852d017e164c29484cf0a72240c0858051008623443c781090aea311421484df07a6059c8f3908b075a30ac24a88aa818705d43c88107002614e40618051865614b402887131e9d041e0458b74804b) (ReplayFast.packedGroup 6 0x27546e989d704de0ebc0fb818080370d8400780170b123d140ca8001022a007428f84f30b7212d400d802d142a489450e402d90f234843658d288037162400b801d0a3e16e425a829706c23d140c881950fae0e3c000802d024600dc17e801b0b8900b6279811506c200b401c8523185e489450b403993fe4894500402da0e621e4293826f03ee32ba00ed073022a005c2c48f45032a007401c802d0f7e00ec43c826f03ee2fea01dc03b13c209bc1ab403b87aa2702016c039022a00743e687ab002e16247a28191032a1f5c00085a7007618241ea87650b123d142d38001032a06443048a1b028a284c9258ac9005a288a01dd07310f209bc44181f7196100e600780170b123d140c881950002169c01c86dd10f234841d98d388073045400e800f002e16247a281950f7e00e450483d5143900e643c8c28803b00742a98551082900de2c48f45000200cc92584cf003e167c1ab867b23360284023401d8b361d3428287cc801b00340ca899c801b064400682751471003613a8361001a007400b85891e8a06440ca80010b4e00dc29f801115c100de0608361011e3c145838833161d003600b81950b123d1404181910002007c2d384b50f7e16e428f800d06c2043413a808f1c2638941cb80d7053100d66ff801f0b3e03f4118927f006a37d2006c017032206542c48f45036e09bc00b84b5126e1efc0ca85891e8a020c0c8838f0002007c0068e1b07ba0b6c1818e08803b09d457240118a6204340be83d501821cfc08b400f8b12004400b8f450ec2003c29f87bf03220654000801d149e269c5dc887902fa1d545bf401d83221b642c48011002e3d143b0800f0a7e1efc0c88195071e005400e883316d9007606487d700fa39b41c5887b010622246f540158322291a006d26d007a20541e590c30792025c00681cf237100463d88191032a00042d38011148e0ecc00a4011832229c400b85891e8a003c0008195032230d424d89c900d2007425a801105be389200ec83318810066156815a802f13240c880170b4e0ecc5234017832a0644000880b101e00562d3807f177a2efc52783eb00be30ba008c4b5032a1efc2c4831f02ea000400f89370b72021c28486af08fe03ac2b7812905ee1f44389867300222ef46e789a680231afc5d98bcf01522372007c1910002065461387bf14ca26f41b0810d183e03040bf886510d2239c4b08c1d074213fc80240018322065c000800f032a006421285850976167c01c8037126e16e4283850903aa3ca492c801504a6058430b8057097610942c285b90a1207ac02c86bd0a1a142c49b80190076004400f80170712172c036801d079e0b24370811d099608ac74e4017884a4b8c045836d0bfa0112000c001001e00640ca819703aa09bc4f84001801e0064212803b0b0a22fc25d8011003e167c0938037002e00e449b85b900b2141c284850b0a1a3ca492c8015010a02ec0d7825300ae065c000816502c2185c04486bd021a10948f186e1024a0a8c045820d0e1e1c241c482cb059204740df886310d236044b084d917662ed480380711cea34ca038c333200e33ca01cc4bb084a161400f80391fb601c422e86e300ea1f948ca4039897610942c2801f007212043718f0b03aa069c3f2824c8073024425d8019006e10942c283b924b2005437186e700ae3c2c00081d50fca082a00cc4bb0a7a12dc78983df020e106c6ee8162802f003c01d88bf0976004400c80170e6201a45528aa70072204c549833303a900e649b805915421abc1399049025a1de200bc4bb024e00dc212803b0b0a22fc008801f002e24dc2dc80590a123ca492c8015010a06bc1298057000200e4044cf0b1ee6011201cc6af0dc2083416580d314b1005e25d8127006e10948f1859f00720684371847b08fa146428783e7054601d40808091016a05940b08617002e1c3c07740758b0a12ec2cf8098807312ec09380370b0a3c2c0ea801f0fca030a00cc4bb001e049c01b84250b0a007c00c80691c1a00e402c847b08fa0f9c85186ed07ea037422b8dda807312ec0078037084a161400f8039126e16e4042850903d63ca492c825300ea03e437080fa80eb3c2c7b986068073003c00f84bb084a16142cf86e308c2384406f809103aa040c2b64037884a161403a4019801e00ec45f80110032065c549401995462a9c55282db031221345508a8702a611e2007c01116ee00dc40980c9007622fc25d801f0b3e06540008089034202c405b80a501da16d4038815b003215a4213820303ea07fc193803908ea006c317800f002d02261378093006e204c0648643003e022473084bb045e08a433c8e6911f2397a049c03710260ccc5b340478172071c8ca4037917e2dd42c284bb0b72150402380370125021625d89370076073201bc047096e065c01b8a4c808f12ec25b8937003e011a01dc5850976007c400910b126e00ec023c26f008d01f66bd896480770fb42a088bf007626c425d8801126e1614885801f008e00ec2c2910b117e065c677831f1a0612441f6850b100212ec00f8191153601f406080851cce21141218798807700ec1f685410127065c4d1403b897620042c2910b063e00ec0cb819115262a5c03e8643058101f618f80c88077065c01d4047816e06840108f7302b500ee2c2910b063e00de5d282d91745008605b81a108bd))) (q (q (ReplayFast.packedGroup 6 0x72418f8b7716da13ec06082d916ca003c1498b74805b0064002827b16cd000600c800516ce00040a8401984de2d9c0cb802d16e1002e01f803700162d9c296873f0a061d0c3a6846916ea2d8c56581211f2e0dec17682c30bc20204163828902a6004c137815102ae078c09f80ed00ae0062021c03f00162d9c3208b77006a09bc020403f933a0634523803f16d60076005899d031a2d9c523891f003a23fc03b8002808316540f081f916ea1c4c004402180822dbc1dd80208083009c8ab800b0b4e004c2c980b70cde03c44ce852d0f5600841d683bb16de15dc26d4021806a12e4010403d8016169c009899d0cde03c40de403b80261cd40a881c901ce2de4818879b16ea1f74325880522c100e62d4890311a22404410849f0af214b40cd88a500f22dcc389873505960b6c5ba804305422de45b49003018a0a42015c00b031a26745b38eed12023c642bb852d029a2d940098593005a02dc0d980f109ba136c38983ad03ba2ddc19785150ce6118c1f180b8804f06345238eed11fe00fc5b280f30007000c5bc401d933a009c00e891f12023c64459849f0af203045b6855702962d94015810516de3ff4273900916d20eb401c402b8016052c5b2802b0aae247c48088b3093e15e401d83ad087a40240518b6f0b1e073a01dc14b16ca155c48f89011e3222cc24f857901822db48e88b6f1ffa139c5b480398072034422040398e2619cc0a08b770f1a19dc2118b72804f247c48088b3003a155c0a38039014e009c772401d80162d9c48f88ff1e7e15e47778b6300062de488483b516ca2ddc00e805c8007002c0018b668073095407b4037801601ca004c00900162d9c16d81530a5a004c01c8b6b006e2d8c7cb803b1206236c6c0876b220e124c39f8b7901e2076c0d9403b88123bb4379849516de2da407a8b6c806f002c5b3826f006d00e6005852d024e15e401c85ad16c6240c46d86268073002c7cb80bb16ce0b6c2bc80350b52127c47f9179027213fc3a183a116f24a145b6403780162d9c16d852d024e004c08786270e8e3e444a280f111de06cc204849f16d500d6005803382a22d9a016c02b0017036c009806300ba20440058b7900661fcc5b785210aee064c4ce810d005a2d940a581e7087e45745b6849f02aa2daa016c063005a0172019c00b16f2018c02e8b770af600b4154400b80c6017440880130e020f6c5b281270066002c1bb913700c9002e5bb8811000a004c5b1800b019a047a019c899220500b600280130e0220445bc803316c60dbc8af863b16d22b2c01f819300d62dac0418d831b0a00b405e8b7680670a0c1ed402d8af61c045bc8013093e05ec5b1836f083900ae1378b66803b1e8c00e4023888a2db415a910904de2dcc2bc81d516d5007600e859500261f3c4028150803b000c5bc85a70eaa05d41c787130e5e2dbc77685771202442478c8b65007e06645b582ef04662da41288150800705d40a8801d16ee291c001802316da00745bb8a470006008c046802b005a0e3c3fd86c3070500b60468c0717e63104488826f1e7e07540b4402b96ea1ea42298b6c804702342bd80230f520a1c065835d0ea22fca011c66b050d000e00e8b77148e0234001810d017e23fc79f881f003f2d9431b8b74800700745bb8a47011a2dd4001899c803b004c2ca807b259a038c3ce87f70ece1f443e786870dca226402e8a61236a0cb4761401188a615bc3fd86c30b2211f43408010803710ac267853702ee12743ac83c1029e254200bc12106f63e5c1928323009a0a2402a40038c6e000a008c31d1ec9003e26881be801b004400b85891e8a06445328011032206544b3801b001a09bc094400d802e16247a2801f0002006c007800d00d200e40118dd3002200740168191032a1e8c01580e70066384c70d832d082100ce073867f03520794102402b8f421e8c3cf85730ade15ac00f8dd300d206542c4859f0ca21c4c0198ec11c363b4c01580410386014c74a804d006a16cc4a1875f0ba6451c2fd8ed11d1a092c02840359d9e11fc248849b155100ce1ee84110e860f1a011c5891e8a0654000801f09aa133c1078033025600dc09e803b0ebe18e40278e271bbe00d43e08f871c523bac0118e1a806b007c70985890002167c09487d103d200d201dc8bb1fa21f4201cc017001a004400d801d005a06440ca87d7071e29fc16d8039006e0bf408e85c48073000400b81910022006c00e8a7b093600340168a7f05b601a42c48f45003e374c53e83af02763b0470d8eaf12b607fc37d8e8d047a0d5a016c1910a7e012c52f401d80d214c408782cd026e09bc42984190251006e0088191001e29ca008c00f0002169c008801b17ba0ecc5df401b8022006c006800f002e16247a2819500021efc3ed89db191e32044198c848023006c1b0800d002e16247a2801d005a00e401d853f009609bc0fb8c67002231a201dc039005a007400b85891e8a000400f826f03ee039c32887131b9e332465f8833196100e600e8361001a005c00f879b211221a413789610252039c3ee879f0f421abc37b91470c72174a016c00d002e09bc25a812903da080200ec01b001a005c2c48f450322065400e80010b4e18244e9853f0095007600e8001032a269c2d383b316e9007600d8361001a005c2c48f45032206543eb838f0002007c29f804b0246) (ReplayFast.packedGroup 5 0x100c01c800906b612cc00d8b7900221e32005c00116e200640108b6b0b5223fc43a8007001e2d92004cb6d000e2d9400c800516ce00045b8802116d616a447f8f3f1186291c0908901104204e40938015080600e4389835506b613345bc80bb0eba05c48d480252129001e00c800516ce00045b8801302a600fc296801f16c600cc5bb80bf001a23fc4818a470272236c6c081211f2e0dec05d802d005e2dac0058b69000e2db424583d30a0211a4565801716ea00245ac80f10075005e2a1875505da159c16380c70375001e0908013250a0f7c259801b16f22dbc4538b750a8619242118755000e159c0188016801700045b8802f16d6127c016801f16c600fc0198b77001a291c7cb80bb003200145b380bf1216211c4818d811202208447f81390af601a423b80e116da4a145bc800b0c820e4c1ca86f1087201ba017c02d003e2d8c0008b71007e00cc5bb800d148e3e5c05d8019017e14b400a8593004207540d08b6916da03a4017403380022dc401f8019008200d200fc00116e200fc2968015003200145b3801f0082466c5b980f109523f8c278401f80022dc401f8019000a2d9c2968127002a004c5bb80bf001a23fc4818a4710ea236c6c0885109e22de4078866f0b1e2dbc7f88b7511d2054200ac019000a2d9c0008b71014602dc05980ad16d6007424f85a9024e23fc4858875108e066408d8015005a01045bb873500660d5482080bb01c201840348b690c9a007c5b18851006d007e0008b710032001405b8b6b003a028c2d4890b108e127c5b38015016602b40938199023600cc1aa9041017603840348b6907261cd4016804116ee0c140b28901104200ec0048719003e2de201dc7131eba0a843c64033803200145b3873500022dc400a80b716d60074016804116ee02cc05681270332046c0b0816d0b52242c42389031b0223fc43a849f014600cc05d818701c201840348b690c9a00ec0228b790016010a022c8e9013a1bac6e4403b96c6429c01bcb7911d21ea42a78179041900ce0c58f9706fe2d8c8538b78805b00640028032802b00640008b71016e2dac00e85a911fe21d45b2801516ee003e00c800516ce054400780e306b62de200acb650032001405980ad00022dc405b8b6b003a049c0cc811b02ca16a448588471202208424f80a316ce004c3d8819b01fe100c5b98b630e2600e41aa835b099a2de405d80e10e6a01a40338b6900b63d743c6400f803200145b38595007500360008b7102ea00da000c019000a2d9c0c88a47001a00045b585a707662dd44078150801b005400c800516ce06544ce800116d61624009802d16e600347a28b7916d2)) (q (ReplayFast.packedGroup 3 0x26740c68a470046000a004c019000a2d9c0a8800116e214b4093800716ca005400c800516ce004c367800916d212940058b770ce2038c0788b7906b61e6c2d888ff120621d46c084fd106d002e034800116e212942968127000e2d9400c800516ce02fc19788ff120614540248f3f11a236042ef87131186291c0058761001a2dbc015871708ca2dac33a83af10b201bc1eb88bc801b00540008b710b1e0fc41d6803c801700640028b6700022dc405f89031b0223440038b650a5a0cbc02487b1094a2dd43c6858f005100260038b6500022dc400c800516ce00845b585a911fe240479f88211186291c090800b16ee) (ReplayFast.packedGroup 2 0x98019000a2d9c0008b71002a001c5b2800316c60024093852d01fe2ddc33880f109e2214c43a800e8013000c5b1800716ca00045b8899d003a06345b58a47004e42745b78f3f254623fc3798b688007001c5b28019000a2d9c0008b710012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29859 : (runProg 6 (evenMask 217) (s29859,get4 s29859 0) p29859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h64 h78 h80 h87 h90
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have good : Claims4 f s29859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,Z5022,Z1030,Z1030⟩,⟨Z1862,(R (R Z5602 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2575,Z6833,Z2575,Z2575⟩⟩,⟨⟨(R Z190 u72 72),Z3521,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1275 u17 17) u26 26),Z5256,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2046,Z5678,Z2046,Z2046⟩,⟨Z2756,Z7448,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z492 78),Z3759,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1464,Z5382,Z1464,Z1464⟩,⟨(R u43 Z2223 43),Z5770,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2893⟩,⟨⟨Z750,(R (R Z4938 u23 23) u87 87),Z750,Z750⟩,⟨Z1617,(R (R Z5525 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2337 45),Z6008,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3097⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5042,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5619 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z6871,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z5279,Z1369,Z1369⟩,⟨(R u8 Z2065 8),Z5708,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2779,(R Z7629 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),Z3810,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1514,Z5416,Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z5794,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R Z906 u17 17),(R (R Z4968 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1658,(R (R Z5541 u23 23) u87 87),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6334,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨(R u24 Z1108 24),Z5203,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1967,(R (R Z5635 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2666,Z6963,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z309 8),Z3635,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1408,Z5312,Z1408,Z1408⟩,⟨(R Z2098 u72 72),Z5730,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2819,(R Z7781 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u80 Z608 80),Z3860,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u78 Z1548 78),(R (R Z5441 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2275 107),Z5819,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z960 u17 17),(R (R Z4984 u26 26) u90 90),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1771,(R (R Z5566 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2496 49),(R Z6568 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3189⟩⟩,⟨⟨⟨Z141,Z3462,Z141,Z141⟩,⟨(R Z1143 u88 88),(R (R Z5236 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,(R (R Z5651 u26 26) u90 90),Z1993,Z1993⟩,⟨(R u49 Z2700 49),Z7098,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3680,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1435 u26 26),(R (R Z5343 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2195,Z5749,Z2195,Z2195⟩,Z2867⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3886,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1582,Z5498,Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z5854,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨Z997,Z5003,Z997,Z997⟩,⟨(R u107 Z1818 107),(R (R Z5586 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6733,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3303,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1037 u88 88),Z5027,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1870,(R (R Z5606 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z6847 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3548,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,Z5260,Z1292,Z1292⟩,⟨Z2050,Z5687,Z2050,Z2050⟩,⟨Z2763,(R Z7460 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R Z509 u90 90),Z3763,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1468,Z5391,Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5775,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z767,Z4944,Z767,Z767⟩,⟨(R Z1622 u87 87),(R (R Z5529 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6066,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),Z5048,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1925 109),(R (R Z5623 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R Z6880 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z263 8),Z3601,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1385,Z5285,Z1385,Z1385⟩,⟨(R u8 Z2069 8),Z5715,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2783,Z7739,Z2783,Z2783⟩⟩,⟨⟨Z567,Z3820,Z567,Z567⟩,⟨Z1518,(R (R Z5424 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z5800,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2975⟩,⟨⟨Z922,(R (R Z4972 u23 23) u87 87),Z922,Z922⟩,⟨(R u80 Z1670 80),(R (R Z5547 u23 23) u87 87),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R Z2456 u64 64),Z6406,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,(R (R Z5223 u23 23) u87 87),Z1112,Z1112⟩,⟨Z1975,(R (R Z5639 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2671,Z6995,Z2671,Z2671⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3642,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5735,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),(R Z7802 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u45 Z633 45),Z3866,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1555 78),Z5448,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2299 45),Z5833,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4988 u26 26) u90 90),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1778 u97 97),(R (R Z5571 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3467,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1147 u88 88),(R (R Z5240 u26 26) u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2018,Z5656,Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z7141,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1446,(R (R Z5347 u26 26) u90 90),Z1446,Z1446⟩,⟨Z2203,Z5754,Z2203,Z2203⟩,Z2872⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4925,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1591,(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z5861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u24 Z1002 24),Z5008,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1830 107),(R (R Z5590 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z6743,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1062,Z5032,Z1062,Z1062⟩,⟨Z1882,(R (R Z5610 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3557,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5267,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u8 Z2056 8),Z5692,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2771,(R Z7485 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z525 43),Z3769,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1490,Z5396,Z1490,Z1490⟩,⟨(R u107 Z2233 107),Z5783,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4950,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1626,(R (R Z5533 u23 23) u87 87),Z1626,Z1626⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,Z5054,Z1100,Z1100⟩,⟨Z1943,(R (R Z5627 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2651,Z6895,Z2651,Z2651⟩⟩,⟨⟨Z283,Z3609,Z283,Z283⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨Z2080,Z5722,Z2080,Z2080⟩,⟨Z2790,(R Z7758 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R Z586 u16 16),Z3830,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1528,(R (R Z5432 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u43 Z2251 43),Z5805,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2986⟩,⟨⟨(R Z932 u81 81),(R (R Z4976 u23 23) u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1748,(R (R Z5552 u23 23) u87 87),Z1748,Z1748⟩,⟨(R (R Z2460 u16 16) u64 64),Z6422,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R (R Z5228 u23 23) u87 87),Z1126,Z1126⟩,⟨Z1982,(R (R Z5643 u26 26) u90 90),Z1982,Z1982⟩,⟨Z2676,(R Z7008 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3654,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1421,(R (R Z5331 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5741,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7826 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3875,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1565 78),Z5479,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2307 45),Z5839,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z4992,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1782 u97 97),(R (R Z5576 u23 23) u87 87),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3208⟩⟩,⟨⟨⟨Z175,Z3495,Z175,Z175⟩,⟨(R u24 Z1216 24),(R (R Z5244 u26 26) u90 90),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R Z7172 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z3712,Z459,Z459⟩,⟨Z1456,(R (R Z5351 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2210 43),Z5759,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2880⟩,⟨⟨(R u78 Z714 78),Z4929,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1601,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z5867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u24 Z1008 24),Z5012,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1843,(R (R Z5594 u26 26) u90 90),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z6784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨Z35,Z3314,Z35,Z35⟩,⟨Z1076,Z5038,Z1076,Z1076⟩,⟨Z1887,(R (R Z5615 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3581,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1361,Z5273,Z1361,Z1361⟩,⟨Z2060,Z5700,Z2060,Z2060⟩,⟨Z2775,(R Z7604 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z548 107),Z3793,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1503,Z5409,Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z5789,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2957⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4959,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5537 u23 23) u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5195 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1962,(R (R Z5631 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2661,Z6938,Z2661,Z2661⟩⟩,⟨⟨(R Z296 u72 72),Z3619,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1397,Z5307,Z1397,Z1397⟩,⟨Z2087,Z5726,Z2087,Z2087⟩,⟨(R Z2813 u23 23),Z7769,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z591 u16 16),Z3848,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5436 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2271 107),Z5814,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z956,(R (R Z4980 u26 26) u90 90),Z956,Z956⟩,⟨(R Z1756 u33 33),(R (R Z5559 u23 23) u87 87),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨Z2482,Z6438,Z2482,Z2482⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z5232 u23 23) u87 87),Z1138,Z1138⟩,⟨Z1989,(R (R Z5647 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R Z7026 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3671,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1431,(R (R Z5339 u23 23) u87 87),Z1431,Z1431⟩,⟨Z2176,Z5745,Z2176,Z2176⟩,⟨(R u24 Z2853 24),(R Z7841 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u109 Z660 109),Z3882,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z5489,Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z5848,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z993,Z4997,Z993,Z993⟩,⟨(R u43 Z1801 43),(R (R Z5582 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),Z6718,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z183,Z3501,Z183,Z183⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5248,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2038,Z5669,Z2038,Z2038⟩,⟨Z2749,Z7414,Z2749,Z2749⟩⟩,⟨⟨(R Z483 u26 26),Z3735,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1460 u90 90),Z5364,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2216 43),Z5765,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z746 u16 16),Z4933,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3091⟩,⟨⟨Z1023,Z5017,Z1023,Z1023⟩,⟨Z1853,(R (R Z5598 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3299,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,Z5023,Z1031,Z1031⟩,⟨Z1863,(R (R Z5603 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6839,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3525,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1276 u17 17) u26 26),Z5257,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2047,Z5683,Z2047,Z2047⟩,⟨Z2757,Z7451,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z496 78),Z3760,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1465 u90 90),Z5383,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2224 43),Z5771,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u49 Z2898 49)⟩,⟨⟨(R u80 Z752 80),(R (R Z4939 u26 26) u90 90),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1619 u87 87),(R (R Z5526 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),(R Z6026 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3099⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1093 u81 81),Z5044,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1913 u33 33),(R (R Z5620 u26 26) u90 90),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2633,Z6872,Z2633,Z2633⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨Z1371,Z5282,Z1371,Z1371⟩,⟨Z2066,Z5710,Z2066,Z2066⟩,⟨Z2780,(R Z7722 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z558 107),Z3811,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1515,Z5417,Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z5796,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z4969 u23 23) u87 87),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R u80 Z1661 80),(R (R Z5542 u23 23) u87 87),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1109 24),Z5206,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1968,(R (R Z5636 u26 26) u90 90),Z1968,Z1968⟩,⟨Z2667,Z6967,Z2667,Z2667⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3637,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1409,(R (R Z5314 u26 26) u90 90),Z1409,Z1409⟩,⟨(R Z2099 u72 72),Z5731,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2821,(R Z7786 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z615,Z3861,Z615,Z615⟩,⟨Z1549,(R (R Z5442 u26 26) u90 90),Z1549,Z1549⟩,⟨(R u107 Z2276 107),Z5821,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z970,(R (R Z4985 u26 26) u90 90),Z970,Z970⟩,⟨Z1772,(R (R Z5567 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2499 49),Z6572,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3191⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3463,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1144 u88 88),(R (R Z5237 u26 26) u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,(R (R Z5652 u26 26) u90 90),Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z7131,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3682,Z406,Z406⟩,⟨(R Z1437 u26 26),(R (R Z5344 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2197,Z5751,Z2197,Z2197⟩,Z2868⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4921,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1584,(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z5858,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3061⟩,⟨⟨Z999,Z5004,Z999,Z999⟩,⟨(R u107 Z1819 107),(R (R Z5587 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6734,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3304,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),Z5028,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1875,(R (R Z5607 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,Z5262,Z1293,Z1293⟩,⟨Z2051,Z5689,Z2051,Z2051⟩,⟨Z2764,Z7464,Z2764,Z2764⟩⟩,⟨⟨Z512,Z3764,Z512,Z512⟩,⟨Z1469,Z5392,Z1469,Z1469⟩,⟨(R u107 Z2229 107),Z5776,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z776,Z4946,Z776,Z776⟩,⟨(R Z1623 u87 87),(R (R Z5530 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6098 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3103⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1097 24),Z5049,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u109 Z1930 109),(R (R Z5624 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,(R Z6883 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R Z272 u14 14),Z3602,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1387,Z5289,Z1387,Z1387⟩,⟨Z2076,Z5716,Z2076,Z2076⟩,⟨Z2784,(R Z7740 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z573,Z3823,Z573,Z573⟩,⟨Z1519,(R (R Z5427 u23 23) u87 87),Z1519,Z1519⟩,⟨(R u43 Z2248 43),Z5801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2978⟩,⟨⟨Z925,(R (R Z4973 u23 23) u87 87),Z925,Z925⟩,⟨(R Z1673 u88 88),(R (R Z5548 u23 23) u87 87),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2457 u16 16),Z6410,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1113,(R (R Z5224 u23 23) u87 87),Z1113,Z1113⟩,⟨Z1976,(R (R Z5640 u26 26) u90 90),Z1976,Z1976⟩,⟨Z2672,(R Z7000 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3651,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1413,(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5736,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),(R Z7807 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3868,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1559 78),Z5474,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),Z5834,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4989 u26 26) u90 90),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1779 u97 97),(R (R Z5572 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3205⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3488,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u24 Z1212 24),(R (R Z5241 u26 26) u90 90),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2020,Z5657,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z7146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5348 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2204,Z5755,Z2204,Z2204⟩,Z2874⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4926,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1593 u23 23),(R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2323 109),Z5862,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1003,Z5009,Z1003,Z1003⟩,⟨(R Z1833 u97 97),(R (R Z5591 u26 26) u90 90),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2549 113),(R Z6747 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5033,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1884,(R (R Z5611 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z6855 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3572,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5268,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2057,Z5694,Z2057,Z2057⟩,⟨Z2772,(R Z7530 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z530 43),Z3771,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1493,Z5399,Z1493,Z1493⟩,⟨(R u107 Z2234 107),Z5784,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2946⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4951,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u24 Z1627 24),(R (R Z5534 u23 23) u87 87),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6132,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,Z5055,Z1101,Z1101⟩,⟨Z1949,(R (R Z5628 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2652,(R Z6900 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z290 78),Z3613,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1393,Z5296,Z1393,Z1393⟩,⟨Z2081,Z5723,Z2081,Z2081⟩,⟨Z2795,Z7764,Z2795,Z2795⟩⟩,⟨⟨(R Z587 u16 16),Z3842,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1534,(R (R Z5433 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u43 Z2252 43),Z5806,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2989⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4977 u23 23) u87 87),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1749,(R (R Z5556 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u80 Z2479 80),Z6426,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z5229 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1985,(R (R Z5644 u26 26) u90 90),Z1985,Z1985⟩,⟨Z2677,Z7012,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z357 8),Z3656,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1422,(R (R Z5333 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5742,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2844 24),(R Z7829 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3878,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1567 u90 90),Z5480,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u45 Z2308 45),Z5840,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z989,Z4993,Z989,Z989⟩,⟨Z1784,(R (R Z5577 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6709 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3209⟩⟩,⟨⟨⟨Z176,Z3496,Z176,Z176⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5245 u26 26) u90 90),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2026,Z5665,Z2026,Z2026⟩,⟨Z2734,Z7248,Z2734,Z2734⟩⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,⟨Z1457,Z5352,Z1457,Z1457⟩,⟨(R u43 Z2212 43),Z5760,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2883⟩,⟨⟨(R u78 Z722 78),Z4930,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1602,(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z5868,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3082⟩,⟨⟨Z1017,Z5013,Z1017,Z1017⟩,⟨Z1847,(R (R Z5595 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6789,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3315,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z5039,Z1077,Z1077⟩,⟨Z1888,(R (R Z5616 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z6868 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,Z5274,Z1362,Z1362⟩,⟨(R u8 Z2062 8),Z5701,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2776,Z7608,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z551 107),Z3794,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,Z5410,Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z5790,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2958⟩,⟨⟨Z883,Z4965,Z883,Z883⟩,⟨Z1652,(R (R Z5538 u23 23) u87 87),Z1652,Z1652⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6314,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨Z1964,(R (R Z5632 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2662,Z6942,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1398,Z5308,Z1398,Z1398⟩,⟨Z2089,Z5727,Z2089,Z2089⟩,⟨Z2815,Z7774,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z602 80),Z3854,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5437 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2272 107),Z5815,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z4981 u26 26) u90 90),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1768,(R (R Z5561 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5233 u23 23) u87 87),Z1139,Z1139⟩,⟨Z1990,(R (R Z5648 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u49 Z2687 49),(R Z7033 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3672,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1432,(R (R Z5340 u26 26) u90 90),Z1432,Z1432⟩,⟨Z2177,Z5746,Z2177,Z2177⟩,⟨(R u24 Z2856 24),(R Z7842 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 Z663 109),Z3883,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5491,Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z5849,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u24 Z994 24),Z5000,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u43 Z1802 43),(R (R Z5583 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),Z6722,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z187,Z3506,Z187,Z187⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5250,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨Z2750,Z7415,Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3741,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1461 u90 90),Z5365,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2218 43),Z5766,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z747 u16 16),Z4934,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,(R (R Z5521 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2332 45),Z6005,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3092⟩,⟨⟨Z1024,Z5019,Z1024,Z1024⟩,⟨Z1856,(R (R Z5599 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3301,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,Z5025,Z1035,Z1035⟩,⟨Z1864,(R (R Z5604 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6840,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3545,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1278 u17 17) u26 26),Z5258,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2048,Z5685,Z2048,Z2048⟩,⟨Z2760,(R Z7452 u64 64),Z2760,Z2760⟩⟩,⟨⟨(R u78 Z498 78),Z3761,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1466,Z5384,Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z5772,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z756 80),Z4941,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1620 u87 87),(R (R Z5527 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),(R Z6028 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3100⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1094 u81 81) u87 87),Z5046,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z5621 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,(R Z6873 u64 64),Z2636,Z2636⟩⟩,⟨⟨(R u8 Z251 8),Z3598,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1383,Z5283,Z1383,Z1383⟩,⟨(R u8 Z2067 8),Z5711,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2781,Z7733,Z2781,Z2781⟩⟩,⟨⟨Z559,Z3813,Z559,Z559⟩,⟨Z1516,(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2245 43),Z5798,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z4970 u23 23) u87 87),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u80 Z1663 80),(R (R Z5544 u23 23) u87 87),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6350,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1110 24),Z5207,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1969,(R (R Z5637 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2668,(R Z6970 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z348 u72 72),Z3639,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1410,Z5317,Z1410,Z1410⟩,⟨(R Z2100 u72 72),Z5732,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,(R Z7790 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,⟨(R u78 Z1553 78),Z5443,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2277 107),Z5828,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z971,(R (R Z4986 u26 26) u90 90),Z971,Z971⟩,⟨Z1774,(R (R Z5569 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6586,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3195⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3464,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1145 u88 88),(R (R Z5238 u26 26) u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1995,Z5653,Z1995,Z1995⟩,⟨(R u113 Z2712 113),(R Z7136 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3683,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,(R (R Z5345 u26 26) u90 90),Z1444,Z1444⟩,⟨Z2201,Z5752,Z2201,Z2201⟩,Z2869⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4923 u23 23) u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1585,(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z5859,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3067⟩,⟨⟨(R u24 Z1000 24),Z5005,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1827 107),(R (R Z5588 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3305,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),Z5029,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1876,(R (R Z5608 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5263,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u8 Z2053 8),Z5690,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2768,(R Z7473 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z519 43),Z3765,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,Z5393,Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z5777,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4948,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1624 u87 87),(R (R Z5531 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2361 109),(R Z6100 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3104⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1098 24),Z5052,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1931 109),(R (R Z5625 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,Z6891,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z281 78),Z3606,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨Z2077,Z5718,Z2077,Z2077⟩,⟨Z2786,(R Z7747 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z579,Z3826,Z579,Z579⟩,⟨Z1521,(R (R Z5428 u23 23) u87 87),Z1521,Z1521⟩,⟨(R u43 Z2249 43),Z5803,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2983⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4974 u23 23) u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1731,(R (R Z5549 u23 23) u87 87),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z6414,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5225 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1979,(R (R Z5641 u26 26) u90 90),Z1979,Z1979⟩,⟨Z2673,Z7003,Z2673,Z2673⟩⟩,⟨⟨(R Z352 u87 87),Z3652,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1419,(R (R Z5328 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5737,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2839 u87 87),(R Z7817 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3873,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1560,Z5475,Z1560,Z1560⟩,⟨(R u45 Z2301 45),Z5835,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4990 u26 26) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1780 u97 97),(R (R Z5573 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3206⟩⟩,⟨⟨⟨Z161,Z3489,Z161,Z161⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5242 u26 26) u90 90),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2021,Z5658,Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z7151 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1448,(R (R Z5349 u26 26) u90 90),Z1448,Z1448⟩,⟨Z2205,Z5757,Z2205,Z2205⟩,Z2877⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4927,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1594 u23 23),(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2324 109),Z5864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3076⟩,⟨⟨(R u24 Z1006 24),Z5010,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,(R (R Z5592 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3311,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1064 u17 17) u23 23),Z5034,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1885,(R (R Z5613 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2612 113),Z6857,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1306 u81 81),Z5269,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u8 Z2058 8),Z5696,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2773,(R Z7551 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z531 43),Z3773,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1500,Z5400,Z1500,Z1500⟩,⟨(R u107 Z2235 107),Z5785,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2947⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4952 u23 23) u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u24 Z1630 24),(R (R Z5535 u23 23) u87 87),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6168 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5056,Z1102,Z1102⟩,⟨Z1950,(R (R Z5629 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2659,Z6933,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),Z3614,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1394,Z5300,Z1394,Z1394⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨(R Z2809 u23 23),(R Z7765 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z588 u16 16),Z3845,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5434 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2269 107),Z5807,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4978 u23 23) u87 87),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1754 u33 33),(R (R Z5557 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u80 Z2480 80),Z6430,(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R Z5230 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1986,(R (R Z5645 u26 26) u90 90),Z1986,Z1986⟩,⟨Z2678,(R Z7015 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3660,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1423,(R (R Z5335 u23 23) u87 87),Z1423,Z1423⟩,⟨Z2155,Z5743,Z2155,Z2155⟩,⟨(R u24 Z2847 24),(R Z7836 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u109 Z657 109),Z3880,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5485,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z5841,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z991,Z4994,Z991,Z991⟩,⟨(R u43 Z1789 43),(R (R Z5578 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z6710 u64 64),Z2522,Z2522⟩,Z3210⟩⟩,⟨⟨⟨Z181,Z3498,Z181,Z181⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5246 u26 26) u90 90),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2029,Z5666,Z2029,Z2029⟩,⟨Z2742,Z7257,Z2742,Z2742⟩⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,⟨Z1458,Z5361,Z1458,Z1458⟩,⟨(R u43 Z2213 43),Z5761,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2887⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨Z1604,(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z5869,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3083⟩,⟨⟨Z1018,Z5014,Z1018,Z1018⟩,⟨Z1849,(R (R Z5596 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z6792 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5040,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1889,(R (R Z5617 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3583,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1365,Z5275,Z1365,Z1365⟩,⟨Z2063,Z5706,Z2063,Z2063⟩,⟨Z2777,(R Z7611 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z554 107),Z3795,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1507,Z5412,Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2960⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R u80 Z1654 80),(R (R Z5539 u23 23) u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6316,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1106 24),Z5199,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1965,(R (R Z5633 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2663,(R Z6945 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z302 8),Z3632,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1403,Z5309,Z1403,Z1403⟩,⟨Z2092,Z5728,Z2092,Z2092⟩,⟨Z2816,(R Z7775 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u80 Z603 80),Z3858,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5439 u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z5816,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z4982 u26 26) u90 90),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1769,(R (R Z5563 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2492 49),(R Z6446 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5234 u23 23) u87 87),Z1140,Z1140⟩,⟨Z1991,(R (R Z5649 u26 26) u90 90),Z1991,Z1991⟩,⟨(R u49 Z2688 49),(R Z7036 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3675,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1433,(R (R Z5341 u26 26) u90 90),Z1433,Z1433⟩,⟨Z2178,Z5747,Z2178,Z2178⟩,(R u24 Z2859 24)⟩,⟨⟨(R u109 Z664 109),Z3884,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5492,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z5851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u24 Z995 24),Z5001,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1807 u33 33),(R (R Z5584 u23 23) u87 87),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3517,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z5252,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2043,Z5671,Z2043,Z2043⟩,⟨Z2751,Z7419,Z2751,Z2751⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3756,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1462 u90 90),Z5372,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2221 43),Z5767,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z748 u16 16),Z4935,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1611,(R (R Z5522 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2334 45),Z6006,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3093⟩,⟨⟨Z1025,Z5020,Z1025,Z1025⟩,⟨Z1858,(R (R Z5600 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1036 u88 88),Z5026,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1867,(R (R Z5605 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6842,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3546,Z194,Z194⟩,⟨(R (R Z1279 u17 17) u26 26),Z5259,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2049,Z5686,Z2049,Z2049⟩,⟨Z2762,Z7457,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z503 78),Z3762,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1467,Z5387,Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z5773,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z758 80),Z4942,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1621,(R (R Z5528 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u109 Z2358 109),Z6050,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3101⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5047,Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R (R Z5622 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R Z6877 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z260 8),Z3599,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1384,Z5284,Z1384,Z1384⟩,⟨(R u8 Z2068 8),Z5713,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2782,Z7734,Z2782,Z2782⟩⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,⟨Z1517,(R (R Z5420 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u43 Z2246 43),Z5799,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2973⟩,⟨⟨Z921,(R (R Z4971 u23 23) u87 87),Z921,Z921⟩,⟨(R u80 Z1667 80),(R (R Z5545 u23 23) u87 87),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1970,(R (R Z5638 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2669,Z6993,Z2669,Z2669⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3641,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1411,Z5323,Z1411,Z1411⟩,⟨(R Z2101 u72 72),Z5734,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2830,(R Z7793 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u45 Z631 45),Z3864,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨(R u107 Z2278 107),Z5831,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z982,(R (R Z4987 u26 26) u90 90),Z982,Z982⟩,⟨Z1775,(R (R Z5570 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3197⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3465,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1146,(R (R Z5239 u26 26) u90 90),Z1146,Z1146⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7139,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3684,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1445,(R (R Z5346 u26 26) u90 90),Z1445,Z1445⟩,⟨Z2202,Z5753,Z2202,Z2202⟩,Z2871⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4924 u26 26) u90 90),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1588,(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z5860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u24 Z1001 24),Z5006,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1828 107),(R (R Z5589 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3307,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),Z5031,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1879,(R (R Z5609 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3555,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5264,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2054,Z5691,Z2054,Z2054⟩,⟨Z2769,(R Z7478 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z522 43),Z3767,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1489,Z5394,Z1489,Z1489⟩,⟨(R u107 Z2232 107),Z5778,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4949,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1625,(R (R Z5532 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6118,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1099 24),Z5053,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1939 u97 97),(R (R Z5626 u26 26) u90 90),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2650,Z6892,Z2650,Z2650⟩⟩,⟨⟨(R u78 Z282 78),Z3608,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1391,Z5291,Z1391,Z1391⟩,⟨Z2078,Z5719,Z2078,Z2078⟩,⟨Z2787,(R Z7753 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z581,Z3829,Z581,Z581⟩,⟨Z1523,(R (R Z5431 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u43 Z2250 43),Z5804,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2984⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z4975 u23 23) u87 87),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1742,(R (R Z5550 u23 23) u87 87),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z6418,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R (R Z5227 u23 23) u87 87),Z1115,Z1115⟩,⟨Z1981,(R (R Z5642 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2674,Z7005,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z354 8),Z3653,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1420,(R (R Z5329 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5739,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R Z7822 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3874,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1561 78),Z5476,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2306 45),Z5837,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z986 u81 81),Z4991,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1781 u97 97),(R (R Z5574 u23 23) u87 87),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2512 113),(R Z6669 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3207⟩⟩,⟨⟨⟨Z165,Z3493,Z165,Z165⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5243 u26 26) u90 90),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2022,Z5661,Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z7162 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z3710,Z455,Z455⟩,⟨Z1449,(R (R Z5350 u26 26) u90 90),Z1449,Z1449⟩,⟨Z2206,Z5758,Z2206,Z2206⟩,Z2878⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4928,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1599,(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z5866,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u24 Z1007 24),Z5011,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1840,(R (R Z5593 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6783,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3313,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5036,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1886,(R (R Z5614 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z6862 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5270,Z1360,Z1360⟩,⟨(R u8 Z2059 8),Z5697,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2774,Z7601,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z542 107),Z3774,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1501,Z5401,Z1501,Z1501⟩,⟨(R u107 Z2238 107),Z5788,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2952⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4957,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u24 Z1636 24),(R (R Z5536 u23 23) u87 87),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6182,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5194 u23 23) u87 87),Z1103,Z1103⟩,⟨Z1961,(R (R Z5630 u26 26) u90 90),Z1961,Z1961⟩,⟨Z2660,Z6937,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z293 78),Z3618,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1395,Z5301,Z1395,Z1395⟩,⟨Z2086,Z5725,Z2086,Z2086⟩,⟨(R Z2810 u23 23),(R Z7768 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z590 u16 16),Z3847,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1541 u26 26),(R (R Z5435 u26 26) u90 90),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2270 107),Z5812,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z936,(R (R Z4979 u26 26) u90 90),Z936,Z936⟩,⟨(R Z1755 u33 33),(R (R Z5558 u23 23) u87 87),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u80 Z2481 80),Z6434,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R (R Z5231 u23 23) u87 87),Z1131,Z1131⟩,⟨Z1988,(R (R Z5646 u26 26) u90 90),Z1988,Z1988⟩,⟨Z2681,(R Z7021 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3670,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1430,(R (R Z5338 u23 23) u87 87),Z1430,Z1430⟩,⟨Z2175,Z5744,Z2175,Z2175⟩,⟨Z2852,(R Z7839 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z659 109),Z3881,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5488,Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z5842,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z992,Z4996,Z992,Z992⟩,⟨(R u43 Z1792 43),(R (R Z5580 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),Z6713,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3211⟩⟩,⟨⟨⟨Z182,Z3500,Z182,Z182⟩,⟨(R u24 Z1219 24),Z5247,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2032,Z5668,Z2032,Z2032⟩,⟨Z2748,(R Z7410 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3733,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1459,Z5362,Z1459,Z1459⟩,⟨(R u43 Z2214 43),Z5764,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2888 u88 88)⟩,⟨⟨Z738,Z4932,Z738,Z738⟩,⟨Z1605,(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z5871,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3089⟩,⟨⟨Z1019,Z5015,Z1019,Z1019⟩,⟨Z1850,(R (R Z5597 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3317,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5041,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1890,(R (R Z5618 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2626,Z6870,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3585,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1368,Z5276,Z1368,Z1368⟩,⟨(R u8 Z2064 8),Z5707,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2778,(R Z7622 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z556 107),Z3800,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1513,Z5415,Z1513,Z1513⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,Z2963⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z4967 u23 23) u87 87),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u80 Z1657 80),(R (R Z5540 u23 23) u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6320,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z87,Z3372,Z87,Z87⟩,⟨(R u24 Z1107 24),Z5202,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1966,(R (R Z5634 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2665,Z6962,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z305 8),Z3633,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1407,Z5310,Z1407,Z1407⟩,⟨(R Z2097 u72 72),Z5729,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2818,Z7777,Z2818,Z2818⟩⟩,⟨⟨Z605,Z3859,Z605,Z605⟩,⟨Z1547,(R (R Z5440 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u107 Z2274 107),Z5818,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2999⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z4983 u26 26) u90 90),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1770,(R (R Z5564 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6565 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z139,Z3460,Z139,Z139⟩,⟨(R Z1142 u88 88),(R (R Z5235 u26 26) u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1992,(R (R Z5650 u26 26) u90 90),Z1992,Z1992⟩,⟨(R u49 Z2694 49),Z7073,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3677,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1434 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2193,Z5748,Z2193,Z2193⟩,(R Z2861 u64 64)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3885,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1579,Z5493,Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z5852,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u24 Z996 24),Z5002,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u107 Z1815 107),(R (R Z5585 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z6730 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3519,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1254,Z5255,Z1254,Z1254⟩,⟨Z2044,Z5676,Z2044,Z2044⟩,⟨Z2754,(R Z7422 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z486 78),Z3758,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1463 u90 90),Z5373,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2222 43),Z5768,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R Z749 u16 16),Z4936,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,(R (R Z5524 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2335 45),Z6007,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3095⟩,⟨⟨Z1029,Z5021,Z1029,Z1029⟩,⟨Z1859,(R (R Z5601 u26 26) u90 90),Z1859,Z1859⟩,⟨Z2574,(R Z6817 u64 64),Z2574,Z2574⟩,Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29859 ok29859)
