import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 6494001586253917896712) (lf 57349)) (node (lf 57727112241189) (lf 1008913530189774888) (lf 7010555472807673069606) (lf 57727112241189)) (node (lf 117111478853765) (lf 8265042148516679974936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1117002666804314164) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3391789) (lf 801731996492808204) (lf 92918464454789)) (node (lf 11068532859376786292772) (lf 1080973874818842696) (lf 8560118009296671146032) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 116553870114846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 1144024264971190336) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473609) (lf 3359063) (lf 7010528438015769264142) (lf 3288473609)) (node (lf 64325255864371) (lf 1143993478645383184) (lf 9003056057440805912656) (lf 64325255864371)) (node (lf 123709085556937) (lf 8264961092519480180776) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 950373879711924232) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7969822186296669536392) (lf 89619861815312) (lf 747687706687225892) (lf 7969822186296669536392)) (node (lf 136901614297257) (lf 756688303771942936) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 1008918473160097836) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 1071979318270083114) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 3252619) (lf 801715509052981256) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 116561319460910) (lf 1062940780115361830) (lf 89464347826477860678582308)) (node (lf 13893165191) (lf 8855392002071987912728) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1116992771199549494) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3506487) (lf 855780690384781324) (lf 2885804043)) (node (lf 34637770711055) (lf 1117015865977405536) (lf 8560118010396182773810) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 123151745237022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855486620552901755048) (lf 1080987063388209216) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3195235) (lf 7674584206371291693076) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 79169132642320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 7822338313941447966760) (lf 696403) (lf 696403)) (node (lf 70926084186193) (lf 116012436029452) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6509813777) (lf 107212584632344) (lf 8707655926492527198244) (lf 6509813777)) (node (lf 35738356244527) (lf 927825091356885016) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 4295393326) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 122607895576632) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 8781587002582412951560) (lf 13221666949)) (node (lf 128105521225897) (lf 100066497396790) (lf 7010591503803715354666) (lf 128105521225897)) (node (lf 110514274869385) (lf 1144006672784883742) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 9150593966940080570422) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3473729) (lf 936849882931986444) (lf 43432789811215)) (node (lf 62125695688721) (lf 8264825971336519286800) (lf 1098976174204158002) (lf 62125695688721)) (node (lf 53331750412365) (lf 1080973869248479262) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 8265069198701746569292) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3457393) (lf 6789194534027151147028) (lf 14295408773)) (node (lf 135801968418983) (lf 7822338300747308433424) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098997070630109332) (lf 116553870065708) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507057856689) (lf 950356289404665892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29139809902597) (lf 92369915805726) (lf 8707691955289546227748) (lf 29139809902597)) (node (lf 69823216672815) (lf 900803493190074392) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 139646432968750) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 129756533096556) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1122313) (lf 3522847) (lf 1098959680723648524) (lf 1122313)) (node (lf 11476942986) (lf 116561319460928) (lf 8560226092389193351210) (lf 11476942986)) (node (lf 15772262603) (lf 3892690974) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642343) (lf 1144026463994478650) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113259362508938) (lf 3457357) (lf 1062977062656868364) (lf 113259362508938)) (node (lf 131953274978448) (lf 1080943082922557456) (lf 8707746012778725933118) (lf 131953274978448)) (node (lf 53331750363153) (lf 1080987063388209182) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 9150666037728258162766) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677910025) (lf 3219847) (lf 828743703887020052) (lf 1677910025)) (node (lf 66524279136297) (lf 756688302966554648) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 4295442476) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 122606553399332) (lf 2007157) (lf 2007157))) (node (node (lf 56628003282983) (lf 112161125400606) (lf 8707800041680603316260) (lf 56628003282983)) (node (lf 8657575985) (lf 927825091356999704) (lf 8657575985) (lf 8657575985)) (node (lf 106390194929471084095537232) (lf 100059853537332) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056429) (lf 7674485120582419595272) (lf 2056429) (lf 2056429))))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 747672313524437000) (lf 1138821)) (node (lf 57728185999399) (lf 13086752812) (lf 801732001727397926) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 7600977376260437671960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 1117004865827602484) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3457327) (lf 91268055351308) (lf 110511187435657)) (node (lf 61026184060971) (lf 1008918477656555596) (lf 8707718983484380266544) (lf 61026184060971)) (node (lf 130306155323589) (lf 139646432870430) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 1080976068271767616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114910844559503) (lf 3391835) (lf 792711608333107214) (lf 114910844559503)) (node (lf 31339638464533) (lf 954842291477266448) (lf 8781713156148537688168) (lf 31339638464533)) (node (lf 123709085556881) (lf 1008898681950650408) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 116007604584456) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3959676955) (lf 918841536031588368) (lf 7010528450110397169700) (lf 3959676955)) (node (lf 136351858475176) (lf 7379454317788934766616) (lf 136351858475176) (lf 136351858475176)) (node (lf 14564368585) (lf 1008919572671741996) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 116010288939056) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 9002839845076273135624) (lf 1409359877)) (node (lf 101716705222823) (lf 131954482479150) (lf 7010555475006696325162) (lf 101716705222823)) (node (lf 40136939708425) (lf 9150593950447406153752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 927841584031465526) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3277113) (lf 1062946276330831884) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1144046259834699888) (lf 7231979458684443410482) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 109955995140126) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 1144046255204073536) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 3211625) (lf 7010510426915794632724) (lf 46732801122323)) (node (lf 105015777091763) (lf 900799095143661584) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 8265069178910537269288) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991999184976) (lf 14161018892) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 6510092313) (lf 83567380529176) (lf 6789203550022498926628) (lf 6510092313)) (node (lf 35738356211743) (lf 1116976278525018136) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 100059853537326) (lf 1007691) (lf 1007691)) (node (lf 70926621122617) (lf 1071972722542493758) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 1062924287440945160) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 1008913531129298998) (lf 9002839863767970807850) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 3892674590) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 113254932676666) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3178821) (lf 101163660148748) (lf 25840603750407)) (node (lf 35737416605713) (lf 756683904920043536) (lf 855785092860592184) (lf 35737416605713)) (node (lf 62127843434569) (lf 1008918473160097822) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144652) (lf 9371900864724097204300) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3691192343) (lf 3195253) (lf 9002803822876323872788) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 7822347307946563190800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 139646432821292) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 950360687451242532) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88255274414894044227608610) (lf 10939121694) (lf 7231979450987862016036) (lf 88255274414894044227608610)) (node (lf 1564854) (lf 1008889885857579032) (lf 1564854) (lf 1564854)) (node (lf 6510321741) (lf 1080976068271767598) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 639585914816921608) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 792723697592205324) (lf 79790579942186610048679940)) (node (lf 128654337392778) (lf 131952334995520) (lf 9003056036550084984874) (lf 128654337392778)) (node (lf 15772246155) (lf 113254932529182) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642313) (lf 1117009263874179130) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3440975) (lf 129750962896908) (lf 9346855575561)) (node (lf 30240126951443) (lf 7822176171160722800656) (lf 1044939575745380414) (lf 30240126951443)) (node (lf 101553901350691461298487312) (lf 1144046255204073502) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438324303) (lf 9371954912317672259668) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825410057) (lf 3408255) (lf 9002866873271107174420) (lf 3825410057)) (node (lf 66524816023605) (lf 819738698689265688) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826967) (lf 113254932676652) (lf 1826967) (lf 1826967)) (node (lf 66528306044981) (lf 950356289807319082) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 88859811120682653817520134) (lf 116561319460894) (lf 9003056033251550101540) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 1143997876692008984) (lf 1614019) (lf 1614019)) (node (lf 15101313232) (lf 4295442484) (lf 15101313232) (lf 15101313232)) (node (lf 70927023726655) (lf 7674512142180183867400) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1138823) (lf 70926621089857) (lf 9002776794681489833992) (lf 1138823)) (node (lf 57727649128485) (lf 123158389325868) (lf 828753599491670054) (lf 57727649128485)) (node (lf 1630279) (lf 9150503878454858579992) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1008922871206674484) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 855777391849848844) (lf 7379382255801213173892)) (node (lf 61027123601455) (lf 1008919577168183374) (lf 8781695110963702595632) (lf 61027123601455)) (node (lf 129756131049668) (lf 1080963973643681822) (lf 129756131049668) (lf 129756131049668)) (node (lf 136904835899561) (lf 1008919572671742016) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 936845489248256136) (lf 3375457) (lf 8560226076996030562318) (lf 936845489248256136)) (node (lf 11363446580124630417428) (lf 918813493921480720) (lf 1099008060041363564) (lf 11363446580124630417428)) (node (lf 132505178546321) (lf 954855485616947240) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 116009885581324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269909) (lf 1008913528579162128) (lf 8707628904894762926116) (lf 1269909)) (node (lf 136351858360472) (lf 9150341748868272947224) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711950553) (lf 1117009263874179116) (lf 16711950553) (lf 16711950553)) (node (lf 17114800375) (lf 1098994319501459506) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8560145008904202862600) (lf 4630618117)) (node (lf 128104447402121) (lf 10939269172) (lf 9002803834970951778346) (lf 128104447402121)) (node (lf 44535120437257) (lf 9372062965723380514840) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1116992771199598646) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626565) (lf 3473723) (lf 855781789896425484) (lf 42332338626565)) (node (lf 26941189365801) (lf 684626311284719632) (lf 855781794325708850) (lf 26941189365801)) (node (lf 131405532684431) (lf 123151745286174) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 8265069196502723313736) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836929063844724740) (lf 3178861) (lf 6789167512429386874900) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 1008885487811166224) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 9371954888128416448552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991730552880) (lf 950363984509779982) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 352291) (lf 927848735823216664) (lf 8560090981101837107236) (lf 352291)) (node (lf 69823350956063) (lf 918817891967942680) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827027) (lf 139646432919598) (lf 1827027) (lf 1827027)) (node (lf 113643749955258445950943288) (lf 1062965523690389572) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 747678904554258444) (lf 11208302727)) (node (lf 32438747504683) (lf 123156241842234) (lf 8560145027595900534826) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 113254932512798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 136347495432250) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 3342661) (lf 1098982770468175884) (lf 81605370723237347941498886)) (node (lf 62126769446953) (lf 819734300642754576) (lf 936849886153408568) (lf 62126769446953)) (node (lf 62127843434513) (lf 954876376337989662) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 9150666036628746534988) (lf 16175177963) (lf 16175177963))) (node (node (lf 3691175943) (lf 3375481) (lf 7674647256766074994708) (lf 3691175943)) (node (lf 1515577) (lf 9150539902853831098384) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 112155286732844) (lf 974871) (lf 974871)) (node (lf 1085497268139327664) (lf 950367284521107492) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 125905424130181) (lf 100066497314846) (lf 8781505953182282924068) (lf 125905424130181)) (node (lf 17047216310) (lf 819738699360550936) (lf 17047216310) (lf 17047216310)) (node (lf 1040479) (lf 1008922871206674478) (lf 1040479) (lf 1040479)) (node (lf 8523833403) (lf 801715503818178568) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79791760605869320014209030) (lf 3211559) (lf 882795691481792524) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 136352529055808) (lf 1071950178393374762) (lf 24741897609229)) (node (lf 59928820162635) (lf 136347495284766) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820872) (lf 1117024657037197370) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 26939175854089) (lf 3211601) (lf 6272631653468280750094) (lf 26939175854089)) (node (lf 133602945163411) (lf 79167924568080) (lf 1098982771273924670) (lf 133602945163411)) (node (lf 132505178595533) (lf 1008898681950535720) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 9150666047623862812768) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094462601) (lf 3539327) (lf 1044916486001197076) (lf 101715094462601)) (node (lf 35737953443865) (lf 918817891967811608) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 136347495432236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434528969722038816768052) (lf 950363986388828202) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1035927981128999074) (lf 131954482479134) (lf 9003083054849314373668) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 954846689523925016) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 112155286831156) (lf 876647) (lf 876647)) (node (lf 115457138711701987074490430) (lf 6493992579054663139336) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 8560081958509419560968) (lf 1204363)) (node (lf 31339370061833) (lf 109964249595950) (lf 8707718977986822127654) (lf 31339370061833)) (node (lf 13893181639) (lf 8855364980474223640600) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1117024657037197364) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399556) (lf 3359031) (lf 1098971775351734284) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 1080980471888609364) (lf 1062946277673500720) (lf 61026049810471)) (node (lf 61028197523471) (lf 109955995090974) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789159081) (lf 1008922871206674496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1543675923) (lf 3490145) (lf 6493992585651732906004) (lf 1543675923)) (node (lf 1499191) (lf 1143993478645448720) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1144006672785080360) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 70926084202545) (lf 116010422517772) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2080579601) (lf 89620398456856) (lf 6789194542823244169252) (lf 2080579601)) (node (lf 11585104751532957909018) (lf 83566776385560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711884953) (lf 1144037459110920236) (lf 16711884953) (lf 16711884953)) (node (lf 16577880247) (lf 950367285863284792) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 8560172030501967134728) (lf 10000343173)) (node (lf 101716168319113) (lf 116561319460916) (lf 8560090984400371990570) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 900812289282998302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 8855355989767643299894) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 1098976173398310924) (lf 9887797121270128132100)) (node (lf 35737416622121) (lf 7379382255796850196496) (lf 9003056040948131495986) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 918844280247222302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 9150593976835685220424) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 3309935) (lf 8707628896098669903892) (lf 14295408787)) (node (lf 135802102669479) (lf 7527172381168909221904) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 4295344172) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 950360686377500692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1400995) (lf 1008913529116033048) (lf 7010591500505180471332) (lf 1400995)) (node (lf 34638576082975) (lf 1143997876691910680) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 116553870213166) (lf 1728715) (lf 1728715)) (node (lf 113643749955257345633878072) (lf 1062965524495695952) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 828743699054886924) (lf 13355835527)) (node (lf 58827831894059) (lf 112161125400640) (lf 855777396279197738) (lf 58827831894059)) (node (lf 5302231115) (lf 136347495268382) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1080973869248479290) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3457353) (lf 1062963868517138444) (lf 113809185431687)) (node (lf 132503030800529) (lf 918813493921300496) (lf 1062950675720011832) (lf 132503030800529)) (node (lf 62128917192781) (lf 1008922871206674462) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 9150539936938691559502) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282159251) (lf 3473785) (lf 7010591491709087449108) (lf 12282159251)) (node (lf 66524279136309) (lf 9371954874934276915216) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777863) (lf 136347495333932) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1071972720797663268) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026913085091496068) (lf 10939269150) (lf 8560172045895129923620) (lf 1026913085091496068)) (node (lf 8657575999) (lf 9371765728147973521432) (lf 8657575999) (lf 8657575999)) (node (lf 2089183) (lf 1117024657037197358) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 936823494652559368) (lf 2056427) (lf 2056427)))) (node (node (node (lf 92919001325703) (lf 3162411) (lf 1071946878649925644) (lf 92919001325703)) (node (lf 59926672416805) (lf 927851487487967304) (lf 8707664940288851722288) (lf 59926672416805)) (node (lf 59928551661581) (lf 4295393310) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487591464) (lf 954873077803057216) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 26939175837705) (lf 3424597) (lf 9002749776382260445198) (lf 26939175837705)) (node (lf 133052920774802) (lf 954842291477250064) (lf 1044942874280263748) (lf 133052920774802)) (node (lf 114912858284177) (lf 918826688061014056) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 116007603634184) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119309428007049) (lf 89619861585936) (lf 6494001601647080685604) (lf 119309428007049)) (node (lf 94298575369917379513745432) (lf 1080947480969068568) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8120901717) (lf 1008916274136809516) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320661) (lf 1044951123436044330) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1384489) (lf 139651063988254) (lf 6789167522324991524902) (lf 1384489)) (node (lf 117111747322053) (lf 1143997876692058136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 131948912050228) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 7231862342004387381256) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 70927023808625) (lf 7010510420318724866056) (lf 90119)) (node (lf 26940786663433) (lf 4295327779) (lf 8560081975002093977638) (lf 26940786663433)) (node (lf 125908377247941) (lf 8855337958876459368472) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 954875276826345524) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3457325) (lf 828753594659684364) (lf 92919001325701)) (node (lf 26941189349415) (lf 1117002671837872200) (lf 8707691961886615994416) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 123151745187870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 927853678659469376) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957257) (lf 3424599) (lf 8560054940210190172174) (lf 5435957257)) (node (lf 29140480991253) (lf 79168327237648) (lf 1044949471350030416) (lf 29140480991253)) (node (lf 132505178579145) (lf 9150404808059149271080) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 1004417075240370184) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972878684850667656) (lf 89619861864464) (lf 6494019616045590200356) (lf 972878684850667656)) (node (lf 136901614297241) (lf 6715371531134182948888) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 1080976068271767596) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 1098994318964588586) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 7010591485112017682440) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 123156241842222) (lf 1098969577134391334) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 9150539907251877609496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 1144014369366425654) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3522871) (lf 882802288551657484) (lf 10403045515)) (node (lf 61027123585063) (lf 1144037461594194016) (lf 8707691962986127622194) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 131948912001054) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150634525732254580904) (lf 1117015860944044096) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013756563) (lf 3309923) (lf 8707601874500905631764) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 918813493921529872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 8265060171711282511912) (lf 679955) (lf 679955)) (node (lf 70926084186161) (lf 127557509644300) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6510092319) (lf 107212584730648) (lf 8781442902787499622436) (lf 6510092319)) (node (lf 35738356244511) (lf 954846689523761176) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 116553870114862) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 950373883335802942) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 9002947931467330224136) (lf 13221798021)) (node (lf 128104984289417) (lf 107214598045750) (lf 7231952432688632627242) (lf 128104984289417)) (node (lf 128107132035269) (lf 3087368222) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 9371954895824997842998) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863553039) (lf 3506497) (lf 1044936275599491084) (lf 43433863553039)) (node (lf 35737416605737) (lf 8855121781696298680336) (lf 8560145035292481929272) (lf 35737416605737)) (node (lf 62127843434573) (lf 1117002666804314142) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 8265096220299510841420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 3482023) (lf 7010555462912068419604) (lf 954846693886673028)) (node (lf 105015642742935) (lf 8265060158517142978576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 123151745138732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 1004399484933111844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 55528894308389) (lf 107213658325022) (lf 8781478931584518651940) (lf 55528894308389)) (node (lf 69823216672799) (lf 918817891967991832) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 1008916274136809518) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 130856044724334) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 81372450553868) (lf 40133852274697)) (node (lf 15704875170) (lf 123156241842240) (lf 8707800044979138199594) (lf 15704875170)) (node (lf 13758980235) (lf 4295344158) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755017) (lf 1008919572671742010) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113259362508934) (lf 3490125) (lf 1099005860212703244) (lf 113259362508934)) (node (lf 131953274978448) (lf 1116971880478392336) (lf 8560226103384309628990) (lf 131953274978448)) (node (lf 62127843385361) (lf 1117015860944044062) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 9372062995410194464846) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677893641) (lf 3416479) (lf 7231979442191768993812) (lf 1677893641)) (node (lf 66524279136281) (lf 83565836746776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 123151745237036) (lf 1728663) (lf 1728663)) (node (lf 66528306159701) (lf 950352991003951142) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88858040197222780681601030) (lf 112163272884254) (lf 9002947946860493013028) (lf 88858040197222780681601030)) (node (lf 11806492703664705568816) (lf 954846689523875864) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123709958062288) (lf 918834384642424884) (lf 123709958062288) (lf 123709958062288)) (node (lf 2007277) (lf 6272559592575707807752) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 6789167505832317108232) (lf 1204357)) (node (lf 57727112241161) (lf 112161125400620) (lf 7010591501604692099110) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 7822338305145354944536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1144026463994478644) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 3506479) (lf 792726996127137804) (lf 110512261177481)) (node (lf 26941189316623) (lf 1008918479804039244) (lf 855780694814081072) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 100059450884126) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789388489) (lf 1117004865827602496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559497) (lf 3490139) (lf 8560117990604973473806) (lf 114910844559497)) (node (lf 64325255864357) (lf 1008885487811018768) (lf 1062977063999078504) (lf 64325255864357)) (node (lf 132505178579089) (lf 900812289283194920) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 116008409006092) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 954852740864573456) (lf 7231889378995314442276) (lf 3959644171)) (node (lf 136351858475160) (lf 7822176175558769311768) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711885013) (lf 1117005965339246636) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 950360688390766642) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 828737106817253384) (lf 2483101701)) (node (lf 97318121824393) (lf 136350381572142) (lf 7231916403891613597738) (lf 97318121824393)) (node (lf 44535120453641) (lf 9371954879332323426328) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 954863182198341686) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3359035) (lf 1098975073886666764) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1144050657881211000) (lf 7674701316454277955634) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 112155286831134) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976939) (lf 1144050653250650176) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074117) (lf 3260777) (lf 747678910594203668) (lf 46730922074117)) (node (lf 101717107957927) (lf 918813493921579024) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 8265096200508301541416) (lf 1728659) (lf 1728659)) (node (lf 111225898279995991999184944) (lf 14966325260) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6510092305) (lf 107212584779800) (lf 7010564478907416199204) (lf 6510092305)) (node (lf 69823350956087) (lf 1143997876691894296) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 1008906378532012078) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 1071979319612260414) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 1098953084459974664) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 10939269178) (lf 828755798514925610) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 4295327774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 116553870213178) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3195205) (lf 936853181466918924) (lf 43432789794823)) (node (lf 62126769446957) (lf 79167790235664) (lf 8707746009480191049784) (lf 62126769446957)) (node (lf 44535523123217) (lf 1080976068271767582) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148749317144620) (lf 8855446073854818779212) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2080563219) (lf 3277173) (lf 792714906867990548) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 8265069165716397735952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 3892740140) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 1004403882979688484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 13086605342) (lf 7674701308757696561188) (lf 88255274378863047984037892)) (node (lf 17047216310) (lf 1080947480969248792) (lf 17047216310) (lf 17047216310)) (node (lf 6241820749) (lf 1117004865827602478) (lf 6241820749) (lf 6241820749)) (node (lf 1121531562716496056) (lf 666607512983797768) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 801730896981164044) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 131948912074816) (lf 1044928580629102634) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 116553870065694) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 1080987063388209210) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3457359) (lf 130850474541068) (lf 1140973581)) (node (lf 63225610018867) (lf 8264898028930557345808) (lf 9003074061943710777406) (lf 63225610018867)) (node (lf 101553901350691461298454544) (lf 1144050653250650142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438094895) (lf 9150666041026793046100) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 855765301651292180) (lf 84628054252196339615170568)) (node (lf 31339638497305) (lf 83566776270872) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 116553870213164) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 1004399485335765034) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100616656707719) (lf 123156241842206) (lf 1044925282094219300) (lf 100616656707719)) (node (lf 1630403) (lf 900803493190172696) (lf 1630403) (lf 1630403)) (node (lf 123709958062288) (lf 112155286782004) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457138711704186634747998) (lf 666607520231620616) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204359) (lf 70926620958785) (lf 765686712033951752) (lf 1204359)) (node (lf 31338833158153) (lf 10939269166) (lf 7231979452087373643814) (lf 31338833158153)) (node (lf 5302198343) (lf 9371864807339775852568) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 1080987063388209204) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 936842186350477324) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 1008919579315667022) (lf 1044931879163985968) (lf 61026184060943)) (node (lf 129756332400836) (lf 1116992771199516702) (lf 129756332400836) (lf 129756332400836)) (node (lf 128108474212521) (lf 1080977167783411776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114361021636750) (lf 3408225) (lf 8781695092272004923406) (lf 114361021636750)) (node (lf 11363716797751741530148) (lf 954842291477315600) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353681) (lf 1008898681950699560) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202601) (lf 122606955347980) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1261716) (lf 1080971122617221136) (lf 9002776810074652622884) (lf 1261716)) (node (lf 34638576115755) (lf 9371702677753190219800) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 1144030862041055276) (lf 15101272217) (lf 15101272217)) (node (lf 16712130791) (lf 116010423156786) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 8707718961494147710984) (lf 2483200005)) (node (lf 101716705222821) (lf 13086752820) (lf 792727001495896106) (lf 101716705222821)) (node (lf 57729259970569) (lf 92361929850910) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1144014369366474806) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3506491) (lf 882803388063301644) (lf 42334217707533)) (node (lf 35737416622125) (lf 684626311687372816) (lf 8560172053591711318066) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 131948912050206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 8265096218100487585864) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645083369476) (lf 3244397) (lf 7010528441314304147476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 1080943082922835984) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 9150666016837537234984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279994892218925104) (lf 1004407180038225934) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 417827) (lf 1008889885857439768) (lf 8707664933691781955620) (lf 417827)) (node (lf 34638576148527) (lf 1008889885857529880) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827019) (lf 109955995140142) (lf 1827019) (lf 1827019)) (node (lf 113643749955258445950812216) (lf 116011631116356) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 765693303332175884) (lf 13355786375)) (node (lf 25841543503883) (lf 123158389325882) (lf 8707718980185845383210) (lf 25841543503883)) (node (lf 8560262142083443769480) (lf 116553870049310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 139646432968762) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590043146) (lf 3375433) (lf 104462195081228) (lf 81605370723245044590043146)) (node (lf 62126769446929) (lf 79168729759760) (lf 8707908139066776682552) (lf 62126769446929)) (node (lf 53331750395977) (lf 1008919572671741982) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 9372026965513663807564) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268893331) (lf 3408249) (lf 8707664924895688933396) (lf 10268893331)) (node (lf 35737953558581) (lf 9371900831738748370960) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038938879508502) (lf 113254932578348) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 950373881590972452) (lf 1990771) (lf 1990771))) (node (node (lf 92370051022980) (lf 107214597963806) (lf 9002866882067200196644) (lf 92370051022980)) (node (lf 35738356228145) (lf 8264961083723387158552) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 1080987063388209198) (lf 778271) (lf 778271)) (node (lf 8255266875) (lf 828737101985054728) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 936838887815544844) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 139648916504640) (lf 1098971776157646890) (lf 59926403964965)) (node (lf 59928820162629) (lf 139646432821278) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 1144046255204073530) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361898505) (lf 3293521) (lf 6493992582353198022670) (lf 44531361898505)) (node (lf 100067571941522) (lf 79169132527632) (lf 8560226106682844512324) (lf 100067571941522)) (node (lf 114912858316945) (lf 92362466770984) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090831) (lf 9372026976508780085344) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715094446217) (lf 123158389325859) (lf 9003074038853966594068) (lf 101715094446217)) (node (lf 66524816023593) (lf 927825091356770328) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 139646432968748) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 1004407181917274154) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1035920284480454790) (lf 136350381572126) (lf 1071946879858491428) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 1008889885857677336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 113254932676660) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 6567779555349635563528) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 8707655911099364409352) (lf 1335435)) (node (lf 57727649128457) (lf 112161125400622) (lf 9002866883166711824422) (lf 57727649128457)) (node (lf 15503794375) (lf 9150512885654113337368) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 1144050653250650164) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3408183) (lf 93467078639628) (lf 1138699)) (node (lf 34637770743823) (lf 1080987066810892384) (lf 1098975074692530224) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 112155286781982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 1080980466318344256) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422724115) (lf 3514795) (lf 6567779561946705330196) (lf 3422724115)) (node (lf 31339772796967) (lf 819734301314039824) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966672) (lf 7527172394363048755240) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 70926084186217) (lf 116011227922444) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4362330137) (lf 107212584501272) (lf 7010555471708161441828) (lf 4362330137)) (node (lf 11585104751532957843482) (lf 83567179038744) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9150593986187708924056) (lf 1117024657037197356) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114783975) (lf 1071979319209607224) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 882780302345797640) (lf 11074084997)) (node (lf 128105521160357) (lf 123156241842228) (lf 8707664936990316838954) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 1008898681950502942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 8265069186607118663734) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 3375425) (lf 97865125216268) (lf 9887797121270329483268)) (node (lf 62125695688745) (lf 7526956208386795044880) (lf 1044932978675613746) (lf 62125695688745)) (node (lf 8781650092016033906830) (lf 927851479636181022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 9371954905720602493000) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876933) (lf 3375473) (lf 9002776801278559600660) (lf 10268876933)) (node (lf 105015642841255) (lf 7822320286348798918672) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 109955994992684) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 950363984912433172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 1080971123154092056) (lf 7231952429390097743908) (lf 1466531)) (node (lf 69823216705583) (lf 819738698689445912) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056403) (lf 123151745286190) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 1071972723750453328) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 855765297221763084) (lf 11208417415)) (node (lf 90067113590792198824411146) (lf 112163272884288) (lf 8560172049193664806954) (lf 90067113590792198824411146)) (node (lf 7181279307) (lf 139646432804894) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 927853678659469370) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174434898054) (lf 3375437) (lf 1071971067906097164) (lf 79174434898054)) (node (lf 11879645328) (lf 927820693310259216) (lf 1098979472739041336) (lf 11879645328)) (node (lf 53331750395921) (lf 1080980466318344222) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 8855446074954330406990) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159239) (lf 3506553) (lf 7674674278363839266836) (lf 12282159239)) (node (lf 35737953558569) (lf 9150666003643397701648) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 139646432870444) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 1098994318561935396) (lf 16577880243) (lf 16577880243))) (node (node (lf 125355399856260) (lf 13086752798) (lf 8707745998485074772004) (lf 125355399856260)) (node (lf 4362543153) (lf 83567179153432) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1144046255204073518) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 1062924286097981448) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 110511187370119) (lf 3195179) (lf 1098968476816801804) (lf 110511187370119)) (node (lf 59926672416781) (lf 954873085252239432) (lf 9002812845468741419056) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 109955995041822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 1008916274136809536) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44531361882121) (lf 3473749) (lf 738668412804562958) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 1008885487811002384) (lf 1062957272789778500) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 1008898681950601256) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 950349690455752712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 828746454143238280) (lf 107212047630352) (lf 6789149506826970382372) (lf 828746454143238280)) (node (lf 94300641436780481776877608) (lf 1116976278524903448) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 5973385241) (lf 1080973869248479276) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 1062965521945559082) (lf 16443662549) (lf 16443662549))) (node (node (lf 26940786663461) (lf 92369916002344) (lf 8707628905994274553894) (lf 26940786663461)) (node (lf 125907840344261) (lf 7527172385566955733016) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 136347495432244) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 7674584199774221926408) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 70927023808609) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 10939269164) (lf 8707655927592038826022) (lf 57727649128487)) (node (lf 117111747289221) (lf 9150485864056349065240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1008918473160097844) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3359023) (lf 936839987327189004) (lf 110511187370117)) (node (lf 34637904994347) (lf 927853686511222860) (lf 9002839867066505691184) (lf 34637904994347)) (node (lf 130306155323595) (lf 131948911951902) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 954875276826345536) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436219409) (lf 3490135) (lf 6789194530728616263694) (lf 5436219409)) (node (lf 64324987412517) (lf 79169132544016) (lf 1062963869859545168) (lf 64324987412517)) (node (lf 114912724066449) (lf 92363272175656) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374734) (lf 1044951121154342920) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972878684850651272) (lf 107212047908880) (lf 6567806592340562624548) (lf 972878684850651272)) (node (lf 136901614182553) (lf 756688304174596120) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901657) (lf 1117004865827602476) (lf 8120901657) (lf 8120901657)) (node (lf 1117027414004498644) (lf 116009886285866) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7674674271766769500168) (lf 1089541)) (node (lf 101716168335525) (lf 123158389325870) (lf 6567833617236861780010) (lf 101716168335525)) (node (lf 1646665) (lf 9371900836136794882072) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 900819985864589366) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3178809) (lf 936845484885409804) (lf 11476787339)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 9002839868166017318962) (lf 61026049777679)) (node (lf 131405666967755) (lf 136347495383070) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579047833768) (lf 1144037459110920256) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3342691) (lf 9002749779680795328532) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 954842291477364752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 8855355982071061905448) (lf 1745107) (lf 1745107)) (node (lf 70926084153425) (lf 129756532932620) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 4362280977) (lf 83567178965016) (lf 9002803831672416895012) (lf 4362280977)) (node (lf 69823350956091) (lf 1008889885857513496) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 123151745187886) (lf 761883) (lf 761883)) (node (lf 70926621139049) (lf 1062965523287736382) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 882795696851320965) (lf 3293455) (lf 936823497874341896) (lf 882795696851320965)) (node (lf 6789194545579406164104) (lf 954870335600754742) (lf 8560118005998136262698) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 3490021406) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 109955995140154) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 3522881) (lf 1062950674377408524) (lf 25840603750411)) (node (lf 26941055115281) (lf 9150269686876188377104) (lf 8707718987882426777656) (lf 26941055115281)) (node (lf 44535523155985) (lf 1144024264971190302) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 8855392030659290234956) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3506545) (lf 7231916391796985692180) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855355968876922372112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778329) (lf 131948911902764) (lf 778329) (lf 778329)) (node (lf 132506789224625) (lf 950357388916310052) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29140078338053) (lf 10939105310) (lf 9002839860469435924516) (lf 29140078338053)) (node (lf 69823216607263) (lf 927825091356950552) (lf 69823216607263) (lf 69823216607263)) (node (lf 1126021966727823514) (lf 927853678659469358) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1121531563521933496) (lf 134154579607668) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 747687700647411724) (lf 40134926016521)) (node (lf 128654337392778) (lf 123158389325888) (lf 9002947950159027896362) (lf 128654337392778)) (node (lf 15772278987) (lf 109955994992670) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 1080977167783411770) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113259295359110) (lf 3359055) (lf 127551939608588) (lf 113259295359110)) (node (lf 1466419) (lf 1143993478645268496) (lf 9002947961154144174142) (lf 1466419)) (node (lf 62128917192721) (lf 1144037459110920222) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 8855446078252865290324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 3359103) (lf 8560145015501272629268) (lf 3825410069)) (node (lf 35737953542185) (lf 83565970964504) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 109955995140140) (lf 1827015) (lf 1827015)) (node (lf 66528306159669) (lf 950373881725190182) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952419553314) (lf 113262784528414) (lf 936838891037130788) (lf 88859811120685952419553314)) (node (lf 1597507) (lf 1008889885857628184) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1008906378532012084) (lf 123709958062288) (lf 123709958062288)) (node (lf 16779215084) (lf 6789068426640514777096) (lf 16779215084) (lf 16779215084))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 7674611221371986198536) (lf 1335429)) (node (lf 31339370061861) (lf 123151745122339) (lf 8560118003799113007142) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 8265060162915189489688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1008919572671742004) (lf 1925315) (lf 1925315))) (node (node (lf 110512261243017) (lf 3522863) (lf 801734195516096524) (lf 110512261243017)) (node (lf 61026184060967) (lf 1080976073842098252) (lf 8707746005082144538672) (lf 61026184060967)) (node (lf 114362968260804) (lf 100059853537310) (lf 114362968260804) (lf 114362968260804)) (node (lf 132506789388457) (lf 1144026463994478656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96766755192968) (lf 3539291) (lf 8560145012202737745934) (lf 96766755192968)) (node (lf 64325255864341) (lf 1116971880478523408) (lf 1071984263253835880) (lf 64325255864341)) (node (lf 132506252353737) (lf 918826688061112360) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 116009482878988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 954870333050617872) (lf 7674611236765148987428) (lf 1269907)) (node (lf 1116994424628641944) (lf 8264898033328603856920) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14564368537) (lf 1144027563506122796) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 950363986925699122) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7231979435594699227144) (lf 4630585349)) (node (lf 128104984289447) (lf 136352529055790) (lf 8560081977201117233194) (lf 128104984289447)) (node (lf 57729259986953) (lf 9150666008041444212760) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1008906378532094006) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820593553129611) (lf 3391803) (lf 96765613572108) (lf 909820593553129611)) (node (lf 91277957943850287122137102) (lf 684626310210977808) (lf 8707718984583891894322) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 113254932676638) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742763) (lf 8265060189303468556360) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 3309929) (lf 6494019607249497178132) (lf 46732801155093)) (node (lf 101717107957911) (lf 927820693310537744) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 8855446054063609479208) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 1004396184921784334) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 303139) (lf 900827138058944536) (lf 7231925407792333471780) (lf 303139)) (node (lf 35738356146207) (lf 83567179055128) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007643) (lf 4295442478) (lf 1007643) (lf 1007643)) (node (lf 70926621024313) (lf 950373883738456132) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 792711602964119564) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 13086752826) (lf 7231979454286396899370) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 109955994976286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 123151745286202) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3227973) (lf 1062953972912341004) (lf 43433863667727)) (node (lf 62125695672337) (lf 79167924453392) (lf 882806690624864312) (lf 62125695672337)) (node (lf 62128917192783) (lf 1117004865827602462) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 9150593979034708475980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080563207) (lf 3309941) (lf 6789203541226405904404) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 8265096187314162008080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 4295393324) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 950363985986175012) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88255274414891845003001860) (lf 10939170846) (lf 8560145024297365651492) (lf 88255274414891845003001860)) (node (lf 17047216310) (lf 1116976278525083672) (lf 17047216310) (lf 17047216310)) (node (lf 794719) (lf 1008919572671741998) (lf 794719) (lf 794719)) (node (lf 1121530463204868280) (lf 738665108095467528) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 828752495148040204) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 131954482479168) (lf 9003074050948594499626) (lf 26941055131661)) (node (lf 1679437) (lf 123151745138718) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1117015860944044090) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3490127) (lf 134149009473548) (lf 26939175854093)) (node (lf 63225878454323) (lf 8855193839290336739344) (lf 1062953974254895166) (lf 63225878454323)) (node (lf 114912858317001) (lf 92362466754600) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834670) (lf 9372026969911710318676) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84122774184073) (lf 3473791) (lf 882786899415564308) (lf 84122774184073)) (node (lf 66524279119913) (lf 83567178924056) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 123151745286188) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 950357389318963242) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 127005875314855) (lf 123158389325854) (lf 9003074047650059616292) (lf 127005875314855)) (node (lf 1663171) (lf 918817891968090136) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 123151745237044) (lf 843877) (lf 843877)) (node (lf 115457138711704186634616894) (lf 6125057697579801018376) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335431) (lf 70926084087873) (lf 7010555456314998652936) (lf 1335431)) (node (lf 57728185999397) (lf 13086752814) (lf 7674701309857208188966) (lf 57728185999397)) (node (lf 6912811079) (lf 7822347312344609701912) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 1117015860944044084) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793297612932) (lf 3506485) (lf 1044928579017981964) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 1008922875703066708) (lf 8781713125362212110384) (lf 34637770743847)) (node (lf 1695823) (lf 1144014369366392862) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 1117005965339246656) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114361021636744) (lf 3440993) (lf 1044913187466313742) (lf 114361021636744)) (node (lf 11363716797751741530132) (lf 1008885487811067920) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8855446076609906966728) (lf 1080956277062369320) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913489) (lf 116010288283660) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228112399) (lf 1116999919636250640) (lf 765702105196740644) (lf 4228112399)) (node (lf 11584834533905444192282) (lf 83565971079192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885001) (lf 1080987063388209196) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 950363987328352312) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 855758704581525512) (lf 4630683653)) (node (lf 97318121808009) (lf 109964249595956) (lf 6789203553321033809962) (lf 97318121808009)) (node (lf 57729796874249) (lf 92362466721822) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 8265042165009354391606) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 1044932977064558604) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 684626312090026000) (lf 9002947954557074407474) (lf 26941189365777)) (node (lf 8191291231262545068174) (lf 136347495432222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 9150539933640156676168) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876947) (lf 3162479) (lf 7231889370199221420052) (lf 10268876947)) (node (lf 135802505339063) (lf 1116971880478670864) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 9372026945722454507560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1071979316391034894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 1008895936929988632) (lf 9002812838871671652388) (lf 1351843)) (node (lf 34638576148511) (lf 1080947480969199640) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 112155286831150) (lf 2056415) (lf 2056415)) (node (lf 113643491687329514818043960) (lf 122608700883012) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 792714901499052044) (lf 10134610055)) (node (lf 58827026571307) (lf 109962102112320) (lf 8781505956480817807402) (lf 58827026571307)) (node (lf 8560262142083443753096) (lf 123151745122334) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 927851479636181050) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590043142) (lf 3408201) (lf 1062957271447273484) (lf 81605370723245044590043142)) (node (lf 91880723694654925561987088) (lf 79169132412944) (lf 1044936277210497080) (lf 91880723694654925561987088)) (node (lf 62127843418185) (lf 1080977167783411742) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 9372062994310682837068) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893319) (lf 3424633) (lf 9002812830075578630164) (lf 10268893319)) (node (lf 31339772813353) (lf 8855446040869469945872) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777875) (lf 123151745187884) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 1062965521542905892) (lf 7852679219) (lf 7852679219))) (node (node (lf 125355601207458) (lf 10939219998) (lf 855774097744314404) (lf 125355601207458)) (node (lf 4362592313) (lf 8855256894083166552088) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 1117015860944044078) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 855758700151930888) (lf 2089211) (lf 2089211)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 1044925280483049484) (lf 84122371432583)) (node (lf 59926403964941) (lf 139651063988288) (lf 6789203556619568693296) (lf 59926403964941)) (node (lf 44535388872717) (lf 100059182432286) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 918844280247222336) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473615) (lf 3375445) (lf 6567779558648170446862) (lf 3288473615)) (node (lf 133053122240674) (lf 900799095143497744) (lf 9002947964452679057476) (lf 133053122240674)) (node (lf 123709085573321) (lf 1008898681950552104) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 9372063005305799114848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119307280490633) (lf 734170311808974864) (lf 1062930884510711828) (lf 119307280490633)) (node (lf 66524816023577) (lf 954846689523646488) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 918844280247222316) (lf 6510288981) (lf 6510288981)) (node (lf 13724918087123332661300) (lf 950367284923760682) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 8486322021408760414342) (lf 136352529055774) (lf 1098968477622763556) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 1080947480969347096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 116553870213172) (lf 942187) (lf 942187)) (node (lf 140204578824383) (lf 6789140484234552836104) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 7674647250169005228040) (lf 1597579)) (node (lf 57728185999369) (lf 112163272884270) (lf 855775197255942182) (lf 57728185999369)) (node (lf 13490512007) (lf 9371873814539030609944) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 100059853570102) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3424567) (lf 801737494051029004) (lf 1006739467)) (node (lf 61027123585067) (lf 1080987068958376032) (lf 7010591508201761865778) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 113254932627486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063176) (lf 1117009263874179136) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10134659219) (lf 3539297) (lf 6789140490831622602772) (lf 10134659219)) (node (lf 34638441930791) (lf 7822239221555506102288) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906933904) (lf 7822320299542938452008) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 122608297689100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509813785) (lf 89620398571544) (lf 7674638258362913259556) (lf 6509813785)) (node (lf 1564735) (lf 900803493190008856) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 1144046255204073516) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 1098994319904112696) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 8560226073697495678984) (lf 13221568645)) (node (lf 128104447385737) (lf 123158389325876) (lf 9002812842170206535722) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 1080956277062172702) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 8265096208204882935862) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3408193) (lf 855785088431357964) (lf 1171471)) (node (lf 35737416622097) (lf 7600743184681767469072) (lf 9003074055346641010738) (lf 35737416622097)) (node (lf 1712209) (lf 954873077803057182) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 9150666034429723279432) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295441557) (lf 3408241) (lf 765693309103718420) (lf 14295441557)) (node (lf 105015642841239) (lf 8265042144118633463824) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 112155286683692) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507191877809) (lf 950352990869733412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351717) (lf 1116999920173121560) (lf 7674674287159932289060) (lf 1351717)) (node (lf 69823216705567) (lf 83566776451096) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 131948912050222) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 116012436422736) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 882786895388639244) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 113262784528448) (lf 8707746001783609655338) (lf 90068884532267570048622626)) (node (lf 5167996939) (lf 3490037790) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 1008918473160097850) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927820697673220230) (lf 3391821) (lf 1098992666072973324) (lf 927820697673220230)) (node (lf 16107577512) (lf 954842291477135376) (lf 7674728344649111994430) (lf 16107577512)) (node (lf 62127843418129) (lf 1117009263874179102) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152652) (lf 9150593980134220103758) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 819738705199775878) (lf 3539321) (lf 8707691946493453205524) (lf 819738705199775878)) (node (lf 35737953558553) (lf 9372026932528314974224) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 100059853537324) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 1099000915631702052) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368103) (lf 109962102112286) (lf 882795695508586532) (lf 1368103)) (node (lf 70922862534705) (lf 900803493190123544) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510321745) (lf 1144050653250650158) (lf 6510321745) (lf 6510321745)) (node (lf 17114816747) (lf 74775380721672) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 110512261111943) (lf 3244331) (lf 90168543707148) (lf 110512261111943)) (node (lf 59926403915789) (lf 1008916278633300040) (lf 801737499285536816) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 112155286732830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 1080973869248479296) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 3490133) (lf 6494019603950962294798) (lf 3288473613)) (node (lf 31339638579237) (lf 1080943082922672144) (lf 1098986069808808004) (lf 31339638579237)) (node (lf 123709085573265) (lf 1116985074618105896) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 950352988990685192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972861642219094152) (lf 107212047761424) (lf 7010510435711887654948) (lf 972861642219094152)) (node (lf 94300641405253634983526424) (lf 1143997876691779608) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510288969) (lf 1117002666804314156) (lf 6510288969) (lf 6510288969)) (node (lf 16712114405) (lf 1062972119015325738) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338833174565) (lf 107213658521640) (lf 9002776811174164250662) (lf 31338833174565)) (node (lf 112713432342661) (lf 7600959361861928157208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 139646432968756) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 8560027915313891016712) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 1106053) (lf 70927023808577) (lf 8560036922513145774088) (lf 1106053)) (node (lf 31338833174537) (lf 4496818220) (lf 7010564480006927826982) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 9371846792941266337816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1080976068271767604) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3408175) (lf 1062940778772611084) (lf 92919001391241)) (node (lf 26941189349391) (lf 954875284275494988) (lf 828759097049808944) (lf 26941189349391)) (node (lf 130305886871749) (lf 136347495333918) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 1008918473160097856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 3359067) (lf 7010555459613533536270) (lf 97316511015049)) (node (lf 64324987412501) (lf 918813493921431568) (lf 1098992666878574672) (lf 64324987412501)) (node (lf 132506252353741) (lf 918826688061063208) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 1062965519663857672) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1269787) (lf 900827137522073616) (lf 6789167521225479897124) (lf 1269787)) (node (lf 101717040758936) (lf 756688304577249304) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272277) (lf 1144026463994478636) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 122606956052522) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3293443) (lf 8707691939896383438856) (lf 872488965)) (node (lf 128104447402149) (lf 131952334995502) (lf 6789194546121779052586) (lf 128104447402149)) (node (lf 57729259987013) (lf 8855446045267516456984) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 918834384642506806) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3211577) (lf 1044931877552914444) (lf 13624270987)) (node (lf 61027123585039) (lf 1117024662070427760) (lf 828760196561436722) (lf 61027123585039)) (node (lf 114912858300559) (lf 139646432919582) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052578913616040) (lf 1117024657037197376) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46730922074131) (lf 3178857) (lf 738671711339446292) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 1008885487811117072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 9371864816135868874792) (lf 1728707) (lf 1728707)) (node (lf 70926084153393) (lf 129757338238988) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6509764625) (lf 89620398735384) (lf 792723702961012772) (lf 6509764625)) (node (lf 35738356211759) (lf 1080947480969183256) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007699) (lf 100059450884142) (lf 1007699) (lf 1007699)) (node (lf 70926621122665) (lf 1062972120357503038) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 1044909888931430408) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 1008906383028650038) (lf 8707691958588081111082) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 100059182366750) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 112155286831162) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 3547567) (lf 1098979471933243404) (lf 43432789794827)) (node (lf 62125695672361) (lf 9371630615761105649680) (lf 9002866893062316474424) (lf 62125695672361)) (node (lf 53331750412361) (lf 954875276826345502) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 9150539935839179931724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080579607) (lf 3178869) (lf 8707655917696434176020) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 9371864802941729341456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 136347495284780) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 1004400584444756004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88253503491431971867082756) (lf 13086588958) (lf 828752499980042276) (lf 88253503491431971867082756)) (node (lf 96114251527134608588390430) (lf 954846689523826712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321749) (lf 1008918473160097838) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521802424) (lf 134155384914036) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 765702099425329164) (lf 40134926082057)) (node (lf 128654337392778) (lf 131948912050211) (lf 8707908131370195288106) (lf 128654337392778)) (node (lf 13893197963) (lf 112155286683678) (lf 13893197963) (lf 13893197963)) (node (lf 66527500738633) (lf 1008922871206674490) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3408207) (lf 1099008059235991564) (lf 1187857)) (node (lf 32439284441139) (lf 756683906530738192) (lf 8707908142365311565886) (lf 32439284441139)) (node (lf 101553901283135817486237712) (lf 1117024657037197342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856700463) (lf 9150593983432754987092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 3383707) (lf 8707718968091217477652) (lf 31337759285257)) (node (lf 35737953542169) (lf 83566373617688) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 112155286831148) (lf 2023647) (lf 2023647)) (node (lf 66528306045013) (lf 116009617850406) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88859811084653856798556166) (lf 116559171977246) (lf 8707908128071660404772) (lf 88859811084653856798556166)) (node (lf 565315) (lf 1080947480969297944) (lf 565315) (lf 565315)) (node (lf 15101313240) (lf 1116992771199516724) (lf 15101313240) (lf 15101313240)) (node (lf 2089087) (lf 7010429355525432049672) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 70926621089889) (lf 8707628889501600137224) (lf 1597573)) (node (lf 26940786647049) (lf 123156241842220) (lf 8707691956389057855526) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 8855355973274968883224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1117005965339246644) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 828755793682972684) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 1117004870861127756) (lf 8707908134668730171440) (lf 34637904994319)) (node (lf 129756332400842) (lf 1008906378532012062) (lf 129756332400842) (lf 129756332400842)) (node (lf 136904835899593) (lf 954876376337989696) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114358941237384) (lf 3318163) (lf 7674728318260832927758) (lf 114358941237384)) (node (lf 64324987297813) (lf 79169132593168) (lf 1099005861018108008) (lf 64324987297813)) (node (lf 123709085524113) (lf 927833887450071080) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084202605) (lf 122606552645644) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269899) (lf 1008895936393117712) (lf 8560054952304818077732) (lf 1269899)) (node (lf 1116994424628641944) (lf 8855193843688383250456) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101272265) (lf 1008922871206674476) (lf 15101272265) (lf 15101272265)) (node (lf 16712130803) (lf 1004407182454145074) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 7674701293364533772296) (lf 2483134469)) (node (lf 101716168335497) (lf 139651063988270) (lf 8707655929791062081578) (lf 101716168335497)) (node (lf 57729796874309) (lf 9372026936926361485336) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1080963973643763766) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3440955) (lf 828760191729549324) (lf 42332338626571)) (node (lf 1450033) (lf 684626311150501904) (lf 9002866889763781591090) (lf 1450033)) (node (lf 131405532717199) (lf 116553870213150) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960491) (lf 8855355999663247949896) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122309) (lf 3342697) (lf 6567806583544469602324) (lf 46732801122309)) (node (lf 135802102669491) (lf 954842291477413904) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 9150593959243499175976) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991998988336) (lf 950360685974847502) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 319523) (lf 918841536568459288) (lf 7674647265562168016932) (lf 319523)) (node (lf 69823350956079) (lf 900803493190025240) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608356753915930) (lf 123151745237038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643749955258445950943320) (lf 1044951125180874820) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 738671705165299724) (lf 10134560903)) (node (lf 1400875) (lf 112163272884282) (lf 7674701312056231444522) (lf 1400875)) (node (lf 8560226109437932765320) (lf 112155286667294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 131948912050234) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 1071961172301299724) (lf 81604190059559036492267526)) (node (lf 35737416572945) (lf 79168327106576) (lf 9002947957855609290808) (lf 35737416572945)) (node (lf 53331750412305) (lf 1144026463994478622) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429720636300764741676) (lf 9371954907919625748556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691241495) (lf 3252619) (lf 7010564470111323176980) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8855391997673941401616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 109955995041836) (lf 581655) (lf 581655)) (node (lf 1085498367650955440) (lf 1004407181514620964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88255274414894044026257412) (lf 13086654494) (lf 8707718976887310499876) (lf 88255274414894044026257412)) (node (lf 2080959) (lf 1143997876691959832) (lf 2080959) (lf 2080959)) (node (lf 778319) (lf 1080977167783411758) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 792708304429219848) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605869319544422404) (lf 3162407) (lf 855774093314916364) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 136350381572160) (lf 1062942979138617386) (lf 59926672416811)) (node (lf 44535388921925) (lf 131948911902750) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 1144037459110920250) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973577) (lf 3539279) (lf 6051198666989325418510) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 9150341744470226436112) (lf 1071961173509652542) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 92363272060968) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 9372062998708729348180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094462613) (lf 3506559) (lf 9002947938064399990804) (lf 101715094462613)) (node (lf 66524279119897) (lf 900803493189894168) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 131948912050220) (lf 2023575) (lf 2023575)) (node (lf 13724918087124272316468) (lf 950360687853895722) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 819747502366670982) (lf 131952334995486) (lf 1062939680603734052) (lf 819747502366670982)) (node (lf 1613893) (lf 927825091357048856) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 109955995140148) (lf 876645) (lf 876645)) (node (lf 115457138711704186097745982) (lf 6272631650169745866760) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 7674638242969750470664) (lf 1597575)) (node (lf 57727112224777) (lf 109962102112302) (lf 8560145025396877279270) (lf 57727112224777)) (node (lf 4899528711) (lf 8265069170114444247064) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 1144037459110920244) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399558) (lf 3522869) (lf 1062942977795899404) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 1008922877850550356) (lf 9003074054247129382960) (lf 25841409253391)) (node (lf 61028331806735) (lf 4295442462) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803241) (lf 1144027563506122816) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3473761) (lf 6272631656766815633428) (lf 1204243)) (node (lf 11363716797751741415444) (lf 1080943082922737680) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8265082710607389065360) (lf 1116985074618204200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926084202577) (lf 122607358050316) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86441664369572064459407374) (lf 1144021517400522768) (lf 6567833613938326896676) (lf 86441664369572064459407374)) (node (lf 11585104751532957909034) (lf 83566373732376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564270233) (lf 1117015860944044076) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 1004407182856798264) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 7674728314962298044424) (lf 4630814725)) (node (lf 128104984289445) (lf 112163272884276) (lf 7010564482205951082538) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 92363272028190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 8265060179407863906358) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797105876965343236) (lf 3162431) (lf 1062947375842476044) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 684626312492679184) (lf 936846587618525234) (lf 62125695688749)) (node (lf 8781650092566125297806) (lf 139646432968734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 8855446071655795523656) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 3285391) (lf 8560054943508725055508) (lf 117108257235091)) (node (lf 101717107859607) (lf 1143993478645547024) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 3490037804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 950352989795991572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368227) (lf 1008889885857701912) (lf 801730902215770148) (lf 1368227)) (node (lf 69823216705591) (lf 1116976278525034520) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 113254932676654) (lf 1826971) (lf 1826971)) (node (lf 113643749955258445145505848) (lf 1044951125986181200) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 801722100888010764) (lf 11208351879)) (node (lf 32438747488267) (lf 109964249595968) (lf 9002866885365735079978) (lf 32438747488267)) (node (lf 1663051) (lf 131948911886366) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1008916274136809530) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3424585) (lf 107760730013708) (lf 113809185431691)) (node (lf 91882494649641645491191848) (lf 900799095143383056) (lf 9003074058645175894072) (lf 91882494649641645491191848)) (node (lf 44535388905489) (lf 1117005965339246622) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 8265096221399022469198) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282175639) (lf 3449251) (lf 801722106122747924) (lf 12282175639)) (node (lf 31339772813337) (lf 9150593946049359642640) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827033) (lf 131948911951916) (lf 1827033) (lf 1827033)) (node (lf 16577896691) (lf 1062972118612672548) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026913085091496068) (lf 13086703646) (lf 7674728330355460833316) (lf 1026913085091496068)) (node (lf 70922862583865) (lf 9150404799263056248856) (lf 70922862583865) (lf 70922862583865)) (node (lf 1827023) (lf 1144037459110920238) (lf 1827023) (lf 1827023)) (node (lf 2056435) (lf 882780298318807048) (lf 2056435) (lf 2056435)))) (node (node (node (lf 92918464454791) (lf 3457321) (lf 1062939679260966924) (lf 92918464454791)) (node (lf 26941055082509) (lf 918844288233209928) (lf 7010564485504485965872) (lf 26941055082509)) (node (lf 59928820162573) (lf 3892740126) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 927851479636181056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140957193) (lf 3391829) (lf 6789140487533087719438) (lf 1140957193)) (node (lf 1089971177395601554) (lf 918813493921415184) (lf 936856483223175236) (lf 1089971177395601554)) (node (lf 132505178595529) (lf 92363272126504) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 9372063014101892137072) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119309428007061) (lf 878285499884830736) (lf 1098959681529741332) (lf 119309428007061)) (node (lf 66524279021593) (lf 1008889885857398808) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 954873077803057196) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 950373881993625642) (lf 16712114419) (lf 16712114419))) (node (node (lf 1035927981061849222) (lf 139648916504606) (lf 6494019617145101828134) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 1116976278525181976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 123151745286196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 7010501413119470108680) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 9002812823478508863496) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 116559171977262) (lf 8560226090190170095654) (lf 89462576903014139050622984)) (node (lf 15503843527) (lf 8265096191712208519192) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1008906378532044854) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3473719) (lf 828759092217905164) (lf 2885787659)) (node (lf 61026049810447) (lf 1117015863829921888) (lf 7231952437086679138354) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 116553870163998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 1144030862041055296) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013707411) (lf 3162467) (lf 7010501419716539875348) (lf 12013707411)) (node (lf 34638307680295) (lf 8264961079325340647440) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 8265042157312772997160) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 116011630624780) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 4362330129) (lf 107212584615960) (lf 8560081973902582349860) (lf 4362330129)) (node (lf 35738356244535) (lf 918817891967926296) (lf 35738356244535) (lf 35738356244535)) (node (lf 761939) (lf 1144050653250650156) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 116010825809976) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 8707800026287440527368) (lf 11074183301)) (node (lf 101716705222793) (lf 131954482479156) (lf 801734200750653482) (lf 101716705222793)) (node (lf 128106595147973) (lf 1116985074618007582) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 8855446061760190873654) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3440961) (lf 882806686598234124) (lf 25840603766799)) (node (lf 62126769446959) (lf 7822104113566684741648) (lf 1062947377185128498) (lf 62126769446959)) (node (lf 44535523156041) (lf 1008916274136809502) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250155) (lf 9372062992111659581512) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 3441009) (lf 6567833605142233874452) (lf 117108257235077)) (node (lf 135802505322675) (lf 8855337954478412857360) (lf 135802505322675) (lf 135802505322675)) (node (lf 972894631594852500) (lf 113254932529196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057856721) (lf 1004396186398179364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29140078370853) (lf 1144021517937393688) (lf 8560118002699601379364) (lf 29140078370853)) (node (lf 34638307647519) (lf 83567179104280) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 136347495432238) (lf 2056395) (lf 2056395)) (node (lf 136905641107641) (lf 127557509841000) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 1062930883167813644) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 116559171977280) (lf 882798994043469866) (lf 90068884478223274941366282)) (node (lf 13893214411) (lf 100059182383134) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1080976068271767610) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3440973) (lf 114357799878668) (lf 927820697673220230)) (node (lf 16107577488) (lf 1008885487810887696) (lf 8560172060188781084734) (lf 16107577488)) (node (lf 62128917192777) (lf 1144030862041055262) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 9371954909019137376334) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3187075) (lf 9002839851673342902292) (lf 1253401)) (node (lf 66524816023607) (lf 9372062961325334003728) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 1008906378532012076) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 116009483632676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724216359) (lf 109964249595934) (lf 8560226089090658467876) (lf 30239724216359)) (node (lf 8657575993) (lf 918817891968040984) (lf 8657575993) (lf 8657575993)) (node (lf 8657838161) (lf 100059450884148) (lf 8657838161) (lf 8657838161)) (node (lf 2056437) (lf 6493893499862860808200) (lf 2056437) (lf 2056437)))) (node (node (node (lf 84122371432581) (lf 3326251) (lf 792724797103849484) (lf 84122371432581)) (node (lf 11068262641749675245580) (lf 1008916280780783688) (lf 7010591507102250238000) (lf 11068262641749675245580)) (node (lf 100344827885064449117683724) (lf 113254932578334) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 1117002666804314176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957261) (lf 3539285) (lf 6789167509130851991566) (lf 5435957261)) (node (lf 31339638579221) (lf 1116971880478507024) (lf 8781695128555888640080) (lf 31339638579221)) (node (lf 132505178595473) (lf 819747495453573160) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 950367282642059272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972878684850667668) (lf 89619861766160) (lf 8560036937906308562980) (lf 972878684850667668)) (node (lf 101717107875993) (lf 756688303235072024) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 1144024264971190316) (lf 8120967257) (lf 8120967257)) (node (lf 16712114389) (lf 1071972721200316458) (lf 16712114389) (lf 16712114389))) (node (node (lf 22542605918217) (lf 1008898686447255592) (lf 765703204708368422) (lf 22542605918217)) (node (lf 125908377215173) (lf 7822320290746845429784) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1008916274136809524) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 738665114269679624) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p35632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3610490170ee21b348064771836a4e949bd825b203a082480b803f1fb23fa413d83070ee240fa9d2c209202e06d400481db27473f6431d827b207d4dd612d901d041206d49d19355044a4dd481253a38412405c0da93a1204a08941469004a74306d49bac2ff06023fa4821803f0c7e076a148c3eb00b212c432a8422851f0a441479374a73f0294132425b836a096c9c3cfe9007e047c0ed85fd05f10976356825ca70b1c9c82246b38d661ad42e2494787da171212dc25b103b40343b6c1b50eda17ec2fe82f90032099a3b6c1b503b6002400582f90c16099a12dc209202e096c366c26d1fb1096e40e831910f6410c1869025047640f41278209044a4d5480b825b0c761904366903f206e11e47ec425b90f6410c30e8209202e06d40ed800b00860bdc7ec90370ea6096c29788791032251c3b68e098f4e411243dc1b50c7e1d640ed800b05ed207640e9025061a2084821481d849e07e41049017044a08ec8029355207a191c0f28871103a21ec7ec825b813e09b412d4821836a4e12104c1b5104240947048fe9270e08229c1c87112c221ea104c20904460fda9c0c60304c90fde0eb9037036a07541fb81d29aa31f8c81f42a1852a0a848064949836a00240ed42a185460a849ba42098412410c4a48d50a6df06d40ed4d51a07e18fc0da81db0012010c7ec9037092611e46a8827504c240324a4c2090ee31f8c8214209a00a1dc480e8209063221260da936e904b0fa4021864108151dd61f480430c8210321bec0e705bd08268028e091fd22084812820903f208dc81e861d0f56191c3ba852d0a5e40dc1f480430c821034212867712562094454837c8eeb40147048209046e40f441090250f5618740fc837d114e20744a4877486fb0df481242099c123fa4410902503ae40dc314852f26fe40f43d582090ee920a64148848841308243238949103a24a4339870b05b94dfe0da863503a91dc60d78e091fd22084812811b0eaa0c6c17788911032251c9bf81d7206e18a429787710f5241129bfc821204a0c6c0d787551c123fa408d82ef1122206445281f9046e40f43d5837da6320df2704c1b5007e382481f863b03b538267ec86c5007e20840da9381201a076c0e993830bfa18d4320863f044640dc249847926fe410c812903d0f563824802901d0636378c9cec795069615743e4538184ea1b1401f8821204a06d40ed85fd0c8218fc81b904308f2124c9c08d50a73715741a6539987d2103c011939788c6123a9cac013083a050c2cb84529083243c42053938b121502466c83f129e2332410c233036a075c81b939303aa0fde01f8fe91fb2009400483e7036a17ec30c863b0c7e40fc82184790a5e0fdc4668821107e0994806809f04ea02e29c9c233272306d40e941d7836a010c32081d6a71f253c433538d8c4e00cc0e74a0b9aa2282c17f8303204a3fec9c181d5202e08949bc46c18d8202ac133538b8eb20be29c1d3831fd24e1c812823303aa074c2fd93898012099a9c3c2ff061a407482193858c7e1d6417c800b03b54e0e01f81d303b608cc2fe863f204a410c9c0c301203a4dfe08f82f8a6fb0294505937b83b617ec132483b813e20ec40c886f10f2079412d831905ce0bcc80e483b907602e29bcd00514160abc69e9377a6aa0a36145828d26eb3f849b9d04126e3029438346cd8c3218ec81f86ad0e3e0974366887912be24c29b7c2f305ea002c2fe81da95ef3f641578fe1022203b457b536d8b0e17929b5c1b100960a5c0f3485792ce215a071c6330d390386070801101c54da61b0837717a14d9e0dd818d05f14d96024864703cd4d8e0dd933f0046047c0c95361958a2acc3b58abea6bf155c2aa818f015617129aec5570aaa028c05385c4a6b7029446cc6b704d120be4aa8957117d1a963528c39198619ac660482d92b2256c416882f11b2214c21d854f02d54d663dc843d12b24d5e4a188d8a6ab401480b828320194d4e2ea858f0a1e17929a8cb6f16f219a45bd534f98f6321c3348c848d4f005c003863d08191a963528c3f0cd230f2352c66d0cde339a169c6a70bf21a9215ec2d3057a2ed27fec20503f63ff29a6c5d50b22179a9a5c5d509de117c25a443f888a10fc2b853498d7a1c0a78ecf1b1e3a15c29a3c7f70e091afe35f826488ab191c0f4444f88aa1564227534587d214ec31e840ea68706d432081da8d731aec35c85c4a683165c0c0533f831a063c011533d8b2e060a99dc9130cf7258c47b46798cf617b433c533988b211f2476c82f11d94cde2c785d509ea178a276c5d70832117c27684b48a03175428085e2a66b117c24547078d7a09a2382c7070c061c12999c3830b32060a998c85f123625ba0c2c79f0c2d05ee0c2855d02f54cbe054826691e3232c4b088f0a65b1ab4365532b8c8a1abc37753298c621a72993c6d30db6185a992c2e706494c8e1738314a64304f498fc17d02fe021c1c4531ba6364c7698e8ce3033e2d5a98ec1a303562b8a98dccb51d46068459a459d8b3a379e65a8ea3033a2fda2ced31b19c6066c61445458a4215142ce853497af2f5c6f38e3106ae37ea5ebcbf717ae0d4c5e64de786ce0d746f3531b8352068c5bd53199fd205948125317a08240fc3889016a62b183c2fd9313807e076a838c11f05ed3fe60d681ca9faf3fe4017802b1fad3fe683880271ff1) (ReplayFast.packedGroup 6 0x1c2c39d8741208240fc82286490d560a8c3f486ec80674dd41959005065240bc197832d06324d140e88ffb035a002c0108117023e0bc47f480330172410c207894d0a5a04cc423893710d235440e7494d83a23fec3c287bd070240f41008cec881f07447fd81ad0bf6186431881cf207a218c323820112be21bc20740b983a23fec01981ad0c56073c431886710d2257c4a7893710de20fc42381330a5a14bc81b80b90bf618cc81e86470402103e4a681e5052a403205cc1d11ff606b47808f03081e1034236843f207a080422a800301723f629bad34503f606ec0e88ffb035a0bd417985fd0c221d640058117023e410c7f4862b00660c3c0e7886510d2258449b8929108e04cc098852d0a5e057c81b838b070e10343d181f9048208a4212903d200a191c33b5345837607447fd9345201a4dc61388fd8a68b07447fd93179e023c0c3608fd904fa40fc35b87e1265e17124a6c1bb03a23fec0d682690032029417d8fe10632012c0f449318e1a24c23e0c41d004517c634f87a30edd0e361f3852f07e907ee80b81d11ff617c40fd900503f20cac0dd8211207a19440fa805b00ba004c7808f0305ee17f43ad85710f820e342cb86a28be317c419581bb262e18144a681f6a62f06ec19582f4a62b1f9c1e54da38376180c30581f700260bea6acc3a3073e31d2144c1bb051220ee008801903ee181417d428983760a240fb801300ae0bec7f0860b050e368a144c6030cae09a48208289201917c680b81bb200a4ddc80b81d11ff606b42f8895f10c620ec6a886cf039535460e88ffb0c56410c0e88ffb0c4e3542581c1d11ff61b3e0178fd88be3401480b86cf10f221bc0dd81d11ff606b418c8b0303c617c43248003009641047f0883b04be4dc4806483b83a23fec13b8fd88d9f06ec1799017037607447fd81ad0032002c01081170246047c7f480331ab20bd42fe860b0ea61d743ac90430c560c3c0e6886710d2253c49b8933108e252c98a81d11ff60c3c3159317207e20ec367531783a23fec18780331e023c0c099852d0a5e40dc243840ea62b07447fd826b1b4535660e88ffb10de40140d685f103ce012c7f081d11ff6047c7f48121003206ec17a85fd0c0a1d6c3ac9043061e4c5481f8d59048e33ca98ac6a90d5a368e134900c9ab307447fd830f0d523c047818269201a1abc82087350e0612c42b887c10d3a10fc2c490370a5e368a581c1d11ff606b418c832b200a07ec0f2494d80260bca43fc43f0ae2193c35147cd8b1215c23e2c6310d411d2e21f86a087ef1cd4350434380ba07d2146c65b0ae10826020934483b71f142ad87cc83a3082480b81d1205e0a3480682850e9507463a58b03129a21fc1a183f7044e40f4112902503b607441048d57208a1d443d6863b1ab221549999319172d4c4e19d8848929b21fc146900d0412405c0da894c960721fc104901707ee089c9c2903c929b0a2414390411fc2195c448c05703ed21fe7ec828d04124d540e8887f202d20f64b0883c902f259c4a84771902e00123a5c1db03a234da146c1db07ee074410481b5051a4014113877104ca1adc35e93170e951dc60ed80090ee1206e40d800490ff045407e8b02851b076c0e88209202e06d41468d368e971d2c6ab41db8412405c9d18209202e21fc0ed8fd890ab06d498941db8412405c136900d036a1adc42a81da890f121c2e248558412405c136900d036a4e22418c95f112120a641888548ee71dcc0998829129920ee3b9846d107524c63558645126107660da81d892631b2c2fb893112be247a0ecc63503b1382631d8af7836a076241dc52d0a5e103c81b482b87d2103a40cc64b0d411c7e49b894a8d9b015c0f9425d92c2223a0eac1ef03e200449c041d3836a07520e8c1d10412405c0da81d50c7640fc36681d283a306d40e89025274240744109043061a4e1a0e8c1f904ba082480b81b5044a08ec802903d0c8e074431f81db001600940218fd9206e1c7c806935504da20ea38fc1b50c7e076c005938b203a00fc7f48fd900860024104901704ce1adc81f827b1055074682181d10e3e40720e8c23b207a187411290050c8e07e412e81d1041206d417682e7060e3fa401f81db0c76190481f903707ce206480693550d5a07942fb887112c2248240cd315007e06d413393a50ee11c7e424876d04ba0e0418c823b207a410c30e8225200a191c0fc8209202e06d4806935503ca21bc40c893115ee076c31d903f04de1c7c9964af7a086082480b8f01008600fc7ec90371fd2150c136852f1c123642505d043124b047c9c5481d92be21ba12ec1b3203a06c440e41d18412405c0da81d104ba4e8c0ea487fa07e1b3613d8fd884bb07440da825d0c76075212ec1d103a7096c821903f0412405c0da81d703aa074c81b85f9000e00fc7ec84931fd211e4183830d26f24074812832b03ed096e0da863f03a9074612d901d03a24e8481241d18d9a08ec81e8225200a191c9ba825b203a07e40da825d0016009402181d1007e3f6481b8fe9060e410c43f900d107720ec23c8d5090ff1f8c415d0371fb240fc249847914150976366823b207a0894802864726ea096c80e81b503b6186431d86410c7e40fc81b904307ce1d5412e900d0ee306d40ed8641206e18ec81f8209202e3f64249847926fa2bda12ec25d0d5a21fc2fb882b1249)) (q (ReplayFast.packedGroup 6 0x160433487b6911f15f426f85e090ff13fc25c487d8f2a1f1a43cc6890c2e21be36887d90fc9218646388608bcb14242f2486792ae2272427c957109d21963c9878f0c2d0a16142896490bf117c37c84b28fbb1f743ed861690a714a43ed875e909b18bc350483f8a4a150241dc3f90a791d4e279845f09191bb6292853c8d97246c48c46a98d621cd404d465b86f2064a04cc41d0ae1025e04b800701310a8634482a087ef192c31783f68beb1e442ec87770efa1f542fa46598faa1fea2fac7f90be31bc437a86168bdf16640bf445580ea01fc99f428f8b320a3a1eec8c711450f5e2ca86950f950f4e48883c792ce25921bec5d10f1a0eac3f64379827604d401143438832114a1a0c43d067323dc18ec96311a90bee4ab88f885af258c4b442d591ee258c42642a38c961fe2150c7910bb219f430b87dd0de21fe2147c15702fd0a363bb877d0c2d0a2e48d885e8513246448d895a850b259c45d426988d2171212ec5d526d9072e2c587c6806f00dc0e542158b1214fa106c3f90a7d078e036886f12be20ca0e4c65b0cb215c20e3c1b70cb60d0a02ec1b7038e0ce42b8865b00b9071e0db81f107121e4c14641178c1e180c02881f281db246c42940b58c5e1a7a04dc62f0db900ce019902503a23fec05a9017041a026c12280ed26aa21fc67940ed81da0a847f040ed813640140199025016a405c14590451fb20f740e3409b90fe4d1408b8869126e252c431895f10f202d480b8033204a06ec0e88ffb035a026c817833b0512368c0e481e304d23f8480680a108aa097c82085ef0bea195c0fb801305f61d6482285f12085026e43f9345022e21944b0888f006640940e88ffb016a405c10681bb07a6026c18c828905aa3f640768fe103c7015c10a824d03dd071e43f8033204a07447fd80b5202e083412e409b8066409405a901707a621fc0e88ffb041a0a3c806826b050a045c4328961111e0b5c04d81c72081026e04d8033204a07447fd80b5202e0834147900d050a0f4c135887f022e21944b0888f05aa039c431895f10f206b4151903f0d5a097c05081e28547195c05a9017051e40341428033204a0f4c0e88ffb04d6083443f811710ca258444782d70e16229c16a837910c6257c45b86b10545026e05a9017051e40341428033204a0f4c0e88ffb04d6083443f811710ca258444782d70e160b54453837910c6257c45b8879035a026c12f86a90d5e410432b82a38e021f9c0cc83c6851f00cc81280b5202e0f4c43f81d11ff6083414782a11fc23f6412ec27701da045c12e82d4854306ec052826084bb0974432428f816a405c0dd828e842b194444841e39fc2015c06d41c78e32411208bc033204a07447fd80b5202e08340e340b590fe07447fd8fd9005e045c0199025037606b405a811f0d9e0be482187530c5607344348937129617c482240b5816a41120e7c0a90b8902d67f481d11ff63f640199025037602d481f81e5201a09c40e740b583a23fec7ec802f037606b4313827d271a219c4a78933107e02d438586cb265a1aa4131900c839f0f7c6a641c9837620ea08bc117006640940e88ffb03fa085480286ed2079045e0e88ffb205e045c0f1903d006607e443f9025268a34dc6a583b30742072482240b5839e403404f837d0169073e0dd826105be026c0e741e58d6e098a0f1c1f910fe00cc81281bb03a23fec1169005063a0a840f1904507ae0a8a08bd02f10fa00cc81281d11ff607f48028215207a194408b903f03ca1d0431786a10b2a06ec3f187c70eb60d0417a487d83a23fec452900d26e221f2452c1bb03a23fec98b887d90fe33b22f6c56f030107963a0862f0ca208b434f41e3835a2294454895f126e21bc43481e503c617b400081cc822f07447fd862710fe00cc81281bb035a07e40fe90050ca2103c7f088cf124a403435680a10536097c43e894f10ce045a492c261002207ca467c1d11ff609f47ec487f806640940e88ffb06120c2c7f486cf20851bb60dd833b0ca208b40f846cf837624922f8c7a90edd1156357829f0142097a207c651045a1b320e3c1d11ff606b458181c686f7047c179c1bb05e50bc63258700854700cc81281bb06f60de43d48a0b263107260d686210f5a07241bd886512c2229a133c5950d361f2202ec05d03e507ee48788ce839f039c05a413384520b7205cc1bb0bfa0bda019d345037607447fd81ad26ea0c64194832b205e40145818033207a188432382010396218c4af886f03d20794025829505463f849b9900c80674dd4197832d03f606ec7808f03048200cc821875927161ef4318811f0f0a0e442c6887f0a7d00ce0fd824100662c0c9ba832f065a4d140dd81d11ff63c04781862b061e3fa40c8811f1fb20be42fe86050c1618443ae85c5017240dc1f381cf084a04cc236849308c60fcc3a088d104ce0b8c45c900d01ce210c04f80b482671d841208f011e060bc4099869e85e30e0c2ca85710a7a10640a1800908d5073e3b082410d4204ce3a087e481731d847808f03087e010420584870fc900ce9ba832b200a0ca48178319268a07ec0dd81d11ff606b401982f92716410c31580b9022f1b3c0e740b98c1607447fd81ad10c6257c43780b9207a191c100845503ca012c14a8fe1273e403205cc869126e252c431895f126a07447fd862b0ea618142fe82410be2) (ReplayFast.packedGroup 6 0x1f543fe5405904e242aa01c7d10fd950063ce87faa7ff216442d867b0aa614cc208938ca7fb18cc205470d8e1a126a9fdd3cb0f5d4d0e0219342a797153421b53c38cd2203c3dc53a18df24e663ea87f8a72b4f643fc537588b2126a9b4c8e509354d96020840aa643117c25a43c18dca0f043f84ffd87de0fc44358d6495fb12142e249678dc6126a435c69b089d21063198406817721ac42080ba92c71e543e44961807200f429f495f80a615c24abc4030dd905660ac802292ab11ec24d88e511b5253e2cc93ca928701049cc48798cfa21e21ffc52507fd24de2c69320926b200c9ba482d8b0620b2497c0072729248e2cb93c292430b449d0491f85862bf243fc5d710fd00de316803683ab06e40ea41e58372079248dc37326d1080e1018ffc918f082c9b242ef83660bba0f3c1af03cd097e0d8825e87e70f9c1f943f587ce0fd229bc5210a6d12762e7849c8a6b148429a45318a4214c22f0c5cd0bc11fb62e887ec832f174c0cb47ef8ba21fba3f5c5d10fd51fce2e887f28947173c25144a18b9e128224dc5cf0935127e2e7849e839b06b40e648b5918e22d244bc8c7112d241e48d89069047246c411481f929e207a484c9611211206e4b0881a9197258446548e192862382441c943110521de4a188768aa7255c2a9490f92ae2552481c963120523764b188dc9127258c449488192c62202482c967120922ae4b388aa910b259c44248b9917224ba468c8b911a123ce48788f2908b243c4224837921e20da423c937108d17de4af85f68ee3257c3b8490d92be24d22fbc91f0bed242e49185f6921324842fb45af921a16ba483c90b0b5d241648385ae920724242d745539206154a411c9050aa500164118004903f207c00253ab8c8e07a60d781e8911f1734447483b8b1220ea3f8c5d10fe10a8e2ec82a28bcb17542f2539f8b324eaa147c383051d085629282148bcf17642f3538b83724e7a366c1b70d994d6e0dc935aa65f06ec9c546bf83721afa383c1b90e0d101e1f48406881b0fa4206475f8a521d7a7fdc1b9265d07d60db81f483ef06dc0fb4261837209822f4c5d50bd107ce0db81f283e306dc0f841ef836e07ba2a1c5250a8514fe292853e88d70fb4235440987d21022205c3e9081512d62eb84b48bd717542f5442387d6108a131c1b904c509960dc8264896f175c25b44b38bae12ca25cc5d7097112ee2eb84ba9003176440047f98bb21fe23fec5d90ff907460e88ffaa03b00cc80e42f983760be217bc1bb05ed0bd60dd82f4a0e306ec838533382ae4cca3fdc5d90ff51ffe2ec87fea7f31f5498b48538f2e214a207c1b7081d1b060dc86c08a03163c28053f780460de49fac15302f94fce04493eaa7e317542c785e6a7df1f1c0ed921b0f1e21e29f6c12503254fae16e81148837106c2b853e9883213e422953e788b211ea9f2c01302854f8e9d1843890bf12f426984c71ace217c6b453e1a7724d1420553df8b2a1a543e153dd92021eca9edc12d1a994c66292878326310a8e3cd82a2a7b31e0c3bd85f0a7af1dac6a653d59ada2e6c0ce8c4aa7a71b4447b53d18ade05fa9e7c5d7083215c29e6c7610f914f2e0bf817b0ade01843e4865f08794e361f7844c91af4e3446b48e39236238a18ec413267210e418e88dca7930b9c6ae53c7867210da9e2cfe90f694f0e288808902fa15b4229482f905e0f8a9e0c4df0e614efe092817ea77b23141f153bb850a0f8a9dcc7d90fae185a9dbc95711ad4ece36a93b2a76b4e8c21b53b38da2185a9d8c4bf1b014ebe2658afaa75b1edc4a8896592ce17444b287ec90331f943e1862f103122b63e885d1076e1e343f642d785ae22b29d5c79507061f2a9d4c5d90df21fe43fe93a78f3a0f229d2c3610f161eda9d1c8e511a514f622f848e8a67148429943ff8a7a20ec1ff86dca74320443359292a727104c21d538d92ae24fa2a0c58b0a814e263c887c6a70f136426f84cd1ace35942768d68a70b1e446b94827800a243c41348eb8a4a23aa9c0c7610f714df60ab8d5ca6f705ec9bcc17d02ae0e229bbc56d02f921469ab8850a6db1edc371936d12b123f648d88fc91cb259c4724afd85a20b3c57e53758ba21e249ba48d9837223629bac6e50e621fc41e3893aa6e71f0c42982a0a6e3226445d45418a4a150241dc52510750836292820ca6db1cc44a0c94312814d562ae856f0f8d4d1636c87e4a64b17143f2886f0db211aa90dc7930cfa1f0a903d20724360c148be531987fe14f298bc5d90f221fea2a0c77f0a81410639a87c2911b231c446432783be0c9a444c943111140fe7f487b2a06f117c2e243478ef6185a1a2c3450ade0d1a781c79d0cb133c609e81570b1a05fa32cc5d90cb133be044933c913b175444e4c338baa179a5bfcc3319e22dfc0cd8cee99e33c0c67889258baa2492812c07f201b01d4802d33f03253fa633d89529fb301fc03a80229e0730cc0d18cee9b470da46a8c76b0f6534de292939299e70c94676c3991607226c505c9631159253629083f10a6122664b3889892970b9c94e49258b26179a48cc7b3102f205c44c445588aa05ea480c3c712a123e64b389010aa523de3cb879b0c2d23ae2c68540919f1d843d945e38baa14342c785e2918b231c46248b792da22a64a188ea914f1b64452c50b091d228e3c583592649227628985e89123))) (q (q (ReplayFast.packedGroup 6 0x166434b83850f95020e40c87471aca35b46b585c70aea2e6c041812528fe35c4a148d67290e14d433d89130bc212f427084c715e61b5c6b45487a7ae35aaa14c5c70aea134c1f89428a90b0364011547f824a35946b585c70aea51fc3b0877d0a6a19ec48985e1098e134c6b48d670db24cd4a41c041081951fe5cd859924362814504813502764fbc6a68d61070a05cc1c18b7f2722357417982e7204246dc0ff81f1241151f625e84e1098e134c5798d691ace1b5e22f813b0ea6123c36b840ca8cf1d4c22f945f881a18e424740838e8e35946b68d6b0b8e15d40418d6709a60fc42f089130cf614c4a408d6b0e8e35940418d6707e235b42e3857509a61784489867b0a621d8448883c710322e6c2cc828f1aba35844568d7320831f543c887f920821f92041c8190e8e35946b686d9010612f4263853d1ad1020e40c86d90e8e35946b68d6b0b8e15d45cd85e11222244c48a83c70cf6243c9db94830a620fbc99a8d69082651f46b8945f02f6018421d866f16fe020c03c9466a8fb2e6c5028a09051e51fc6ae85f528f9520e6b68d6b0aea171c2f08911078e20643b0947f29034f5c6b853a58cde4e92a3fc6d917360a3c3f28d5d0faa51f66b088ad1ae54cd62789334a8bf2e6c1a887b90f6619bc3c58b7f06fe35729f9c7910f9520663a38d651ada35ac6b784df103235c440793f31ada35ac3a38d651ade20646b8945f0b8e203c4478915276e243c33484df0aea2e6c0bd8061087615349eb87aea8bf171c407888f122a243c2ba835127ae4f0a40ccd6d28b635b4a2f87471ade20246b993f9173620640439333079120663ea87910ff24fe45cd859910321df41e4939f05461a82a3dc38528f3021c0bd5477851e4f32a2fcd6d0e8e35946b7945f28b604946258d6b0aea171c44789130cf614cc1f88d6707de244447284df0ea635a420994770942033469c54778dbe1b8c6b994758faa51ce3c887f8a8bf516c6258d6f1ad6171c447891110ae2e6c1478d5d029e28145048193030e063c0c68d611fb20ed40bd8197070a517a078c4a101e21cc2a38c6910c2d51be3c58d5ca8db1a6428882d9089e09340208ffd8c8220aa3a3cffd1ada2e6c3a3808928b54e5e36c8503272d519e5048a0520091d1ea368746a60315bc0c14747940a2e6c98086991ad651bca338d67027604942cb85c70aea114c227841108320fbc4158d690a661b54260845911ea239424d86df0e8d519e36c850328cd51be5cd94659246516a9fbc8a9122d4c065cd8d6b0b8e15d45bf946527ee04ec6a69391260251b6288945aa60304946b38b9b0b2e35ac2e38575140a2824a318d7106da1dac29a88f50cf623944a993010cbe1a2c33f87b510564ee43c3854d0f1211346b984190ff235a436f946b89824dd2980cd671736165c229844f083208246b484c12086478c10b9300a8c71a54229844f0ad608249ef53f79736312c9fb9462a8cb2dfc6b58b9b140a282436c850328ca04946a694670cbe1a2c33f8695277235c43b5836d0a6a23d433d885712a61ed43c385510f1235cc3fc87fb18961be46b0839d1a7235a40c49469819a065aa33c135089e24bc1fd8942a8cb140ca31c59702fa15b4229869526f54fde28893f6a8c30fbc2284ffd9ada35ac7fe945b98964fde0d08af2a70f05549fb451b8832146a7fecd6f1736165c2e3857501124e1c7fe8d71101e1784488889927e605f40a281571ac2312c6ae83b5114635329f9c575024a503c6a64ffd9ade2e6c04493331ffa20246b993cd87924fe29c2c0cd18953ff69c28d67173602249998d5d1ade4e1c2cb85c70aea1784488891310ae0f1c33d9461024a14d4299876128b635cc9e68d6909f23ff49f95461973602249998d5d0b2e05f40bd81451ac2312c1c283b50312065ca2fc0bd28bb0b74086545b8faa1e443f287c30ff218bca0fc6b10db94f36371878d0fe20f0c62553859ade4e1c5cd85970b8e15d428293cd27e619ec1c2869b12264e142f053879736281450484cd270e13646b48d6701b2035c1bc941ea79b022428293f3070a1a6c9e653d587de1d843764b9ba7aa2bcc5cd819918954e8e9d184a086830fc42e583410a65516681f8534a8af126c45b87eaa8ab1d8429854538b7e1242a28c1ed0f3e1972a27c69b0d22102aa26c8a910b9026602a8098a8971b943f754498aa21ecaa23c4510ad61f2aa22c3c711a5510e24d94418b521faa19cc3390a614e369c68530a87f153c21c543d8fa21e2440287eca8771ae4257846aa873106425a538590124e143e5543788c61232484c413093919ce339890912514f362ca886b08a60fbc2b593cd0a614f6e01e840882b3056c0ac53d5a7aa4f6ca1ac4bd0bd14cee99d8530a8671f842e2541f8ea6064c1fe933ea82b022c2ca869b27d14f6e5cd941527aa1424287851309fa359c6b28d6f1ad2160c20994331ae219a49ed93c7283d50ce9a693d4a86322dc24d542f87e214cc23d942d91c223eaa07c5c70ed6503aa15c7d904c550a6299867b122617829e3c5cb07e24f1c2995427920e25baa12c5870bcd508e24d8729284323b44a253dba7b6507e6b5941d8b0e30caa0dc63d0815506605e810ea82f3fa429854158bd24f52a09c45f0965504637384a08b2316442f5540f8bc24cec29a540d85b20452a05c6b90e05502605e849ca80f) (ReplayFast.packedGroup 6 0x2f40cb4545808220aa214c5cb08b24f1c38d942e884f14842a28537085205ac425882911f225742134429885210cc47c89510f6952e63f883d30bc152de2bc8585183d52d62e585348c9b193c3268570a967171c29a54b18c7e1e12a16c5cb1fd33fa429a44818b961204a168534a95f1daca5554ad8f1a25964b285e0a957171ca2c54a9823e050aa53c579294b1dac2e59458a9470fc429954a18f66527e14485e0a93b1e243c58e42a9371d6c838549989fe0452a4ac4fb0bd152263c287e487bb0f744b8489591fa2252a40c5070bd151f61db88a289ef106427b8452a8df02341bf8157267904462828110842b10040a0821487af1e541eb496592ca2442a32c6d90915516e2ca86950895512e32881f6a88715dca1753d7a89a12829e9c7d107761fb29e4c2ff07314e163a081daa6fb283c2fa4427884e1ed29acc3ef09194cd637c84b2a5eb192c3ee52b38776512a820c7dd0ff11a4e3c487b28d0f1a1c3498616a03f1ac430b500d921607ec1f94d738d361f2a6b8c69703b535b637e86fb0c2d35ae41f86ed0fca04fc205c6390815359e33485810f12174422c84130dc6126c47488a91a7225b42d387ea9737108c2b84083973624940414909818224226b2c531285a120a6b0c5cb267250b42984d5d8a623fa43d74d4d91d225aca214d39921e4edc2a987b7087605141a88d66941303ac24e4a059046256a42fd0c1061641ca3b8c63d080d020e0418b9b10be1dc42c68d6d140a282409e8541107e35c44028d730faa4f643fc856f0f3a05f40bf896107122bce0c98a03267d217e5cd808315e635b409e885f02f6021ca2d485f81062e6c2c6813d107e1d8429f83ef1ac240346b28d6d141228143b88af31ad635c42bf8d4d06a20dfc69c8d5d12a225643c582e711320f1c9ab88ad1ae617643ea93d90ff21ff42b7856b073a05f442f832500c250fa806caf317361dc434c8d6d010604f4a324d6f90c22572579cb9b010635342c68d6d140a28245bf813d0a8214fc41f8d7126f60fbc3b0857f06da01844b0900d1aca35bc3378af309c24d62806c0831736163409e854126f625845028a0900f640126b7c13d201935ae3bf948c9ad30d643d947719736020c09e87709acf01840c14d3997360d441bf946f0f65281e20c84b290334c9c9dc87e48ee32e6c0418d4d1ade16346b68a051412150429f883f1ae20fbc3b0857f101e1dc46b284df0cd220642d58915111e17246b38a030a7e10148024a0380f2218e0aa817c903319a426f880f0afe2dfc3a3895926ae10f4030937a8ee335b46b780830a8235c4407857f1736163441f87611a9a08346b384d90b92178448a890f0e8e2dfc04687710f661e2c6ae837f02ae4d023b8cb9b06a20d649be93408e8f19ac1b687b88b57243c9db93fa84af02240bd41198df21fe2041c257024a020c40c87471aca35b46b585c70aea2e6c5038a05140628246a688630a6a23d447290410ee207e44528d71100a35cc3ea85ab0ff21ff43c3879d073a357469c81191ac1312e36a93d2914b04ec2cc948d070a51fc3be856f0ac2159c3c98183051a4ee403c8379267e09a23b8d0411ad6171c092857510c614d433d895311ea23946a68d6516fe1dc46b888050cde0db46b987b50faa16ac3c387f88ee32e6c09d8b7f1ad6171c092857510c614d482088f51aca14842e687710f9e35844528d6708120fc480f945b09fe312c6b48189253f1164482501f8fbe4bd2452c7d7173604d417c8d610b7e353436c88a515e601943ef8b9b0b32281450493ef02e60e0c9e4901ea0833594a3e8b9a8ee335ac2e381250aea218c29a88f511ca2e6c09d8d650a4217348208d6708120fc4a2d8a0514122e6c3b885f51ae6312c0c88d610fa20624482845708b235a42eb84ff1f5a17123b8c59927de486c1c1837b0ee141065cd813b1aca1b643f2877d081a4cd424884931ad2115c2858413093a2bcc0608c4a90c72e6c6a6813b024a35946b58a0514121d843b58d710b3252349f7921b16fe4e441c1837b0ee216fc3eb93b910f21b5432183ef0812123c299850b09e223ec5798d6926ae019420984bd08711dc643787e50daa185c3c7875e8b571b7c37c8d691a72104c9c284a084af020c40c874704ae35b2189c55b0ade05f212bcd651ad6171c2ba8b9b1ac252546b384d307e2095ca4b8d71100a35cc3ea93d70a6223d447d889911ca4d5ca4487f90ffa156c2b7879d073a05f46a68d5d00c250fc45142579ad63594a4a8d6707e2134c2e3857516fe095c29888fb26ae0c4c6b888050cde35cc21b87d508264ea46b443139ad63594a4a8d6707e2171c2ba82570a6223ec47088f5115622645bf84d31ac22e6c5028a09051e35346ae835505ce0c4c3bb877d0bea0bd40e984071ae64a7c8d683b70f1a1ef4191820125650c4e6b08d4d17360a3c6ae82e70b3235ac6b28d6707e24104a488d730d8a1f441db847b0b560e6212bcd6b29021d845cd859924360a3c4378a051412524436a861727721e3c3af818b85e605460c6819282330b9c1ac88f511fe19ec44c88ab112e254c451831506261ed408c8151025e18847fc88630ee2062c12b8394a92f16641c293d128fd525636c945b0326142ca49c5c1091d52463f2948f8b86064aa46c599070a4fbaa45c63d0819522636f86f91ad2521e2099374a8ff)) (q (ReplayFast.packedGroup 6 0x573e0ab93ccab9b06844c255cb833a276aae4c6172b822a84532880b154a571e2ec879127f2299429383eb13da066c4dc85990ae2055c1e455c5833627b2ae1c81729a95706407881114c956fe52d83f114c1235e264939311ae1cca2d6c0d708ce12d229dc5750bc10e5e29d840c872b0e5c2d68394a8e31a14a3855bd8b26179a58ccb191bfa067c64455bb89ae39eaadcc1a1156d56deacd89daab6b001c00480e4ab6736ec6e088051b7d56c632882230c6a2bdc00381f29f570a7c7d555af9a2656b60ce8b86ab57103424648c7835e231aad4c1a916c1569e0dc82650c1a008a7bec3b107462fa278ec19b18a91d164038c2a8acb3d3c2b285670ad2155c3a28f1c9e4f3df478982731e4d3df6138827d1ef93d5e7878f3f04ea3d5a7c3cf8704e23caaad2d5a316c606a462a55a38336068c5d255a1940227fc7ec48df8b02237a11ec635047a567e01d8af6921b24344934fa78c061b723a2c27d1f4d0b8e121874505c5567623c8d74ab3706744d541f58ca207d2accccaf07e232a2ac5c5d92b165664ac49585ab0a32daaccd58b0bb2323471983bd1c39565eac09597078a0eec64b55978bb232dc1dc8e52ab2b195c0f8558f80ae07baac0d5812b1d564e1e28e52ab230ec41e18da8ab1f1764ac78db107623182ac7c5d907460e946394f81892e4caa79ac05103e53cb632881f2854f03a4023806885370a6c79682a71f010a6e14e829b1e691dbe31587550edd562eac5958d87620eac1d28c8aab171764ac58e2307463252ac5c5d9073e0ea4653558987860edc64b55878bb236b463183bd1b81079e02481e6ab0b0ed472955838cae07caac0c5d9075e0eb41d08ca6aaff01240f4404d809a0392324c0510045079e32481e6aafb0f3c1a4557b814a1c1aabcc675117221d2a61c05701c90c8e2cc87ca86430c8c2a88320919b16542cc809482db05b4a61486d80620fcc46680b68c431914310886d1ff300bc7fc557791a220e2abac5930bc955ce37587eeaae3104c263849caadf06740d18bf0aadb1e2440187eaaad70c2417f9196aad355a418482ff236555a68e083032545559e26184c91d595596027816d2aa5558e2c5877f0dd9558637b841f0965111e2238633007a10326b2c5771ac9557e31786370f8555762be84c70bc124c630d8930a5671f44959555b899a1b8caad87eb0a9215342f093f70935556e4b6896f11521b2c24d85470bc155662c6807f027e05f2aabc13d03255556aaa8c2906ae3902aaac35906de2f4aa81c7892a0554a609e853ea003250448b4ff1a356065487a48df89a6237a7f6cff10422081410d8fec9fe33fc410b820120013fc6a948ff0aaa700e404a55478afe1364aa355518e6a02d2aa7caa10cd229faaa6d5492a962a0426c8a76aa97137c2698a8caa932a7453f84c91525551e40794a0aa571ac431d952b26dd551613690aeaa8723fc44b8316aa830944a75553fa32647b413791a4aa7b41ec8f6827b234954ee1829176aa73469c83e827b23dd54de36086bd24b33fec2e250d3a4b24a2c13690d2a93f527c3db55359b4a09446f655338d7a098aa94c20b22f153ae1589182a57708d49c852b9990e53ac64952a59c2a39b41738e40a2ab0624a6a83b52a5145368a6915504e609c485b5155a36609d4835514da476461413e908ca23745348aa91b5061a446a8aac30b061245528a6d2a5229a0c3c8d452a1a5424a9c96087ab25754a86a9992b90f524a82a99c7ad0f4e4a92a98d53120d609ac84e553184e209b48cb552fa11a489413b9184aa5b18ec0e9552b801a003c47b55299136282c1ca55278082008aa92c6d50f061f92a01c7892805548e2e485e0aa43172426c85e0aa3f172426985e0aa3b06dc0da8246aa37197ca795519990e1e2c63a5517807e010c29f55158c0e18343815513810204523a7c4f10e9d4e569ec93950e9954463ea950f8cb21ff437888f689ef162427b550d8b52126aa85c3ef087954264878890aa0f25b44548966aa0b0bd43ae875b0ff5540e3d989010fd508362c4820caa031ad423554ff8b12114aa7ec90f0f6d50c6375841308b250c43f953958faa312c9ca54fb831e06340408077004553e628281148e9f1be422f874f09661a04346856b208153de9a1824690db19d445c886c91bf0fc420985c71ac24ce446f88dd276e244c21b87a70bc153d63e88964a9e715742b68450a9e3022c282844ea9df31f42608c7ea9db182c3c254c981165322a3ec14f07bb22b41ee947ca9d70b9c65253238a220452450c3b5029e53540c488a10516065a44ac535112a4c8aa74c67500da539e41b892ca85f116424f496789aa116420989668e1b135422c870d285d33b617383b519da5352a72c4fd0bd1538e2bc858117fd281650287b6a9c31b7c3fc53c58af24f1429a54df8a1217a2a6ac14f29a9537630586dca9b7063423585c4a9b3063417954d7819a4f5e9eb81969acb172c1f88d64a9ab0ed445154d38ed6109aa68c25124b1533e855827124614ade98392b7060a4792a66c3b304a248daa65c45911ca127aa64c6990a22113aa63d23124661e9c91654c584d609dc84c54c3823a05729f2c00727c9530601f94bf8c7e4dbaa5ec8030dca4bbaa5dc0090032050aa5bc08b089d20a62bf94b6884f148421388f511fe19ec47c882912a605ac21687b49097) (q (ReplayFast.packedGroup 6 0x49409d940f097a1304b1884191d255a4ea3793788a37114428d844ead1b38bcb498e7d2d1a1d84b4b9699882e3a6ab4bce2f2d26357673e878b1aba37e2b46c57f0b925a32b49c5972d261d84b088e9b2d2b1dac6fc56938f1615fc6fc83590f66254444c94d51c9d5a462c6813d28360fbc4b085ab030219bc1bf8d14ad1f04f40d0946f26f22ccab46c4d30bc22454487878b0f660d646fc568b9d4232cc0ce8bf4ad1318e42a25687883216b26b4c78b1ad125963c48964a677134c1f8933b0bc14f3e20c93cf2d0b16b40ac5683904a150a9e4d4b5167f4f246a8496589a6259248cc35912311d9e1ac94a68ec7134c59f445d8f66336c22dc761082f1634b0844158ed614d21ffc251073504ae2c483fe824f14cc095812726d2154c298845b08ba105c20a87670ec65012b40c3bd29e959fe3b5894cacfb04f4a0d967b92c205f2b3cc2bf07421b9c1f1873112822302b3bc36906ea2f02b3ac6691a7157f63b5961c9c470ea41d18e22ab1b5634afe8ca6ace71b9ca1756718f0e5382b37c91f05922dfab07c2d105962dfa4a2c1390282008a471c4dd01661b1c241873311c625126aed03f0fba0d643348e2e8fbb16042e583f10ed63572346c4590826583a340c6810d1a1f72b36c199195159ae3c587891c6559a613285fb26dd599e1f585270ae159962e285252975536e00c852b29b5598e5fa966199660664599565f8d8e1cbab2ecbdb192e0664590551d996e2fe40cc8b36a7eb1804304869d2a3904de2c6813727e9505e2bc94169f4f02d43178fa6acb727340d18a3aacb3283c0d189c4acaf27040d189feacab336c0d18ee4aca73ba40d18cdeaca33ba471e938d1ccd506ea94858d283658429c3c55d270d593e11d84430089593677495f91ccd592e87683052175592625f84d31dad591e54b81a313d14c7e2ad856f0f3a4c7ab22c5550ac605f2a9fd53f2c8a09e4135926cac8b4a5c1399230aa87550ca5a522ba45609ec136925ca4574a3413a922aa7a3156c9e856178af2216442d867b121e585ab21c6010c121514b2153798b2e02249bc8256ac871a7ca795641aa5a074c31f87e4815b063c23380acac7f347c67d8d310f1240fab1ed05f209e09e482a563b837606dc1a556398ac214a417c834aa6ef15649bb5637a5b6458429792ccac6b107402f563387620e9463b55f1811257c4af355fd874657f2b18c453089a18cc415562f8b2e05f40bf808d071158b6b1681a303562b42b16cb1f033e323ab13d6270f9958aeb15819f03563362b15cadd03462d326a8c5791aa158a6b14819f0356320ab14cb1503462b3ab13c5972a5204f4220817ca71b57e43e882e726db25a45058398a6d314842e589028a8f1b8c19c87310a8e4da449d47b1a85e508439843398f124db2039c339086d01c62bc876b294a1ecc092895302fa19ec2b6938c800301c400080728a931ec42a487b8868313543348340ac4b25441e395f8ac471e24b10c6e30fe222dca17561d8b9615e4b0e561f99da169c502561d8cd20fc4a0bd4170f7124663c5891929a9586ea9496112ab2506ab0cc157010e0dfc0c156178a621ee4a8dc3ef2a3558564e889d30045584e0aa807b02f940fe2c085cb07e21dac81f5611827a20fab06c4d52c1953b62fd94eca87313e4a1c560f8f121f443719456ac1b172c1f88585112219a44a989590cf64d5c29981630879582e16583e2ac131e743cb82f6ac0f161409694a4ac0b04b49e35603955e067c5b156018b96528aaffc66b0cd22e22afec39f074a3252afdd5fb033e068c56055fb96ee06ac556559781164c8a8aac2e722a933b60c48ceca81f15fca0743418aee0d029e3c577278d4f0e2be93c285c7042c171558987565622ac8c3c52b21561eacb9586aacf1334ab343c18f1a0f02afcc8072bf128e62ec8a388a77171c29d43978c7a0e5aaa8c64b2aa105b6027816ca57700ec95d54e38b0a538a0d6c0a504c100de0d68036a633162498c55f98fa20e94afa55f78dc654343f755f58f121fb2af9c88f09be245c4a087328f9b14943e6503fa07e14c2a1dc5c5014e50ea4aac45912a9556e22c95709473149c1f585990f2215c251bc7d12ab528d651c8a37147a50a451a55f18c0e17fc351820f0d3d57be2c586ecaa9f0fb430683eb0c0e13f4aa7450f87d20fac30385ff0b1e143c225844d01161a7aaf6c5052bc1551e4df89a30fa2551aaf5c3e907da1242af4c78929e9553e38084b2a2bf14142465125a236457c17e9124aa8f26f44dc89bb134626bc4df880f0afe172426c8789077a2592889c6e30182444a8bfc9bd0cd226b280cc60d0c22185430385ff153a2a845248a3d154a294cae483dca00f1724aa34fedaa9e2a72107c5112bc1080e7f69019040645fc1079006abcf0fa41f5859708a157962859464abc7176429383eb2baf1e74aeb4a85897a516ca328a79950a13042698a78950b2a142638a76a8cb0fa41f69464aa531634a9455e187d20fac04485970899577e27f919eabbb5774409880d15555776538880514e9574e1f483ed0db21242901d09f218a09bc847519f87da0fac99a50199fda40648cf81ff2405516e1f483eb28b55726ae48809102a185cae095d2abb7162c29f55d98b32149c1f587952baf055c2b855d5833a26f2ae9ca7114ea56dcae8c5d90a4e1e441f585990ae2) (ReplayFast.packedGroup 6 0x242c23e8439004e209a093c3f10b9614840c481470b0a174c3c48126a8331e743fc484789fa0972098cde907723682002c005108e04c26b7c78b06be1eca4dbc62f0d3926ce22c93689053231c02481e28dc30e8cb8446658cca0afc1658d428ccb374c1598d948cc319846e982d119e9198615c82bf1a59108667a82b316fd0a1e210802283f75c140fd95550cc22fcc5e4970117a653544509155113222ec1f18287176519860fd95550f460e2c0cd8e2d076a0f2496441fb83f65c1225cc66909aa1cc20fdc1fb2ded119e3e894272bf107ee233964303365bf45d9819f158212e461382bf07c622ec45e88bf11ca19ec487884b182e07ec4148c1f0b961dacafe85310e8e152460083ef171a197c27c94b683f7590c233819b17665bf425c8c27057e0f8c45d88e51096305c1e392b318561e742ec88c1128222f446e8881115606240cf8ac1136e26cc2968d6f174a1b1c12894ff2cbe0a041ca839b0cd2198433286e1038a0bb42d185a9121611ec0fd83f49adf26d44dc84bd09aa300420c82152d0a1f32425c4c3019a59ca25cd643033606245d984b918561f543ce93a90ff2305c36f8459019a212c60f93190946153c2a681971ade354298cc8e911de243c430884fae0e3542425c7d50f3a1fe437887fb0bb22ecc4da89b90a4a54949ec87070be21d7c19496a7174912e60c487d12bf225a4505839b04a2568a233cbf32c865bf46dd884f2d1a52f425c96fb0312051c6dd884f2d1a5134748879d0bb24c644258466884305640f5807701b2108402f484b831236ec427968d028e513474893190dfa1bec4255319824a051c2c28e990ed657f4a1694b51cf6344c47a808b09f234de42b9419032d212e0c481471b76213cb46944d1d224c6469b44b9adfa590c5f98dbb109e5a34a5e96fb0312051c6dd884f2d1a5134748879d0bb21614a7e96971d321dacafe812d296a39ec47a841909f2215c42584b8ad2f06240a3884f2d1a5134748846788ce34de69b8d130cd65a5a69bc189028e51347488d372d2f020ca7fc6c704a20adc399893b127a24fc4558881121e0e5414083050a91119e5328a63097a135473d8a070832085423381590f9953f66dd814729fa3a6409680832a66094489e54fd831236ecb46944d1d221bec3ea85d90a4a1c1ca7e544d898603340cb944d2ce553f623680830d8e094493796bf0db91c1e38396cf031e171269bc65f0cd234dc73d53198a4a299453184bd09aa39ec10a93190b125a5c30b54bd9b762fcc2c296430f460f3c75292c90f124eb4a5e83912c0e197c33481990e0a3a6473d8b311a6f13e42c4841910b7022c229484f828e16140c48d37024a53f475287d50f3a1fe436f86f91d221164066819710b62174487884f115205aca1784a300c212f425f84110a9a39ec3db96070cbe53fc74c4d37828e0624a7e8ea50faa1e743fc86df0df23a4422c80cd032e2174454942f094612fc2a68e7b2c0e5b1c74c87611a6d53f60c487890fa24f4c4b48a0b07fe020a394c729284624fc2a694fcae2311642c296070ed604b42a694b509365c3e45488faae1b5c3472683b11cdd5c361d183bd1d495c2e0cd8bd2ae130ea470f56a98df25aa2b83c551032d5c16726970383362f92b80cbf307462f92b7fc11509560432b7ed6fd075a0e8c6d756fd9c9a0ee46dd56a5ad4a19bc1d18e7aadf7066459856f9833630aab7bcdf703362f22b21c36906de2fca34fc13b2c864e1caf385ff0c0e1a7ab7ac5ff0c0e1a72b79c3ed08ce0de2343c01d0b8a1d7c2348686a8fb2a8c51d8a5128fa291ab78cded294e399a3b3c7671c2d5bbe2bc9458addb254c3a34767a93a3ba43b38e42add70d341a2879905f14c8e044932291c70b3447156e98cd24eb2b73c3c70fe13ff60218ffcadcb05940b48340ad471e24b5156e386de57f2b70c7370ff15b7e3b5812d2a85049e3e883bd2bea25a44b5867b024d4eb63c487d1077a4eb2a16c76b025a50b43a356dd8d8e1ccab6dc03f2d695b66317824ca17b4b1493f827b21795b5e08f82f8adab180430786dc926b19a449a405b83de07c402d81c8ada71b1c16680b321515b462c2814702d55b3e0558264a9bb17f4a6e44838d82171223fc47f0b42120ab66c55b0aba0d2ab65c9012be924d61608934a7fb2404448444388864ff2b55cded03123694b5583fead93190442a569f8aba156c1a5963b2d3d5af661283f1180d5ab6b568bc906da2e32aaac7a32aaa5af45e456c78b0a051c3d98d6f032d5b16ab4915d22465b0e17e9152867f0cfc19e8570ad83155c2e256bf8c6e18e42a156bd86c63792b5dc5790b023acab5cc7990c2d5ade47a8857032d5ad631d936ead6712f408a548581ae5212b58c96b00c2213c0b556af8c7e2bdab56c36f06ee33eab55cded07723692b54c4ff096d5a0e69b9682ad4f094492556a59cae19bc68456a386de581ab50c66f0b960fc4a0b569f83d6008ab4ec57f0b921dac99d56998f12581ab4bc7990c264f3ab4ac12d0ed652d2b48c76126755a3e1de9402919f0d44467568d9d4232ccb45968d2d1e5a443b096991d425a2c659968d2d1e5a54b48c57f0b9239f426985e1122a055c236933b1d365a44a94568fad163a84659968d0f465a3cb4b569b83422ccab4bcea119665a2cb468e9b0b2e11b43d181a128de2ccc6fc808926f2))))) (q (q (q (ReplayFast.packedGroup 6 0x385c6aa8ded0fa257e44b48a0b2d551d9e0ab808d06fe4d02331c0050f5e198c5ac83b10ece0ec41b48b27031257e49c689712c5a2314a378afb07c60b0c575476796b21e241b4846d167a40fc3ee8b4c8cc70da4002846d1082198c3b387890762248c49f8125294e3b941b494a72de259340c489712ca22314a3783e305a234aa49fc7a30112165cb0993792d26095c0be947d079a05140a9916b20320bcc958819306064cfc8ea823b008653ca491c3690f46240c09294a726460abc9dd964c92074de434c89228ecf198c236800510821e8c77485790b961dac4818ef3127e04943b3853528de19ecb768d30927f02242cb969302fa5c347378e43079a054c17382f32561240e236800510823ba43b585cb0af2198c044859706d21e8c2888071293a5a4c092853511fe231499182af2e1a0f8a331c46d000a21041b486630f12240c7598d5112a20f1cafc8e569207001423688410cc61e24b5d8369207e240c71e814f07ba399a481c1570762399cb2681890fa2148c4b4866f141634ac1cc837f2c320b942ad957c91c70dfca3c4663ad760da47748ebb0b961dac1f8903f2c3a198c2989417293a3bcc04388ff0cbe0dfc16c889702f6093409281bd062d21063d195290b1a04f41f4970d0fba0854b09969328fa209699f95568fbb1634b08877b027a54a4b3e9557104a055c9b385188f5f2cc47528df7000a1ebc74c878910825a343ee8e7b11c60494a53872986a20d643948cee91c71e8cb498e4d1c5a1f4467647dd8cd21f72420ce990b961e2423688411cf6165c044851100e20d441b6825728da344a420c76b0b9615e43c483f10a6223d41e38dbb27a639323d7ca6514c6163409e95571bee06340c78e4d1fb21f44676817d0e53055c716466782ae59f2331c4250b960fc4b1f866f282d14661e68467a56245ac18191d483f71634b3e400583f60014233447d87e24b320a6c90f1aa1052e4a88d50800b067c063800501634fc45f54005818e00145f885cb0af20fc4058949517de2efc484876b284d02c65f883f10b962fd433488e3010500160638005284a2fe2002c0c7135226943c4851917de0304262941d17e2198c2e585790a42131422c85d308260fc448488e711d2237433d855308fa528c298814b029a02c4057876b0009198e5f585e317ea58841e28bac8b57115c4814519818e146499b8bea8a33031c5df851917ea1604334859f97b6148e3c48189077a1f449d695f512d225ac505890f0f5e0c041cc45198bc613ec5f584d70cce437a233c1fb018e148c2d5859f157a119c3318ac30986509455f851927e22ae228cc46d084a19a41f885192606210497b46638faa1e8c2f18ab91566160425f841306d2509455f93610b960fc481f85310f0e23d43fc88e50cc5119e06385ab0b3e2b1c55e8459283a2afc29085cb156a174c0c484668b3f031c9a9889d0b3e1f542f3941d0bd2156c2b984bd0cb21fe41ce86df0e52300c5fe8bff178259dc5ee893f10962eba49fc18917724c62394c93f0cd21ca41b48bc508b2104c24d88e9276e10dc1f88bc68e5319a460a845908261ca424d86c511d21f944879380982b3054afe8bc4927f306461084590826172c1f8849b12aa239c362867b28aa1f922cfc0c7127e4d4c2cf8c0717fa0ec42619623177303345d7459f818e24fc26a859f06d22f145de868d179d167e49f84d50cd216045dc8789275a22442cf8be0977319a45f48c1d2cf22ee249fc89d183230bc44e935318062f9c1d88789097e1f44a188bb48b57031ca72949515862ad4a118ac70faa1e8c99b85e7283a17a455c855b0ae62afc25e866907e21fe436f8ab1057e12e449f93610b55508e3c495f912d6243c99b8ab911220da4559452383f6031c55b852329ca2fba291d35317d622745fa84d50cd2116420994b717f21f542f385230ab65384a1154b7a6a62fac26a868d17b54fee29888fb0cf64d5c4a993faa85b19ac2a45427ae1e14c29ead3b7086d29ae48794489213135c22c890894cf50745f8490b855e0432413c5f90e051f061f587c08dd30dbc1b18de08ccf02cc04146638dbe4dd2063c19b018d049ea5d9004818f031c093836f1bd1049e0638de90cc6394c093965c8cc7031c3c496071c96161cb2e878926a6227472285eb1c9e13f44488e490b3f25444728966818f031c1b78189028e3684098859f03322c3a2cfc89d29ca37e4a268df2818f031c09394250b3e06649f88b0f165e57f4594459f8faa0664b318c33292a17a45878b2f0ab62cb425e87f90dbe5c42093c7d50b0a4d4c44e94e5186650742f4855b097a1fe436f81270a46167c33184592e221ca43348dee8cc737ccafe8e768b3f39e4747866908b21ca2291c6c70105049e6fc8e9b2e223a4a063c0c70332547458787892c0e507459740c7a6a6227406381270a4637bc73c96991d01148e2c28669275a37f4b718e9e824f4d4c44e80c70312051c12e84fd024e3a0473b83bd289a36ca093c25d09fa12f42c39353113a031c2c28669275a3a5c20980cb11d2212c6e040cb921e4edc3dc93d5086d031e0c481470b0a174c6fc8a6714d639f475481270f121f441de93ad1d3657d433386630b0e09744b4896b12da25bc25e84fd11ba243c9db88a905163a4c3d9819708b2104c3b08765018e032c24d88230dda1ba42cf852307de) (ReplayFast.packedGroup 6 0x140fd859706222cc433187a32c221dec58a83690932210458f8389164e225e17382f5254d21062ec81570f3a589a24cc311000a07ec4c8898f027a08542cb8af283f70c44598800508da2cf424c8aeb06e619bc0fd8b4d2d421dac58a47298c72101a0fdcb3d0b021634b088761162a1ee44a88899164e07eca6a81572c5912661888b3d166200142368499169a1ca458f878b06be40fc58a472986fe2cc43948369162920962c093fa8e532c5459e8b4d07e211b43b592cd0ee24b6a24ccb3d0b02163409e961128361d8458a896106d211f458f878b0752053c3d989511132228c593447d82ae0dfc0c043118cc6001423687a30e520c442cb808908fa210444d9379024a04ec67d8e11127e0dcc29085790b9638344128de507121e2c1d4814f19de51642b78761112e384c6aa84991bd9209623e80050f4611b4188884126f2022444d8597027624fc706872919f60dcc3ce8d55058620943d78dec904b38442e58579024a11b445e88c10cf6250429a8761112e209470948978faa225c3fc87350fc9226e09e9378908311f400283110112165c394846d0f4651bc51d8de506be0ea40a7869f108204ec49f8e0d1136384c6f68189289a369224cc1890986174cb0582cb1176230442b88f91282065c24c965e91371a6444b4841a8de37940a783a9120635546f68e130312064cb0585c11176215c0cb80bd287238340668da48d3f165c09e82152c2610b223ec005062202242cb87290faa176423687a306d211f49bc8125027a04ec420838919de158c2b696310a221a7c0c785c50dc22ee405385790b961dac0868535055e4ef447f4841800a1e8c188847d26f204f4092872906d2022423688410af2172c3b594a50a6a154433d89530a92197c44b87470b9614d447f88c511ea215c0c483a3032e0f8c05e890a8e8f34243a38e6a912f1f545e348418f3a0014236831101121e8c23e9379027a165c09d893f024a1ca476b8e671a560da46c782c3037e1ebc45e88c11126250418b8761182a3b94412c66b09865b7223ec72906d20014188846d28de11f44128125027621042bc8896908302242cb893f28de38f476b8e67114203346e84825800a1ca4188946f08fa0da404485970f4605f44818bb90dc205142bc85cb0ed6585c412878b1aa225444ae8899118a228c6b1960b1cd520962cb808902fa0514a3786e126ee584c12b8a471492357c70f8e3f0312582c0c98197117a4cfc05e867b021e14c4b27946088fb0da42cb87a3027a085449b961312060514370842d14a2291c5078a9b11464dc4b05442daa520fa441243118e521f540028841024a04f4b5d83111bfe38441f885cb0a6619ec4a9842d19f60dcc33787b70a9a4d849e3442d800a210409e83111c22172cb5d81251bfe0fc4299867b12a623d4472852108da28d409d8409026a1ca43ea85d3010e11f46f2878b06be053c3db88f9085a40ea23ec0871bfe28ec23696191b4a2ebc1438e0d08b2104c25f931886230014420813d2d760494394836908fa226c188876b294a1e2c71a96a11a01226e23e872906d20014420813d2d76049444d85cb0ed614d447f867b118a254c2a4876b06d233d4b5096a51af20b0c1f1489b88fa1ca40028841027a1e7480c447d8e520da40028841027a5aec092847d0622225ea52878717890c4671e8d8f1cce053c1d4836911460b9c8aa889b1132224c45d831104d60f8a23ec005010e1ca41b4846d108204f409d84092d7604d409287d502ae1e74b0c837f2c762ebc9c085cb0ed614d447f889708fa29fcb4f82e506294e0654b8eb31ba20eb46c782b307c622ec47282871dae592422c84132633033424e4bafa6ba4d7c056810f021a0b6428a48418e52001498c88410f4611b40028baf2d764c6439487d51bfe4c7c6aa8ded1c220fc45e288e319f619bc16187af117e243c9db87b70a9a10dc9b0c4d5097e384c9d48e0c975f4c7c5d75319800a1ca43ea846d0f460da498f8baf2d762f1447190190ed633d4b508d791cae0b0c0c483a30f5e22ec45f8857121e35443a385511d6e065c9d48dc3019a3ac267ac76b0b960da43ea8d1f1a120fc481f95fd03120e8c29885511a5a23d49d4885719ea51a4694501986d23acc6c78e671a5606fc33782c30f5e22fc460890f128215243b08c151dca1354b6e4c158faa1fe4b2091a717bb1ce43f24bc58faa26a25dccd8f1cce38f48aa82511ba11ca60028bb9178a04f46fb87291d32172c2bc81250ed614d433d895301121f5423694a70a921e2c32f8e2d28de344c3358ea1178f1444227854504121b543f24bc58112165c5328a632c262f140be8e4d028a055c0c98e2d267e1e2c1da8df7042a228c74c814b9132052a5dcc7d5000a11b473d858117720d445e28125026a04f409d8df71d3210241ac836d0b960fc47168d132946586447a88ab010636ec5328e4d2dfa09441ca82e52d3e4d7c92f4bc586a251e4689836d1bed2ee673d846d1772049409e813b1bee3a6420494a70b961dac1f8878b282e38b43378d1306fe4b325dccdf71cf611b43d1931f175e3a642e5876b07e240fca0b878b0cde38b44718d12975f1f542c6961b156b055c4d4c3c90ff51f7667781571bc91ebe1d183e28cc71ebc33187dc934b0b0c9dd493f883213e4b184923abf20a14b05484186a20dcca3c8cfa8fbb)) (q (ReplayFast.packedGroup 6 0xc460dd81b7069d052e3c5814b29a9083641d854b0112057c0d180050fba0834188970d083a37b472e8e6f1cce53e43c482af105e354220ec1a32e1a00140c4841d0f5e1414a7c810f055e02f41f188bb117e215c1e3890f032e59342a88d508f5f3b3c76187890c9f57e44808d50883b068c0028b191c0a57e4a7c8971055e23143d743118346001410687dd0112193c0c483a30622107448c850529f2043c15780bd07c6228445d88bf1c7a215c487884e92333b0c71b85790ed62462106c69f027a0834544485b8a222f142b7885b140910763d187dd01125a4ca37879d027a04ec09a841d19ea35be16e94f899eb348c7658ec30dc31daca7e441d8faa165c04485110ff21b8454496310abe1072370c51119ea043a188c1a30c9e0e8c0c487dd000a165c044965b1c0a1a7c28294f91c22043c1578579017a1ebc45d88bf10ae243c0cb81450aa2053c67787b71bca0c44335879d19ea384a327c7dd000a02245288ded1cba1a7ca7c8e67055e15e43b5864f1c3e1b843a3c82f1add193e3d18ded14a21a7c733876b0af21414044810f0b2e5a4ca37879d024a33d43a389530cf614dc1f78493089e113432780b499eb1f542ec9397114e4ea407285b901311f761a8835f06d21f725fdc3b11c45107620e8511041e1f542ec80890f824cfc9cb943b021d152e41d81a314fe29f472b8bfb10c65aec7598dff06d21dac2a593dd1d75152e53e8a7f17f6218c7598dff0ed60da41d181891b8657f475b94fd19ea347c45d88bf010e215c487854b032e02f4066810f09e63ac2afec7d5114e1b6428593450b82124c31e9483a906064aad5d35f015955562c6813d2c3654760c985c1114d2fee0028eac9077066c41d93530bb6537c0028bfaaa171dac9eec78927ba57e2a7fc5e70ab61962a52c24108a520ee0d194a503362f940c48bb32dfa00146068bc92c8620eca7f83e3117622fc42b890f0a96065c05e80cd09da305aa7fc2af057253e40458b8ca9fb0b443358d5c90771d843b5883b183d53c6045940d8a225032a70c1eb2c6952f601f96aea96f0cc43fd54a58346066c60054a38faa4d12a50d357122d521e1a887b695d7164c575547d882612fc21c4327829e0efc19353a59bde33dc9d28de0a8db1324a34c41328c303345dc545fa7ca03925dcc6e7177121460b5885127254d2e05e934aa863132420980cd286151560028e8890b715ac2ad869910b54c862799320a89b0ee46e04e658cd219bc68a4e59833a2fb272ace5509be131c7324e559caa133472c4455832605ec22a85c100fe1804ad5445588aa064a9acc087281923f636588fd0bc214c425e9358a6c30db49b054498d6e3feaa18c3b90dce4f5aa16c6c5240609d413d9226a823104ca0854278b824cfc202848ca84b292c5268e471a0a4ef47275423941619ec1cd85a30a694e962c093a4a7f7517c24653c98a16124a9e3c3ad1b4d4ef6285896095db117c279848e923f247cb37960f15d9258616c819329f604523d9c3f10f664dc2200c40112c2545c02253818ad61fe29b8c4bf290d0af615e8ab1057e2b0a58cce0b1632385caba8bcea6c319bc2a4531987f254a281dc1a303363032431d5570b1a04f4a94818f031a10140118fd910c54066492838a9bbf0ae46aec82f0a9134961fc94f09a37346c757866f1a49346e33586691a3533d61d682bf07c530562098bb8978f164c2f54bbb8afe5282331c5210f16053c3314bb98e6250842504baf975e13442718bfc975f2ae42648abc8a97152ca2444a9895215c258ac5110ea12bce208946094d7152c53540cb8cd2160448780cb0a9a2242575c5130bd5021626a8084946b0d7c1b48375177528161c48cee92ff19a4291495d86da50b24acc19f12fd242e1d183a91bbd240ea94941b027a00f40bd48a39bfa0d6471948419a1e0db46f947b99bde0db468547b3ae1e1262032c3f109310016002892500c91d9e6ae8e2e8cc7104c50240858b960fc4334882480cb02140cf8064893315e42e5853086230dfc67d41199ba61be46e64065800a01942cb8a6514c6046474c8215027a584c8024119800a01942cb8df7062239342bc8119123238b208ccdf702320014032946f1bee021468980e7010606fc16287d52c820b6c8d34119800a01942cb83111c9a3a94b86811886231d843b596111d3104663e895f512d6243c4b4867b14161e240c48065010a001408c8e990af24f2208cc7d12bea25ac43394d51c5a25bc145890f0f12062409e87671a260db43d9854b032e02fc6dd40659bee0c443ea80851cf6135c2c08e4d00ca3a642e583f10ed62094298866911ea3a8444c88e529aa24247168e910f3a0462032ce4d1bee39ec042800508da1634b08941b0ec21dec005896100ca0be468981fb1c5a228417380ef01d63f42188cea51cf61604002846d1c9a5c343e885232bea19bc4b4896b1a2619ec43394d51c5a07ec74c85cb2cfd084682f830320ed019626b858106da019433796a10f723a644ac952926ae542a0fdc58d027a506c4b0847c810b0c4458a8311010a2c7c598835f0f1612645a68d5112a22264a6a8b26810b0c4458a800502ae0c440fd946f164e0c445758499169a1dac59883690b9615e40fd80050746021409285352a8623fc33d88c512a60f8c1088548810b165c4c8898f2c2605f404290048933) (q (ReplayFast.packedGroup 6 0x246c5c3836319fd19062d6805f0c8119860ce864f800a3a1a320c64117ea067475046418f460e443ce87d50bb21fe4378864f033a5ab472686411b75193e3d183910faa17645c38bbf17b62eb41b686419f3e1c1cb5380828b5b017c2ed889d29be515229fc58d140614fc202802287b70a8c4db93290fc908361f88c1e83f716b4143405f8cc2017c320820d084a068c00281fb06a20d7c1b483db28f22e4c09e813b2aea20ec7098e0d0cd2104c26494611b4907ee0d1805f0c8219841068581084a193c0fd88170cd220bcaba970d109e148c5028ee90ed635741658d98909f55d442b482f800a16044928ecf275a397240bc1a3000a205caba8e6b1de62a7454d95f90f12218c4b5814d2ca9205e4278ecb1da6397c2c98189271a586471c41fb8c9e068c02f86410cc208342c084252b7a07ec41786692dfa215c4808a05102e38f45de8d5e940b021c3d1858d027a54a420b8a0303260fa42028761267e357415793f4920319a4212837f11c633c409d8665107635743b58dd11dae1324b3c485794a2294c6b1886305962e02417c1a31cd62a7454d8d9503120e8c480886311c659540928dd30cca1dac12883e3284622f20fdc005084a3b2c72e8669074607ec71b88178f16535440b889083f707ec6e38ec3057e2812327c1a3000a198402f808702be19041068581105e2c6432795751c265ba46f6464f8b02381c334864e905f56f4709882f1bda06241d18d552c1622ec45f8857121e22442a88197017a369408780cd09e638325c9ce051bc6164cb0c464f9bd64eb4705405f8c821984106805f06d2068c0cd800519e9017e0d1819b00be001432786690b023df45ef8b930a1209745cc93ad179e30945d58bbd8ed60b2c6ae4b9997c62ef45cc8a0497272f9461585231791193e6178bcb181e309c3c4850904ba2f9c3278c2080bf066c0d1800517c22e4c33487d50bb23024a6f81a303362f2402f95a2827301041cb405f936a26e41d181890cd21604165960b1aba22ec45f87610ed6215c44c890f183e53543db852517a615440cb80bd00be050409c8d070b8a063ca7d8287021e305c25e8cf89a0f117c60b84c919f359e45d9405f8326150c41f818f031a53ec20285590aba008c0f5805e9813068c002819b207617a4a7284bd181259e45d84bdf8b02304c5ef96e9181d33d65e494df17852e665f382cb17312f8661394df181d2e4e5f294df17bd1ebe1d493c68c83198444e87af06d219040d18b85105d2516b658d509233142c9ca93448f5f068c3208661113a0834212894512321ebc44e80052aaa2e140a28ecf105e39741ee8e36923325140d18641041a10945e2855b0ade2274aaa95fd123220ba4a2c1a30cc2190444e96190b1a25143d7c005170a20bc3d78e5c970b142c9ac4945841a198416c8641010e238cb0c855b0b1a155c2aa84250faa1fe43ea95fd032250ec0864919800a59f448c8e5c8c83198416c889d041a10940cd81a3137226d4002903b0a161b6445393bd022a124c36084630082568c03b8397128a2f2460f840d0ed61904a9f492188c62512417c0051c091f760ab83cc8dc319a49e046618cc21f74106882f03461b841b48cfb2aea2e12370c1a30b021094002892107462e4c37095751a364eb46934b93ab7a34b44ff8a011a4619a4431960f1a56281467d46e18b0234b433486e0970b001467c49219a1255d4683482f8cc21f741068581084a22740d19657140200146848d2310c634acafe8cfb1a620da4a8546e19a124eb46984661841a10943d1882f05a619841b9866f0fba1b841e68bfb07124b0a370c1a306e608343378581000a1b843c483b1275a1edc4a883c70fe22e14aba85931cbe17ac37184fd1cb51b860d1800502ae0dcc1068425124255d42c9884f1c163b4cb3e86e11d9124860d1800506e63bccb868ecf15462a9470b88630dc2594a427c3a307620014730482f924222743308373041a19bc2c08bfb03465274427882f0f6d24863ee8157113a19841b9820d0cde160421281a32e1a55544278921275a3ba45028e16924322745c08dec909f22741b982c31b324eb46b14661909e1982480c005153a2a6c7098ecb1c7e218c0a58ee48cc31f740d18005041a10943d182d32b7a19bc480866105ba24825c7c03f27211986ade8373153a2a6c7098ecb10c63b943b586611ab92e161b9866f14a637b45288e5d1cd6218c1688b819cce28163b58d5c9203068cb7e484f83461f74ade8373041a19bc21287a3000a213c96a838902ae5554b7e95fd1d8638146e3876b1bbd213e3ea82a30d461b5431887e48fbb08342c084250fba213c44e819b12022e3c5c995ff170a152c9d649018336083442787dd06e619bc44e85db0b023df400289010f124eb43db8be717be25442f28509078e15643f886df0dc6504c5f0490186e619bc44e8c2f18260b442f28587184a35743b58bce909f1f7410685810336068c6158b8d0cde0dcc9d68be48fbb08343ee889d29be10943d182d3109e24042a592d492031e8c1c8484f884a19a43378d1b018e2e3a3eec7d5041a1e8c1c8854b0346001481d87dd0db24b64b2090c9238e09f4ad1483b89e6519a3eec4250f460b4c2a583910fba066c0d18b8d184e0b4416e92808fbb19a4337819b171d152e1b4837306ea2e02106c20d124a20ea20ec51126b1) (ReplayFast.packedGroup 6 0x3b42cb937b024a017c5cc940f027624fc6f9884b1b412e66076859700be04ec49f8e8f109636e24bfc57f1bde342c73e8e790e9e1dac2f0828912b901c62e4857f01da017c03882d912fe503452b8a551bde38941ac878b173239e45dec14b1c892e663ea858d1ad61d849ca8b93897a2eea4bfc7d50f3a51bc104c7f90bca1b7c4bf40718afe1f54076805f0f4601c418c838902f620943fc86df0df225fc2cb851119de15b4229844d2aa208243f240718afe03b402f87a312c22c64038885b1c4901c62bf87d501da017c3d1879d0ff21fec2f286df073a25fc2cb937b024a2e4c4208070972717242bf84c1281e17846d08911019a532a038c51101da165c2e4857f00be37cc72480710ed606242a894b51a6e23d24bfc5c91b6625fc73b4b198b921f54715879d0ff217946dc86df1d1e25fe06684c1285e4fdc2f0496181da25163d1858d027a4dea490c7d52a4a4f6448dc8530be12406752970d28063932412c55b26011cce47493b728f91986030854d290e05ea320c84b1b6517963ea93a88b5b1f54a92950e8b4f1d8434944edadca58321b1c4d512ce1b8c22c841311d2515c2d3855281db0d8c02f85ad0c8219840768bf917b613b49a985e517d615cc4bf8bbe89db017c33080ed17f22f6c1de87d12bea25bc3658bf30afe1ccc5f885c70a76223c2668beb17de020c27680d7079e2eb413094d08e67017c5ed8bbf0a46197c3348d2517d503b602f85d3028e161439993530a12179412e8559104a19a448d836f12024eb474f876b025a1524213895112a6256c2a688e50cf603b429a85372da216841f7843100c21d4c08794091d2d246e2e98dfd1bd237d43c48189077a1f4429095f512d625bc2a9828b0826065c9a58df2904b3a047228def1cf21e241de87d106de2512399c05f0e660674b868e4d1d4a3a643e887892bea25ac4878df706de3542399c58500be06746fb8e4d1d4a148c32f86691a4a39ea330c05f0cc22fe45f68789000a172426c857f0e65198602f866126a6031c73a8e8d0cd2391c02f85850a4637c2320c5ad06c6017c320882517f22fd45ed889d05b2142c45383bd0fa22fcc08a811308ae117cafa808b017a2fbc4b68beb115255c2412c05f0ba6051c2c28825113a4d4c28485e51d52393c73e825d0ab21e240c483bd0fa23a6cafa852112d625bc2a9828b0826065c9a58e92904b16140a3805f140606746fb8a631d425c347268ea506de4ef416c850b0fa2049408a96b12be919062d6836300be19042cf864f05b219845fc8bed104a565c5f548258b921e2402f857f09a61cceb408bda8c83017c32045ad86c616b448d94df00be1f5448d80830bb225844d589a717e62efc5ed857f0e662fac282808b29f2043c5d682af017a0ee412888a117a21e744128bf10ed610645f784cd0dce14ec155888d123910662e3841908be504c47e86df11160aaa412c5050a4a162404c89208e67017c041866909be2c645f885c70ed6503c29d8825024a245c1f781931282170424886c50e652c66334805f0faa020c2ec8b1909e62fbc5c08bac9633269c4d5892100ee043c08a8bad01b20abca348bee92c3017c48d8083028e2584282808b29f2043c15780bd033a3934b7e8dbb0312065c128885d11120aac36f86e71d221064a0949618b0a017c48d808312c20dbc0ce8e7b0cd22c6474c812d0ed615244a9895b0cf603b429b96d107de10c43a98b9296331f5404185d9163212f42798b939d2236ec5c0c2b728d12c665318a65124201dc08781151b760364157946d1d2125860ce8df692371f5402f891b0bb64d4c2f394ff000a17a4a72855b073a2fb473a8e471d0612f43fc81470312104c36f93d7019a36d248dc05f0c9e15fc3308bbf17da1364a9189111226245c44c88e50cf6250458c8beb01162e045f8876b09320fbc04186c70e66197c48d844e8e6725843994b8197da2efc5ed94d517a22e0448dc4f912362fba5c0c79d042a16242928bed134e26ac5d6884b279e2fba58cc05f0c9e19845f686690106172436395f312c30adc5d6491b90962eb2330c05f0cc124666f88df30b921b1c9f3474f89be136473a45ad86c6017c2d6891b140624640ce89a70e9e2fd248cca0314c63a843a7c2d90a16229c3a789611232044c231945e940b282c1cd49198faa0b6448c4a03abca29b2490c525284e064c49085c4936f131c749491b80be167c327819d177e2fb448d94f117d5246e2bf87d509a6548c488889911ca4ea45ed8bef29aa4dc45e886df283120be31c882a8b3f5a34744436386c6017c1bb87a307221c2c2cf85db26a6001441749019bd2394c7228e4b0f1204b4a69482f8f460b4ca6f8d1b25a9167e02f882f0b3e19acad7459f8b3e37dc5f98e4d1d4a1614291459f8afe06745fc859f177d20be02f83770f460e4441748578bc2245c4a08083109f0b1cb6e46418bb62274a2a436380be0ddc3d1839106c619041c7889d26a62fd468a8ea91cfa161433793ad1c9d190602f819d17f2017c5ed808303120ef43e895f512d2282c1cd825117590e3e02f8ea11a2637dc327850b0db2229c24986c10106075c0df906d238209d48c3437786ee2e1c1b68bbe86ef0dbc1bb8cf686c7017c2d6864106c61e8c1c7882f8faa020cb2091c7102e067468981bf1bed205e5c381bf177d1c1e7fd848286c7)))) (q (q (ReplayFast.packedGroup 6 0x1062098c5210ba637846f48131029e1e2c0c493ff032d14ce7178df91142393a291cdf51c562284725443d8b2e022412b937b26ee529220ec0ed078601c40fd808928de35ba1fdca5f146227ec42d8a688787032c02f8e79078638946f7835917790f0e02f81fb1cfa032c73c80ed00e255d473d8def0786049409d940f10760f762668e7687871dacaba8e7b0b8e15fc47181931a1617044ae88fd12b507ee03880ed0f460f0c0fd85970112142c5c288a7272e0e242dc85b308be043c412809901c90f0e06580ed00e2055c0fd80890b2e05f428594650db2229c9cb85b90b66117c2308493021e0fec0728015125e026433f96b883f701c40768b8503f50a1e2e0819283f7017c07680712aea39ec0658e790b8e15fcafe8e810f1237bc3dc876b28b20494a8e40cb81da01c498c80ed00e2017c52b8a5510c501c6076805f0ba607ec06580710b0210747438e850b2656f444e85eb0a423a3474484bd09fa1e2474184130dc659d46a640858ed60212065c1fb01da017c2c6828707ba01c420e8e871c4e56f444e825d06b23a3474484bd09fa0f0c0658e8311d225ac20995f6883b07ec002407181da249403843dd81da16340ab83dd084a59f21eec0ed0b1a586402f80712b7a22749a9825d1d0239f473a84bd09fa39dc22c8d0b0f7219ac2a382bb1b650a1e2c68df71be256f444e935304ba37f46fc8def097a13f46b38df283f7017c1ee81fb050e167c14381fb07ba176c038805f09a61724b4e8e2b0afe1784488889929aa0d643c588a2850f07ec1ee85db00e210942bf80ed00be174c6f88df51bc2134c2e485212852053c3c585e1024a244448a88f9121e104c9d28df3010e51e41a888910ece0b64a4c41fb87ba176c03880ed00be10741438a5b14b23a1421e8e8d0a463434b0c88e30ab2049409d8135281e12f426381fb1d05148e2bf866f0a46391a21ec76b0a664d8468688e3024a503c26f84c7087914ce2e3895b0d96223caae843d9d12179474142878afe17242ed807109a6017c07683dd083a5a741438e9f0f121d3a143c57f0b92176c03884d30bc2244447283dd00be03b420e969d14be298418c87d516323a6c21e8d112c32238c09d81351b72212c747828701ae56aa21ed69d1d3619a42bf85c909a6215a20ec57f1be237d426985c928520fc42f08125122a238c48793b719ee19bc21b866108790f762ed8071084a15fc076805f07ba14cc6f88e270f161074ae18e468a670f7407685db00e210942bf805f09a617242f08915121e14ccb35841c8a6703b41ee87a3126e15bc5e2441d9206233c20b43dd81da16342ed8071084a199a038c05f00e2193a104d331032d01c6038805f04120f74299841d1be2167e7138e8506b2258220ec5c90f4603b41ee85330d0e017cb3580890afe167c26c85e1122a243c20e889b2d02228c1a8835902f604945f148a38afe178448a890f17cd226eb358e9f1146354220ec41d1bf91a1e044851126b2165c1c4937b030615b4b188041089914ce1ee80ed0b2e02242bf805f02ae33bc0be8351024a14cc7468df11d0a1e24a57453387ba172407680890b2e055c0be812519de0d442bf805f027624fc29986870f12529c74784c10e9f5a0472546879d3e3a5c260940e8a6717242bf805f1bfa37cc3c484c1083b5a046f443dd81da017c343805f07ba03b420e85c90afe167c26c85e1122a243c34f8417146229043b08d68883b03b420e80ed0f46226a1eec0ed0f4651bc44d420980be37bc7408533041238940a783dd1c8914ce3c4805f1cea17246f780ed0ba601fc04387b9283639e43b58d511776254c33d84991c8a11bc0c487d126d1082602f8e750b9203b41048e790a661d3c4bf453380be37bc076853306a21ee40bd8125281e246625e93588a671e246a88951078e39149e98db2841303b40ab9559283501c602f864f01da017c3d1807100fe021c04487b904120e246858def01064e440df91c68413017c0768071011239d42e4808714aa01d403f857f041210b44bf42098f3a1f54104407181da017c0388e751be214cc48c874f1c4e0d643438e8512c3052c723491980be14cc74480ed0b2e37c452c87a31a1a4dec092885b0d3e3a1242dc57f0b8e1dac7f4895c8d0f296434f4533a81a03b42cb87a326f6049442d805f1be234341b6857f0faa1e744b087fb1c8e17946da8e85073a062474185c70ed60334a5585350aa25ada038c0ed00be01c45cc874f17be2f8407685970b9215fc3ea85d900be174c2cf84d90bc224444898915113219ec4878919024a2f8c0a7878b15e6503ca5a8533146228cc3b0865f027604d43db82f306a220940c1856302aa4e1c99f868695e737d4a6a8e4a8a6714842998af311f12f8e6f0940f1c5524662bf85c909b2178448a890f12262374488889901da017c3d194792c5e0d445f1878b0f6e197ca7983ef01da165c2bf878b0f6e197c9f4805f01062464a6a8be79aa2392a5f1c915121e244c33d8de11c561dac24c951b0a912f866f78e251cfa39e43c583590ed6401a5efc05f01da01c45cc874f17be03b409e80ed0b1a017ca3c883f06a21d842cf90070f16290434f4bdf9bde389473e878b06b2116c803474fa8de58644718def1cfa1634092874f281e39e25ccc0710b92017c4b0897f00be167c2bf85c909b2178448888e50f46) (ReplayFast.packedGroup 6 0x4b6c18491f493f7201c02b48018f3a200224fc4a1093e1534a20481b80de04b41fa40af87ce21c443988cb103620dc1f980af00d926de005800904ca182c17c497f804e186c23c884188660fca276c2f305ea004c30281f686c7161469e889d15e230cc2f185871a7652546a084d707e2018c69f85cb063a51f4209845911a62394504425d9a8a25fc6a488030f1234f49a98d3b10822e541b18d3f09fa09742768d4086c7160440187890ba20d8c0a38c4290834d4c69d88030b2621042f584fd1a7d25fe6a28d3d2b7a179c3ea941d26a6538c2ad85e91a8234ec3fc84bd09fa19a41f886df1a7e4dc420993b492c31b7c3d9495d8346020a4abce9f10123a6a4a3c1570f2a0e0cb1d49458bea528a497c8151dd9061605f81848f031e042c5895692032fecac648cf8aea52ca167c575059d22962bf96ba914715dcb00489b8b2e584a42dd5812b0d215e2c08d388e1b104c38644278b06109a420c4c31acd03c626880f08f732294a4b4429899210a236bc4f30dad1d9e04395a08e9f15e4a5546e98b2a518a18ec4bf06391a9e4048a368d174e6c3e546838f261a0c3e14689966a20545ad46878d0e203440a8b5c8d0f2cdc4048b32888f04f42a0440d888e00f4206863d0f9119fe29581428ccf1e4c3e546638c6a2152330c6830f95193e3f8854d2bed17763c893890f861a5c1c345b39d56202475343dd8d721c02101c3dd040639f21eec4df07b9167e2c5883e8a8f005c00e83eb01b612d2299c68903b50e5e2bf83968a471ba45df835917a1140e1b48375178513c61b48375179d112e32987a0887b13e4b43441f8d16107a216c55d069d0ee61dc8e1c883f19fc30b441d8a4e251a20cd33f0b8910568ca91ef04ea41f2202c15706fe55f2201c5ff0c221e121fdc6d90a06122a1cbc5c708290b3e2e3853085930b241678b7e871f1a6422542bb8bae40da15ac8cb125107ee3b58064830b0ee415a814b84a20aaa076c45f09e24cd2038c41f10fd015e076805700be01c4065807f00ea021c0a595751bee06140b98d1306da19bc21287a3071e020c9c8870b037e0b4c8df4185aaea298c53290048297052c076805700ea01fc065807100be06140fd8087024a0fec73284250f460b4c0b9807500fe01842c0883b0106080c1cb843d06f2118c9fd810b0576503c688836d058e4a0215dcdf51be614eca50939283f7109428586d9114e51942498463081a18041bc4185829603b402b808700ea01fc065807100be547473284250f460b4c41d819301064e44101818503f64cfc530828913f907ee15d89fa830b28c4519933e829703b409e805f01da01c402b814b010e1e8c1c4858d02fe054c201414b81da015c043807500fe032c02f8157084a1e8caaa9529085a0b4c73281d7010628c44fd81bf23d5015e07680712aea017c02b8df702963a640c281fb1c590616202805f01da01c4aba80570296032c0c28ea10cd2238caba84250276020c41d8dbb08323a42202c05f01da01c4aba80571bee052c74c876b019606147508669084a1e8c1698d1306da25744a988931c9a020c0df82c7062e04940c9818f1b76098416e82512459061602f80ed00e255d402b8df70196052c74c876b030a4d845c28d12830b03b4038957500be032c2128951078e57f4480414b80e2017c076957500ae298c532886280af052c09284050a46015c065842500e203b402f813b0a66020c41d841c82970614076947906a2101429181f900ae032c038805f03261704299814b0cd2151c279811504824c0a2a3c6690b02174c2cf85471c563a3c725814f0f16104cb0f459f8b02174c6f08df30cc637d22a3c5810b8e1dac47e895b2785052e038846d00be38bc6fc8e9b02965092299c4bd09be043c05e8532880b148c03880ed00be04dc201d529082e0fa42018405265e020c431936f0fc606e45188a4114960b9c8a64523830a03b4471812500ae032c21296190b1a01c402f813b010620ec101841d883a19a421ecdf9281e3a6a20ec203083a503c74d8e8f083236e220ecdf91be610646d0420389be26da0c2c0ed128a017c07680cb00ae061425e841d00e213cc101800700120394a2e42898ed614ec1449360883b34546888cf70ed614eca078915024a243c0bd83512785080e02b820328b90aee3d186010c26297c51887850ed606fc8f4420380e2061427984bd00be032c02b8e65084a1e8c16981090406049420e940f1d3636e415d8e8e883b37e46d08df305770aeca34439794c2503c519420381da1e8c9bd948f26ba4e44a618202830b4fac02bc0ed00e22e14038850b28ca1b64065842501da1e8c02b838902f6124c2478041072e16e42d985bf0b82117c231932480af01c428594650db2032c2c0842501da017c0878493091e0fbc0eb85b90b66117c231846101ca001c00a805900ae061420686a70c66528c20e8d111a1e34642e384c70f125a04682441d8cde107426385dd1be63a3c420876b282d107681e91df03fe487a0c2c1570b1a100c2b88799030910662648b80878719a4af94131940a25a2065c0ed00e255d402f80cb083a04c46fb8e2d1d3207ee1ac814b1c9904c62bf841d00e20f0c28280ed0b2e02240fd80cb00be1e8ca7c82af021e020c05e843d024a148c2e385330262503c3b584cd0a6a19ec4a98d691c3a36a471483b904a2)) (q (ReplayFast.packedGroup 6 0x35e2998c58b03524cc46c08de31b1d4cd6041934d03523552998c125025a15046c7532983522eaa5c0cb8104b94c960d18c58a633204c980cf1d17494b0e9618d9f10263662961c807101a365a94fc1a5160149660cd8ba8a45b066c62c40cf852e012c9b580cf108a21ca90fc4a5021d477e35887390db941362c686eca0834f44191438d84160e3281ec01305f10e363238433005a18945cc88c70d8e55e201ac03507190bbe08d82eea0770124323820b03d140de468883900dd026e3a0809aa01b08fc0b983909ff35b5c7f4d36703253f8601e840a9fbf18743d386709faf15ac3e14f7d8cee539c0374eed8466076a769d6db2d053b263ae82f88ee714bc01a811b0eaa0c1c3b94ccf810e38ba5a3cccf0346067c7678b47113a39847694eb3a8361022732c595288d35ce2ca8795070235ca730c81100ad397e22b88a69bc7378c4514e5b902200123e2c7950b324e7c3e287c69c9354cc6a44e3f82f60c4c1bf8bc49c5f166471744cb8826132c2504e398fa252b2717c385030538ae3c89372843f077c10f4e29911a23ba712c80d100e3852711c5250a821dfcab187e51c430104243840a9c3b1734a3596710aa5378e47a88e526e1324601d817a97ab32445ea8de31c7d2f56717892517aa066c648446b8d7611aa705c6330f85381e9c381829bd7218c34f941a9bc7068c7174ddf904a2c626d4c3bb0dd61f443f94da78b2a114a420c61f10811fc640387890fe135be7f08433221d35ae0168fd69ad3023499e4a39947229d24a7c3f10aee172c2f09429122a04949db894e9acf1dac1b796ee9a9b1b0435b92589a8f0ea41d18e209a870bf495e4cf38cd235725dccc7b07e232025cac17d047e05fa5a9c5cb2ddd2d46121817a969f030c5dc4a6b8f160e646798a6b115d247e09d8192858b247c04182c51a2a0b3457342c5858a0b1c599462795aa001459540bb84fa02ec3134b4d833e27d23d7c7af01de322c1d08c5e81df0e7c1d38c6081d703bc0758fce969310cc4364b418bb2575a59dc9db13b24cfa597c15512bd1ebe1d187ae95e3028c06e439384ea460a1b1cfdf01ee413218fcdad18c60ed46d4429587260a5418f8da684bb350c4928b9504ba537c578425d965e09744928363172909764928b95269a351c12e8af195e206646214b2fa69a351a592d42b2a661fe258ec63909121454a0e840686731cec19c4b138c961ac4ae44b09846e4dfa57cc413099603049eb417180ea02240b88b9a856b00a430e84330a5e0fd415a867695d308cc0e9405d80b60cdc02e46278c4e09f47fc4add82ae0d2255fc41329ad26361a486cf051d262e173936d115925466258739273124ee597893b2c550a0e4b4896b12e2282c43388c5072a0a0c190493b9ace2b72164cadd0bb64d345a882c9000a2d02448c8910b210a0e14183e291231f543c896e10bea1f9219cc2a10fb651ca08bd333051e0e0c0ab85990f221f549c49473273e1ddc3be86cf0c96185c1a58231022d0b266b48b5313162d4457c82c9169e2cbc1658891157e58ac3c4880b0a02164c59d85eb0b0219a425e84ef16921b8c19c873107aa5b9c49d48919ad22d4c4c58b510f120b245a78b2f10160dd40d48b4d0a022cec4488951078e57e4592498ba69a35aa03dc15500f64cf2164cd4d1ad22d4c5928b2f074a2c4c57c898d131652045a68b09101a2d446b78abf0f722ba4164964106ca06fc1f191c711760e0c1e388ad163935be0d48b2e9a9b2cbca408b4d1a9a1f7c6b48b5315f22c945898b2f29022c245a8898b0fae263443c81db06a22d3440683a50f724e7c1648b1d07c60a1614288ac96132d3440683a506d257e44b888c507c60acc5844d6bac562cba6b4c98d131635a45a8894515f22c2459282511a9254cc59782b31ad22d445a782df246620549a68b4c9ad335245848b2f15f22c94a9982511ad25204b154d6996122cbc57c82b3169e0b7c40892329acf24940cd8abe9a9b06a455f4d498faa35069cc93a70ff934ee47b93989a7318bc0ed4d3787ce40323ffc7910ffd3026239843107e520c67718e9710263b7a2d9c5b31062302440788031d4934ae70d8dfd1026385a05ac7410169349eadd8b309a4b0044004809285df0c6c1774d238df223dc8204d1b9a362e4468b819b187d346e61f89251a5e068c68b4d118f1a053c327c1890fa20b9c679449f878e2394371849f032a193a687c58d0d3e218cb0d4d0d86520bca685d6031a0f06940cd8aca99f333e41848303254d33e68b082fd22ad33d6b148c79161e06846fb451b8a36147a609d5fb16da56e45f945b38b66304c40588151de9304e778880d1ded30264188ea9100a3a82418c8071022204c77945b38b663a8a2f9c2f306f604840be44218afe527a15cc42105720b0c6a142ef903a20c4abf85f305dd2fee30f8433000255dc1f94be7a8f2021c42a8244827f163409f967a97c71d6417a4be1a7da228a5efc189029e0ed40cb4347aa4a0d1c3f24bbd8c36191c21a871d0ce92e6630f88c707e6232c43844018b1210025c0c95d188510660bd81830276158c2b481550831127e47283c7093d14ce3c9878f0c2e0a342994b5d8df251d258cc5990f8d2bce4db82f9003259a252cd11d060e4712164c2c905862ba251aca3517ad29562e785c9253d28de3ea87e494135af46094a05a2ee) (q (ReplayFast.packedGroup 6 0x17a41d385071b26363427e84ef09f62c040f08d9d00c60d040968d5a8a0f141c28943a78a2600dc05f8bab1742200c27d8ba6866b144c01b80bf124a0e9c19a8bab0a0f201c04143a7a86a02fa19ac335074e020a19ac19900c6104c28985810a0e23a49db843b087202fca0e84250a261e8c629833507e2520462745078a2600dc05f85db18b6200c62b9481189e09743759370874f144c3d18037017e141c40383a7113a2c020f0c513006e0782289c513017e3164413941d1b21209e01b8d9f104e366c4058082904f209c57f80bf124a30cc5d485e3292a17a42b994811afa362c25e8d8500c6104c48483f127c5209e44e80be80cb23e447a80648caf1ac4413941e8bab545ca5f4037806e020a19acc5718b219a46264127a41a442c14b9244806f1f5405f8513006e0cd4619855b29fe4e641e48c330ab61574b1d94e5113a5454a6f8555283a24942ea812708d6171432b87030bf6182c35894888caf181432b93670695049e0088009024d0cd619a80be8a6f315c2f18c4c8a274d3405f40738aee0fc425f841300e50c5e42f90dc817f0c5c05f85370105118623088a6862f020c2898d5f017e36646aa8353062d25163ca8b1902ae2632289c51302ae02fc6cc803701064b0c40585990f2a4e7c58c8d950ffe1a5c999828f1e6a224e367834a911b05540c147ff8f2619f43e545f18bae15c2289c0832602020c05f880d26510fee302879f05f20d2205fc0bf01050ab60448cef00f605ec0a99526817f02fc40a82ad18ae068c05f42ad817e144c6a487d5006e0ab43f2873503b50ab605f82ad2cb217d2156c1a3138d07ee47487a727a902fe04180bf0ffe4c646cb40bf8ffe365c05f8d951022020a05fc7ff1b2e35540fd8d5f1ac6315445080bf04b907ee3ff8d971aaa31543ea8a11141e00dc3ce941902ae020c36f881106d2365412e93a10de21bd405f8d8903f6360436c94a3068e1d846c78579055a23bc47f83fb112616e479788a701c10fee25185f10b42115c6bc853107de0fea156cd63006e0ab40ee834b0c331b3c3ac8fe88be318649d784a0855b0e8c44683e1055907ee3ce87ff1b2e020c4088d952742362462a87d504ba02fca0c86df02ae355401b84590be214a444984a311ce19ec0cf8afb19e233bc6c781fb1af1224e20884131682165c6bc45f18f3a1ffc6cb8083102236549d08d8908b231543ea825d017e506437886df02ae35545088a0f006e17c4a928d8f0af21dac2e587b31af2107c2cb8893285e128c25e84c50822114c0448afa9127239c33d93bf0a691ffe62a87ff174a066c0414841805a21023ffca11141e4fe43fec1170791193e3c887ff25ea1fea18ecd0b01050c561f8831c806f00dc18a93f90c9e0e0c1e4415185e60dec0a8464f806e4d34ad280828c7b00e40a145bf8082102218ac315269a00da18ac083062a14de40681a318b50c5618a8083006e0d446cc8ba5070635546af831798aa16b46b1431585da3c7404141418b16558c3bf854124361f0c31993df02824f82176c1a9010500de0e08037071102fe05e80bf019a2bec6c486f92d5221fc2df938085ab05dc0b7857083c3361c4018d82838735fc4018d7a838300dc1c882d501062044409803716fe0d4449292c31aaa28445078d950f3a1f549d093991ac61fec12e82b918aa362436f839d0652062406689211b1e15e43b5819f15f607040cb854f0aa2070c25188e711d223bc449890f111a1ed415682010cde0c5c6bc81252d25070e22b8459114e36020e0cd55141a216442e88930cf622a444482ab055a09640f086191af25a4c09294b5062a0c5c29b82ed0386070469b461988264dc42518e5f1b010b5604182d5175224949928d9685ab00dc0af839082d70b540b545dd83322c0219ac9251a1500de19a80370702020c2ee8f0318b2201c62d45dd866a00dc1bf838101061774781819b17551776041880724b100de2ee8925006d17761c5934d006d16b63c6814f0752193a283c8111016367a1d3cd9b100e367201bc33503f2020c28393f90bba365c40887d50ff61e746af8d9504ba0e9c5078a110b5a312ca8793f90f2e1ff46cb8d8f1aaa1dac30c8d5f2a0a358ca9982e7246e4ab4957932d296218f449991ab25524e3c01b45dd8a0e0cd49fc80830a27204c992450781064b0c1c083850bba06a49a54335a662251480c9331010625145c0837f06520cd499a8811100e141c5cb899d133e2e9c5d585e327424e645ce8ba10dbe24845d1876b0f6652045cf4507a83a020c283819b18a5141e04185e9097a2afc096819b0a0e3674289929e8a0f4e6462b86df0df2178c2838c51189a378c6274abf873a356c6ab93990bc64e846a58c450dbe353c6a98189028e2afa99ad31501054cc6041894507920dfc98c9315a45a2ea24a2c38507024c549a685dd933e26740418ba5102a20345d38bab128a1f54a3a87910bea2e7c36f86f90bba4f7c2e48ba10b162e7499e8ba308260fc44aa86c50fc94c561c0931507020e149a6933501064cc440a934ba602020a998c08326624d7404194750df24d2a998c083266206a46c45331a6d651d436f9330a6d7020c9aec1a91b314cc60419331269706a46ca533181064d2ca519330a69706a4508937ca6631e4404185dd27be4cc299ed33d098e4ec299ecd79098235d2998d3310352) (ReplayFast.packedGroup 6 0x264453f89ed05b257942098a8b08b212fc33780cd144919be4f689b1003a005c24e88ef10c22f7c0cd83e107be29244dc837f01ca4412167c2cf102611ee0cf89ec859f2a840d089f4824f019c0a2812705272a840e0c1a313e9049e0a285ff0c0e1a8c033881314fe2804337837300ce27b41d181451362183400e8607002e099451281f301ca03340939103221a09440e083c8811f023c226406793b6019c4c2847b00ce244c4c24067852605141678a6513fa29c41f4800f0c0e17fc00b892526a6537ca0e89ab14ae1a8c04a95bf0cde019c81c42cf828a0a4c4d88a71059e29b42ed8972859f29c430385ff059e295c35195b713fa19bc1f4800f0c1a00742ff95e514b654a4041826515ee2984adf91d911be09c492d42cf93b657c4acd4293828a29c44d883e9059e261439989ab010e2494532899f2992295c4a795dd2bca296c14988f507d238fc09288a314050a4eaf28a5b0faa0fa4a648a5708260b64472946b2ab61b7ca0c860d003a181c00b8a1504ca07dc1528293053e47da501d52914c1267e0a282cf130a1ccc4d5892514da29c44b9d5c1129f015c4ed4733859e26143998a6d2b9622745324733859e26140a28a711362183430886150c0e17fc38589db00ae5724401850f14ea295c619941d0ab6537c530939914b61b7c3994931831250c2268c1a714c903c626885810cd2104c0784913833224944d5438f87d20fac1c742cf859e244c532438f8b1e14341c74913924a26ac0cc89da91b715d499d4899933e446c180830514b10c761f483ed22bd051618e89db028a0c744d5934d033a29923f8c5cb14f11a9e4a7919b231209b48374507832217120a2c145269a0c741f2447b834229921f2ca65130a0b3e0d089da828b4d3418e89b107d2183430886150c0e17fc532956314c214842ba85c7059e295caf080892bda083c25e95e714b629b434d84592b9227f4353853b147229d44888915028a055c9fc87d51132239470e8a43073a28cc2a687f0859f299426383e92ac629842e3860d0c22185430385ff07ca57245018a5b2b7e116428388db11ea11ec1678be10d8a1d843f6c5c30fc9141e1f4956314c2148447293710dbe51d453a89db0fa2062452a43e5898e0fa4ab18a610b8e15d4007860d0c22008400e85ff2aba244448988dd07ca296cadf845928524cec283847b070a1b1451982f915ee020c132830722990f9650189db093e0f4e51c95cf14e90c769a687ed07a629744d889b9063a0f94ae88aa4920b54a454b43e588b225cc0c483a30b9e0fa41f2860d0c22185430385ff0fa2067c4c89529152e14842e59369120a16bc46a88e712d2236c47a88b515fe572454e83990736083c53f841307e212fc2bb93710a6211ec99c84370eaa09d44984aff87d2270c4568a9d1492083caec8a7f07e23ed218ec3d30fda2a2c18e8a9d2bca2bd60cf8990863b0f4c52e89b90fda2bd49e68a490c2218542ff860d0c0e57240c483a3154a0c7451e4af58e1616644d8860d0c22149c01083eb0c0e2d04aec83830f2a2a9437f86e305f228f47cd840506ca2802542c35b05a20f8a3f6c3d3269a27b21e9c9b107d22bd40d1956315fe27a458089f1150a1fb41e9853a96030fa4ab189e915fe1664007852700420fac00e8017099a14ec488891d078e23144e189f916824fe4b0a839d139e0d4cb0589c693870e943f747ed801e008400e80172ba227e43e883a50fda22b43c3961528fe57641c189c31f420d944e74aff8b32149c1f5880d13f21e445a08bc4950b26c425e84c7099e2a1454095e113252bd652e8abf8346266a399c3f10af6378c9b881630e652abe0d2819b12f627b444e89f095271444a2d4a5d83364d3452e47ef8fa21b8c3f74a7987d2558c54b4a5d835227b2506c1a92b892796173839f253926c650689b114ba066c4f24a0d941a24945494a0d94ba068c4f2499fa236449417f83032389267625e95e114f126362dd85b50ae1253e4a7827704e248a24a7d0a104d6424249ad06d211e09cc862490984fa4662481c3a31ce5217e86387ad21c5215e0818435000100d630e84330069209e11c96ae8fe30b9c1aa832481e303c49c9416b8aee05ac451474fad5e1f0a2eed09f20da09ac84745138b7e064a1edd56922b90cd6122944b04990c763e8898a84bb25b4454937083871f541ed40bf8386020c28985db04ba00dc18e889d29be539405f805f189e315c19a8c50863b070c2ee95bd0639177628985db006e24945d58c5b000a361ca6f85dc8a27144cade8083269a4c521fec453089e0ff43e04513a69a367a1e2c41309921b8ca86956c8387144c0e18925269a2ea20e1c5db04ba24945b180bf0bd20f140e184bd290214245d38935155d144e041934d245a02fc2ed825d075e00dc6838057113a315c37285128a6f1e5434b83810f95144e3c4837527fa1fc2283c5c70afa134cb48894e8973218c48144438ed61e2c1ac874e874f0104221434190ae25aa19ac413097e0afc37384b928424dd20f0c3ab271902fe49293f1017d070e2ed8037173e4d340028ba8817f2e742ed8037269a35f405f8af5189a0014a6f8d74817f06646264037817e144c0f083351006249401b85e3113a2bd45ce81990a6d00de05f81e10a2600dc9f881c2866b02fc0f0803727e235fa0f0c0bf283a0cd42898037124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f4982847521d125f6239847921bd25ce5a38ed492db0f24a0c83ce83cf1abc14c81e684bf1e543c883d083cf079c9c1825e8a3b08ac28e45dd8bba25b48cc826d230d25b613b8271244d259e1c082f4929f253c948871b2529253e3878713251d179e20387711c1513d66b694748123253c033949500ce253c0488a1d024f13bc2f44091824e253c514806707d2003c00b934d0bce56f451693370b0e070c2f489a11432288427e866907e225f404880632071049e4a7934d00ce253c1f583ed0c1a181c38084b309ea286445b897d12ce26840318017001e02445178a290bfe28b434e8803024d259e492894f944a28540d189ca87eb10cc1fa49159c2606fc696431f8f5e0c7a489c02d173124160168bfa91fb0ed468847b190221ec2214c41308510a9e01382a6878b040c1e247738c521dca039c5cb00e516b61a985ac91f31e7459248ef8c4a30223b7c3050edd03be1d480ee91b7172446d47318a561cc23f8c5c90fe123a619482f491bf01846b5454787da151a03ec15b00f922deaa78066904f00ec4134861a33e019a428d5df00cd212e2ba88fc8fd7160c428470d8b961c323d8c37329f91cce26187b0885315dc21446d7827a1b5a1e1c80f07851cc62b196388a97172ca2145478a8e019a1bbc54b06ed01f603e94e08dff1fac265c8b709951a8e398868da00214ea2c9c7930ca20c8a2a4c60303ed14e60b3806e8a3b0144ac14517823e14e402081428247048c997450fa38e46fc3d391c48a1b0c0c18391f48a13470413d906c88f74b4486091bd04fa00da20ec5fb00120992201d05920c20c0482b43c5820203dc852438fa1be4c1413e91e4854b45e48d182a521e501962bc85210b9e104c0324293800a2a2a107d5cd14c9032e2ad939880cf019c065829314a62934492820e863b23a44b583c482931e2c0a488f8859f0b3c4ed42c98352276a149c06713ad083e0cd89a2828b244429d40dd8b2a1142065c067149a068c4eb408f834629c2033c14500ce0374149808f0196083c9f889ec841f067c1078e5b0592143c28089888593264418e8a8a841f264c2878a9c8197019c24e820f0526019c40980dd084a032c16482cf8352266a164c31d0afe204c1f4952901122674af3865f139e0da41648915121e15243db876b0f162912164d5230a762a1a107c06701ba05140d481a3093a100c4cd408f81ba019c047849d041e0702047c0dd00ce023c06e80670bc6083c167408f85924d4c1f4800f07d6005c2c7838f0a1a023a201c5972c3257c21a0c59716810a4e0a280670526051403380dd26a62d344ca40df9016270a06ec0df07d254a403380dd03820b26ae289b8838306a455f40f18c1a184430a86070bfe57241648aa681bf037406f806701e2070440882c990262a720e0c0dd01be070403380f105922a0454e8a99151a5a7451f42c981ba037c0e0954d0a2a019c07881452dea26c416486e708f60fa433492f3143a0fc451042c9828a553428a96f5059219a4a8a92fe8593553453f8a7b14ee14ec48888e51362286442589de8383019c06e964700ce037407882c914fe204c0e042c981ba019c07882c90b8e019c06f80dd01e20b2440981a313e219a4af586c52be60b2c4e342c981ba051406f96f500ce183430886150c0e17fc7f68a9d059257242ec87d513da107402f95491362005c4c88af10a3a030488842c98c2218542ff860d0c0e2a74ae489b1154a1bfc371930c81e3051414940dd8806176c06f8067028a03744f88aa71552201c0028a8d033626ecaba819f132503762018067028a26c406e8a83155627d420984c91016270c371896d115212844b3819b01822a3c4de95751329037630680df0c0e100c37f81452dea019c4d8881101ba277c4fc84c90cd257e4371868d12d625b497f89e3276e22a44a0850901e225ea06ec0670c1a037c30384030dfe0514b7a85171cc2066c33489b1003a005c06e82c9137e444c4bb42c98cd2132420988110b9e0fa42c99529033e265c16495f90f1214841a045178bb6396c53b819b135a55d40cf89868807019cade8403135a066c4ef440380ce037c28b81450bfe1f54619941d29be156c9cc941f08061f92337d1ef21d209c49374517ab7a005c0a289b1003a0374007801701225bd428b8977137a266c4dd80c1102245fc88a4517833627d44bd89f100c62044093c669208d037e033870b01be176c44e81272b7a2abc4bb819f1335049e3859481028a049c49285db135e26f44df8807000a266a093c5db155d037e0338145024e037c541847b94fe07064ef81a100be261a06fc0df08f6049c03381450a2e07040d481a3133619bcb4e89ce8cdf0fa4a94805f13d1145e06f849d00cd11ee06f806708f6574c0d58988893b068c0d5897a88f7579421cc1a313c5037e06f8a8b2bca10e21ffc3a107fd10e603382cf88f6264206fc145154226c4093806708da12fc16789910a2e19bc21c84330d460fa400e801701be443a21cc9b1028a2a842368517097e19bc4c883e9001e007400b84390122289406f80c31add10e625f8459082612742c083e911d24edc21c83f1120919be4c884bf08b21604209866f0876234c472849d893a1a8e0618a248cdf26441f48063137254a454b85cb00e61dac51e42cf9542017c4f6412780ce051414989b1028a019c16781271026) (ReplayFast.packedGroup 6 0x1a7422282ad124e318c5b281a926a631b2493c927175a06742f58dba924f066c5db8e61176914f6319869b124e14f4a2780410a81122e0068a13144e2724730848b1455249e29e840690d7162c2b844b18a4a16e42de848f0a8a064a245c53d289d00ce2458033098212bc39d84b105c2123439d886b12fa242e31791de90d7372c6e48db51cc2319a258c48b079e1bec25884c1020e130c25780330e76192c0489563091a21ac3b0828d1426289c50f8a171436205446d486b891612bc24683cf0df61fd404d87e48ffb18d411b86a089831cec16f42e185c236f44098dd885c3203c40a8dbe8067122c25884af0e760244019810729ca288c6dd8dd318da39846ea95631ba212346e384c31b8613541f892f71016066c6eb87fd176500ce39d82e10482090c24584c10bd202445118dbb1ba62c2c40588111bae37543fb86fb28e221ac3bb8dc310a62c64271803300c62eca260c73b05c2090c24584af092a192c26086b10c5e1c0443481191616242c26e848d1b8d242e86f80f720891306249897d1b8e36d45838bc7034a2ec2245c73b0c96197c36f80bd055e1c0c51485fb0d7621a4260890b1ba63734399848b1b8d242e260864b0e7628a416e8237092625f46e48dc51a7a13341c744c38b2a1132260c64b0e761c0c2fd886914524d2424984c11ba637346e384c3121521a62c885eb0b1e1a72260c64b0e764d24514849310d21304485c2dd046e090448544c189b213046e7490b806e2414363847b07be36f2482d26321b209c48f048699b9220546da4831928e291a3bad1c705fe46da211c55d08464d522a4c019002635b40724539861246aa049c00b012511466ac890b18ed108e31887ca883b19542114409807e076215ac409083a101a037c06f135a3ee210dcf671ebe07fc78442058022152201ec5250abe15544178729007a114a037c475134100be0178f3d00de08f40178f3d00de00ec0148f690b7214a4292852b1ef20ad47ba8f1104363e0c228863d04723cdc704852f1ef6124423c8d211c0608141838f631eda0cac17b445188a200bc79e806f04363e0c7bc8f6f0f5600a47b485550ac21f2478882b51eea16e431d8f7b092209ec23c8d8488a300bc79e806f00764dba10dc5290a4a15842aa863f104e1f2c3c2406f805e3cf40378f6f04360bbe11d937e84373de40178f3d1dfa157c2aa93431eea114421982ef0fc65b6c7c1821b1e6d0bbe7ba8f1100523da42dc8f7b092209ecace421b9dfa00bc79e806f1ede4d0c7ba843300523da410d85250a5e00d468e8d771192089440e8e791ec60acc463406f9e2200bc79e934300523da477e80f905de3de40178f3d06a201bc79b81670aaa158c0c082190abe3dd42288905086611e45e08f7b061a28ca177cefd005e3cf41a8806f1e6e3c441778227005e4dfc79e42ef9ec6012401380291ed203e410c816700d220cc5018f6d05fe0bba18dc5630aaa060a0f4c23b03b101be292852b0ac6155401f8183028500a60178f3d00de096c4188efd005e3cf403794c11e6e00a40fc8223046608dc7b18f6f1ef2012432382b51eea10cc29c8833103a07a418c831b10f63db215ac02f26863cf2037c831005e3cf42b085551f060ad43ba81f9044608cc11b8f631ede3de43e4861d0f565b247bc86471dfa01242af85551eea114401684330cee249c496881d106e07a403783571c011dd60178b8f1e790ad60178f3d056a3dbc3ba8f790c6a2ba23bacf37005e3cf415a8f6f0466075c7ba852f1062158c2aa817d0abe1554418865f08a23bf47ba84330a4a058c5ff42b590623bf479b8029005e3cf429285630aaa0d440b3818110d207e411182371ec63de402486470c3a1eac15a8f750eea10947be486990623bf40b3802f1e7a14940eb8f750a5e2e2c103821d1ec656c47bc4831805e4aec79e476f807a20ba2dfc5250b7e287238fc64b145918f6292852b0c5705cc31e402f805e28e47c28a190ec228bc50a8f6f0b7616e429485250abe15842aa87e50c561c2c39c93450e861d047bf8f7709663de43e186450f4e20c43f48f7111d23db43b7871f12563f7c212842f0e523dd2418c8311daa130477a462b805e28e47c28a190ec228bc50a8f6f0ac215542d987c3039b090416e402f9f0a28643158761145e28547b785bb0a5215843fc87fb11d23db418287e5005e1ce416e81f9048207347bc88690f4e1c7c3b74a398aaa30ca489c4331225286650c8a338fc63e0a50ccf7b143209f47884a2f9ed2286413b8f10945b14a4293862f203d28a639c8a258d621c0a50ec5bd0325285650a8a1d1f060d442b085551f0a1f1c1ef87a91bf528860d18c44943b3c443f18f7b04fa286601b8f84942b14a418482fd1e6e5b5c7b64a038a5214ac17c48f18b7214949fd8408805f00bc78844e78aaa5b021f9c3f311e2139a500c83d016d27f6137885520a5272ea16920304da491a4e1d42d250526fe4df827704f609b48c849bf937a41dc1359096937b09bc13c906693630c2c6a149af84be1f224b9c9731d1926b623c8fac86e30dc467e49a38bf217ec38049a188ee3ec2272c4e109ca3aba4cfc5250b892676911930f0416412a4a6c57712990d0e2cb808d0685265e4cb84dd09b22cf24cbcb3909ca3ab24c3c647056925f64be90d725ee11dc97d44ad8bae157c25685c492fb)) (q (ReplayFast.packedGroup 6 0x17569a185d4934309b489f9149060245024cfc27b244926364c6913124920c1c91a498d931a44ec17f923c931b0c34180912e92fb0c044a4494ba27244b413d9052929348c484c827b24d9250e13790e6925724ac1368275228d24ae82a826f20bd249e42a85fd2dad17ee13182610bf62522485c9cb138517562ea86ec91e34ab4962830125d523be3ca9355069921a613582772135210e8d3923304e242b2178c6b10e6a0bc2226c44d0727210c13e8392908741a4139908a905741ec136919287b75b0c1ed477599f21dd48934829905220ac8a0830324e920ae18482fd227d20a68cc956b2231130626090a08ffb0c047a24759a0fa469c13691948a93280c2a445098a124662399c27b23811c8613691168d870c3c8a0826b22611ae6502869d8d3a0c2c18691268d3b458418791c68cff4b1c8ac830f2371196e360826304c253b4054899e8a73196c29c914e8cb70bf417f911e8c4309b48644227844e4dfa2f5c03b272116fe17a82f30c16006413245b58b6a1f922a4c1230b8914f622c854a8983433413c906e89730abca9c827904ee43a2065c0cb186512c61ac894a891b01fc0bd445588aa04ec41d448b916a23fa23dc59727d1082625984b50dbe02f410487f288e70bd45f1875b1631114e2d19502889b26fc8d0922f04e242a2222d0bb236e09c491f44379a8e324c1cf8ca487730d4c4f241a785fa0c048fa403d982600f41dc81a7033232c21dccc13034a00f218fc7af063e0ee41d983bf192d0ee61dc8c8c881f103c21b918904ea41ba21bc27d04e64242207d0cd239e09c49294407926a09d413e91868437492492587a72489036606c821b24f60bf48d2421b86160c048cb41e7a13a0c0485540d9a50a4664182927481af1d64474406f89f6164201ecc13007a06a40cd8ade807b2cc40ce8ad4805315c4014803d01ae01bc0208a1c80df16f4037819281af041c084817d0306010447881cd08a502ee500883480df149433f406b84160a64051403d820e04242b8821b1e023eb4b338029086e16e4246844d0bd600f420384331f6e11cc08381091e02103c7b28fad006216e4246844d0bd6039c0378fbb01763ee4387806a8177103c7b2935b005e02ec7a987fd0c06026a05dc09f03fe09c40f3406f81ce192c3fe8f5303fe02ec4858fb8807b041c084857104363c047d69667005210dc2dc848d089a17ac2de852500de00f4222847b14fa39ec245865701b2035c65f819b0cb63002245c5b909663eec75886e71b8511ee9ad802f0a4a10cc1f88fb7152a103c38f8f651f760a646e84445a6b600bc08484450b7a064cb6d808304e23d4a222c8151f7900f6222847b07e200f223dce9b0346336a222ceb707e23b9210dd6670ae200a421b81090b721234083844d0bd616f4295821b088a3bfc21a8faf08f601bc26984bf09aa3b6c54d871f096511ee0838eff086a3ebc08485b9091a11cc26f956715123b04259871f1f621c847d944458212041c2dc848d08ea10c42178f05088a11ce7448ecb0346332a222c1090b72123408384df2ace2a2476084b30e3e3c1c3908f08886f04242dc848d020e11342f585bd0a563c8477c8f1f0862086e203821b1d6e29f473d95671d62521465f819b123e300210dc4d9007b39f40d18cc0805315c408485eb020e16e401e844d091a086c0148f211df23c9478f8473086d00a64c68571007a041c084844d043616e424682d90bd6111401b847b0bbe01bc6e38ead00523ec42188f06805300dc2dc827504fa00a4abd84b30ff23b0476786eb2c823d6223dc1090b7a3ee413e8f53171e064a222c5eb01ce01aa21bc431080f39d475681a3197101ae0378fb31e123ef47e0803111de10c44688e751d5a210c41c81a900d6000c05b421b82120b6438585eb020e16f439c935b0e8200bc10d863b15ee00fc0c9421b8b72123410d8f211df23c7c7868f291e4610c42ef82171a3d086e10d803704e23bec7a98f51086211d42ef8eac84373ecc7af8f091f7a3f0c7df82710862085c310403d8ae2042408385bd0b721494b33898d007a123c3a0863908a6520a01ec2d903ae042410d8407007a1114017843704ea107e1388f54880f16e429485250e761d043198445080e20ac361800d083d086e16c81d70212041c01b8b7f0b7e114c207821a888b149408485b9091e55ec052938b096617ec415800701c910de7928f0d04e600dc79442e18bb2175c38242ad8eee1d7a051c027105102661708dbb1ba620446ea4033806612ac08480e080671cec01982dc80ab06a45b240338982041c01986330e76192c04882af046e090402a8a2923be036406b94df01460ab45098c63033a02645d642ad8122068c0d489c901322d92051c091144636ec636819b176602661bc817a80ab18cc258864b0cbe1b7c05e82ad0e061aec02a80371a8a34fc399848f1a79015632582ad0e06182c307863310d21c142ec93470dbe024423d854900aa1a74222809901ca028c35c40558c660fbc32f8091017a1a6c21b819b03462ecc717817b097201544a1447b87de197c36f80bd09161a6c23d84379b7a36cc6db8dbb0afa132420993a3086d11eeabd853d1ba6370c6e684c9071e24141ef847a8a7b1b7c05e8c6918de319426688151829122e6348c6f18c631c463684cd10260e3a156c6330c96024406b848b0a7a) (q (ReplayFast.packedGroup 6 0x34ac4b98807101a3b325afcd2116be201c4098b5896bf2d7c4068b5687f300ec1fc40f1ab9203c4536468191ee1a02079c0f30cb934d63438b5496b72ccc5ad881316a928ae49a8a2b10c134ce1c083c88c6f18dc69c4a2b9446284c4098a2a9a3f34dc40a880b1bad347668f8d1d102220546974d1d9a5a204c699474f9a3a1d3c40a880b1a611d3e696880d1a690fe6466874e81c70fe407146818d021fe2027c04f12bd34ee01d96ae973301245cc4d379b8220246dd4d2b9d1a3a1c4028e8a9a432cd459b88051661347e68a8d13101e345a68ecd151a26202468c40978b2a025a4cbc4e3132d344600385f903e5342e1ec81950bbe32c2683c173064533f61bb8a3d06d62fda5a2c599070d21ae292886a8ef302740748b4483971de40e549f19376066c4f84935926a56ca67cc5791ac1331e0ac834a98cf57745528a65100e2a82021c04309212eae3ca838697474f944664b99804e01b2079c5590f85011e02380f301a12ce611881f290db05ccaa947638ec6139626d84e481f703ec23a886c8ec72ce426c8762969310bc23a861f10d92d1630d847916912ce65a284df16712c1e5d58b9886bb2c1c1ae8ba2921b022ca64869929ed19c64868670968713545a14bcd98ce1b945e64c679dbe1b9c6eb4c3996e2135c5b74ab19562033455e420d981a08346004c15800a2d0a5a6cccd169a3372609ccad266e32a2605cbed000a2fda604cac5000a2aea5ffcad715c619a45704ba79cda2e9c6ea4bfb96e22dd41f88b6e97d32b640d28b7097c32fb40cc8b2a97bf0e94569490397c22f7c4818ea897c332cc67483a519452f7e1d883bd1c9d2f4eb868cb09367566465546f78fa226cc4b486f6979b1b8c6e6473384ee1cca5e0c5eb272200fc0bd47c58b261f124d2d077060a42da4abc6c70a791a862fe86a083a307448218305203909761dd825c8f6f255c1cd435f8f160d7c3db498b934a57e23e9c009131507ee3d981fb26e109663e9825907351d1e1af87469317118c9fd4117928e045a329c7d1131505e6329817887270e4c4dec27b13790fd630f83f4976b1c545da4bbd84162ef2156c78f0559108e2b7842297731bd437886f900ce185a4a2d4750de21bd45ae80670519225e1c18944815f009c05743b386a6225a141c3b30505212e2e3884a962718bc589498b876e262a063c15f018d2ede3c8931e8e1b15dc38641498b0a0522067c0a1019d2ed614f8f80976304b46b34bab86d20dd45b34ba997d20e8c5be495186be0da463a40dfaa0e037a430c9510e862182547c3eb07da2a3a5d3c2511b2d07ae1fd8f3482b7056c0f5834a974b4b1c8dc8305253917d655389470b32578c2fa4ba386ce37925d0c06709fe12ca580c69516012e7e37c9472973b1e542c58525173a0d2212ec6eb04ba55ca5cec34f070201725cdce6f1bae09446cc4b99990e0d9c5bd4b978ab60d3a5c8c69527be15ac580c0890a22369a23ec08708f919e65808d0106ca3792000c67929ce00025c5ce431a62077c6eb4b87870235c21e0c3af10160afc1e0835327752b763ca8adc9707055403a818297032ee463e4a85850a2a125a7d44527252d361f88cc2952b132454a4b4199c6205467342a18706019c2cc87910bb21a543de82a11c5614a417981538026054c5cd4b259cae398c6f18e5c960f2f241a98bd2932326440d4897695d718145754b0186b60d4c67d4aff9caa39ac72a8e571caa13247314af7898e300a578c5950f852bae3058702957f33046f18cd4955f3b9c4038ee88583104c16044cb8b2e022449f420983121f441de8208818736a437580c309951bfe37186fe955750aca3942c185822d3a553c3830f2a2c62098c78d02612a1e4a395d3154d2a0e5438a83100a3a72553c38308c214ca54ac0cd2821255e2d484a2925f255c4974a8f8976019a544c87903b52a1e4068a8292af20344ab4a839d3e204c777492f925e3a7a522ce85148a331a23dc08908f5291652281a31d8529169a68ec7033e24ec0d18ec3148a39847624a4583362bac60546f7877a1fba038c6f700e128f652283709237346c48d8a3c94fb34ac7128df7100a37ea53ac275204d297652e836706a62e0a52eccff06ae2e1a52cd15923720c0c94e4a55a2824a141839274948b0ddc1b38365172124d649a8813101a377249acdd7100e3752203c407248e24d413891c086e30ddc5e683711bf528f668b8d13100a346248dc813100e34c23fbce531c9a201472847a1923634ea0bcc7f70eae1e820b8c17902e126c651e8a3304f226c251ec2fd060254f20d3c1a7254e46dc18592c094730c3c93d4721a09e1c8488c4a33a0d6465c13d91b2834f069c8e3830525b528bea98952e8817177451780d880831b5436c956310ca01049ef840a945f0bf4180882a945b439c18390b6929724ac4a54a27833a30e250fc0490c8e53a250ec6f701c912ce1f583ed0966019a50dc5591fad1d363a6957b022525362e5894c9367173c4d94a19805e3ea414f8f308fd31fa46eb475f8fc61f843af47ff837e55023afc75f276514ce2cc87ff051a14cc58c4a17a4ea46a413c92a2942b09441dd9228940b16342ea4a01add60d3408f93d093cb21943e349cb901254824e1c9c302c6059480549c39fc605a4898444d937e1132098c7d104a20eec09893d2935b00ec11e94bf03b5) (ReplayFast.packedGroup 6 0x3bdc096895681bf4d4c0a680f51d3a3ad47758ed901be39a207ac14d26a6172c07a8c2d183605ac60240f5a6a6053415e812d01ea1b1c18e854b08b20c5474a431da6a639fc18ac19b1b0903d67708ebd1ce203d46ec42bd8b96380470c8e0f02d70fc437186c702c3104c4aa414d98223564745406380c6030c4928ac51a7e2cd2061c0630182249405f80c3029a4d4c44e94e5283a05844b9816b1d3e3aa47408bf91d2e37f4096842882d720446ad41618f12201c4018cb317ea3a6c7448e7d1bf23a4c0a3876b00c905360608063017e030ca0e8925029a2b94563819b166d053649d89250ba21e244038b0f15aa2adc631836327e2051c09684271651030e49280c326a62274a72941d00ae05344b98cc519d105360a68d3d18f232bc5b68453196505363c48b07193657e4491896b190a053466d40c3924a176c5eb8c090c4e50742c2836f1276352c096876b0f122d4c5888b230a06542a031c925283a05840618bf727e239fc03180e7018234e47458e9d0af60fc46fd8083025a02cc451831511f63a54470847f0d8e525475340c382c2030c9f88beb14ce03045f684d70af20fc45df80830ed602cc6b08d6517de1b1ca4a8bf4818750742c281610182030c7468e9f1bfa0dbc6a9812d11f64d5c9f88e8100c6135c1f8943f02d5030e0b082bd0182200c18e93f106ea10ec7258e9b292a3a3c0618db8887703040b082bd10060c749f8837509ae018c04180b30f1217442c283f1062a10ec1b78d530ed604b447d842726ae50fa21dcdf3292a37e21bac7891bde39e47228e7d1aa623d41e394951cee36a46d9431d9c8e3a242f18e750bd236d427d80c31d050af60b080e701820c74a0e83751d3e30cc2c782bd1d010dd62ed8c0a857b020c05982bc863b03042ed8be0857b018c1f88fdd27b6435a0b0c0e71a8603040d280bf02c220444038c2f168e178c05985350b02135ca0e9495179e30945048d61183905860b08b47016617a461984bd0ae6161c2c78bcf184a13c45048d6109f630720b0c0e70bb61e240cf941d27e22f0c5f48b0716ea40fc5b740c1924a0302093c79502ae0e0c1a540c1a9be4d3406082bd156e14045948583166a049c5908b0f06c62cb4209831d283a24ec631812d29022ccc264866901961b7c24d843b02c22b544988b04863b14045948b370f125204599831d1006542215ed34d01820dd45628127057a2044a408ac2857b2ab4a4082bd01c20b7c558910886eb03041ba8d3f102252046c3437581820dd405f85012902361c0e182cb03362ffc16f929286eb03041ba8d4b100e34fa1bac0bf2902361c6a1837517610b06919929904bb09d485640c1a69a140412e82c117d62fdc271870b0cd21bfc5b6812717de03040e18bdb177e020c4508bd1175a038447c825122051bfe27182c104ba2fdc2808bf91006049c37f44e384ba0b04a408bf485834d34271850104ba049c5d782c110223512160c19f0e162dbc9a88b7305822d922a8c811101630c229acc07100e3012271c25d033e52045bc425d8f6a0694093941d0a6a4d3427180630332160c65a8cad04ba31e465786690ed604b42a8449b91a62354472867b09351fae74088031cfd14d6280966c893714d424d47b5a9020694b3045a192023342242c485286515463f5882d0aa21ed2229c36f0dc6200c22940c38f12030a29ac5a10a692f860af8be08c9358ec3248cc69b0f066c5704d85994a330c66b80df1999360e3e8839a92134a0c484909e9aaf123c24986c11aad35fe13e919a9a9f3c541388f4082ff055c1bf817e993731dc64c8c9b207e327a5d8c19b1a9d114e2c2878917621dac229435b86b60f8a6bec03929512d365a68ccc8def062437b436386c62ada6bdcdf106ae389a6bbc19918f11bfe5fc8d6b156e2fe45ed87d10dfd03f607e8bf497872d9c0028bc297af2c440028ace8a47148c5eb4d7580ae30da1b1cb0f06de2cd212eccb506de31e207ecea706de37e207ac7d104b903ae07a80eb06c503d608080f501fa3f22605cc0b033231e46578cb52d4632aa5f0ce8b17c232aa6b7cd6f01fa04047ea4d6fa14203dc80a4af98c4e2cd237fcb6d17d62fbc57c80c10aa21bfa57ccbdb16da06245b68beb17de1b8c57c4cd199a256147194c63966a24ec3b58b0e87770ef41dd8c629a8f351c56a4cd1ab2233426b5cbdb077a2db2668d589191932f61d083e298d70dd46688cbd099219a4b3c8c6a969b335c5a693e697bf0ec45ef4ba9975230b26b3c19b1995356e617819b19d133166628cea9ab3066c6664d57a686103a6a9c5852d292f3e5e7876b184933166448cdf010a33126a7cae512462b4a5d4cb79000a303a491c3a5124513c62788c2f184a2f3c60382cb0ed619a45d48d5c9a97066c57243158b960c525f0c00517c1351e1de8b20878b0f1480b80ff1f9d302e6058b6c94eb3f4c53a900a9a87350c6a2c1a5033e2dea6a1cac51a7f066c5714d3d97de32b40638e829a732cd473f84d71d1530266048aac9a6f1e74a5b4d359d02201473f43f5805a0fd2695c5590ad6557a3fac4c509b63a423edc5290fb61fd43fd4b5b901e19a473d468996b634ac40786889a572cc44088b568feb17643fa953695e31e44578412182420bca68fcd1f1bb6374c4068dbc93cb0a344f246818c5e1a02343cd350d0e2cc44058b589a43)))) (q (q (ReplayFast.packedGroup 6 0x3662056c2571b2e31543ac8afb141e28440ab9333051e343c030808900fe01d40928135087a35e41bc8577081a36041f888a311ea23ec455935728fa3624a4280ad049e358c0c480830746045c6c18d98881b283c508875915f6055c687843d04ae365c99980891af215dc147807506f21664b0c8b7f07061e542068061006e115423194371b12124428586c51b2a19b446b82d10105095e62a875904ae2bea3acc083033e315210ac2150f821f3221ec43d017e363a21ec95d18a5095e01b805680f701ec12b843d06f1115627984548e5b06ac0d189788e331e7c30296d706951c3638c8723261104fe0ab813e8dff3c9c7ab46e79f0e3d820f6c1ed2d9907ae0ab81eb02ae28041a246e3939a273c01146e18f2a055c3e28893154d1b0e3368b4f0fdd1a8e60b80cd1765173e1f4875300cd13962728763167a2d0c5aa452b8b9e2dda0a4d1b9204607fc0a444e589ca14ac75b84d71d95084e908900904264602333c6850ccd01e603c888c8837165420d46618f26165433041fd83fa3ffa32dd547133519062e485c71489189e60a8ade8bd304f410a889b267d178e25e853a83031b3c99780930301173e5bc880f16f5024e00980928917122c46745a7a97a34ec0bd45a59946203c65242a18b3225143c88b5d27120a843e1458f8a2a04521ebc38307ad106e3c9841a8b0f0d442d345838b06133457b45839832137c5fe442189be19a4210458197ee20145fc44bfa1921eac87641fb897e07ea2bdc803124515465ef8d468a9b07e467e453d85b2243207dc43101f514d640786e089e3202c27844d584f61352291ca350a4514ae07389968a070e0c56e41cb8f1e072a156c7d705590a8633e82a08a030abc4d840418082150227dd42b0cb50ece18c83b289e30e9454241538a56054a271c20b143d137618586c289ab27f44de40a38416028a250d4c51055126e3f186d50da21e82240c56f156911fe4048cb688a7134c594443b94d2203c537435b85860d6a214c2ab1c521282213c19f164d05360d1814c877709ec6bf4375908621a43ac43638352067465b431d874a0eea18ad09b04fa46520b5c5a50b460ffa0b0c19f16a905360d48b6a8293482c8be82132005051e0d0898281bf54cc55540cb8b161f0a063c4cd0dce1a8a061c19d13b10306031859c816309444e140858576502a039c0cd05550196130942b26bd018ea0e8085017e018c0608065269a24940398bed177e2fdc5fa8bf10ed602c455b935329ca032c5f5896117dd02c63638925016613746b280b080e7030c06f814927e205340398b351d3a39fc75394e5025a1354363853d1d2901ce0a393f1029a174c063807302c253942f484bd02d63a3c73c8e4b126236e20b5c36f0b0a051c2e9812d0ed6354c47a88fb11ca4d5c0b583f10cd24f2c213416b8c8239da0b0c36f165224ec63184d50cd2172c09696050a9a4f12039c36f124a2ccc74d816b1cfa53943b584271d261e94039414d961e37bc6fa8df929ca135436380cb1be61b7c0b0414995aa31e46598cb5195e4d4ca72876b195232b4334807281bf3a245958cab1c8e4d4ca7281471cea3a0c4988db48187030c0cc80b318f232cc65a8caf09ba1b1c2c2812d0ed612046b284591825019604280bf018224942ed889d292a178c9a6806517da2efc55b8bf717d62fbc5f880b30af2135c1f8831480cb037c5948b2b165a2b5449d8af918c62cd40a3806500e5037e061814d016606640618cad195232d465789b3098a160c18a40c3833232aa042d41d017e018c06080df018605249a689250bb60c74042836326a653942f480cb097a1b7c1ba86c71cb6308c602816118350dd66168c0318422ea40fd8c1886c72b0c72d8ac4810b2ab49a98084863b30445b88abb1cc2303a0a4c7d5124a2274a4a85e312762ae44bb8ab3157625d455e8891158a1dac3d986df1a81030e06f8149269a030449293f10186067c042cb7b16ea2dbc5bc808516cd052606f80bf01822494a4a85e3269a030c059819f02910c563b58d6082932dec5b98b7518722fec5b3876b19f1037e0d293f1269a066c06f81491276337466d8c9f29ca204463541498182018c05f80df0292070c18a8925160e04b42f494ff019612f41ce86df06c6539455f86c7063a22f4473893d05960f8c396881119861c3466b436395c62b5c57080859022021218ec5cb11ba19ec6a98b4c862b321c6428acf18f62e049a788110d8e539426a930325f22c749854149924a29146b382cb269a53fc1ce819b160e333465c8c7d0ed6204467940df80c6030444e94951276037c9a687d5033614845718adb15ae2b3c3b58d530b9e104c3d988f502921b7ca0c8ad0857b08fc3e540658f4a01920a6c14d161d07ee1f88577082607ea0b0c3f10b96058215ac7372a66113207ac72901e905ae6fc8e9b025a2fd20a6cd77177d03d67fe82b5081d018e9a6806281bf066c56c40c3833e2dc2031c0c10186249406f80bf00c64d4c44e94e5283a17a425e8315029a25cc7778e1b01ea3afa0a6c14d1d3a202c775414d829a4d4c0b582bc862b2fdc2a88c2c82d705349a9812d02d6202c3f584291d2905ae09693531dc23af46f186eb1bb10536745880b1da103d60968ef708523b8a06fc0c1018624940319353113a5394a0e85e9097a02fc06f897318623bbc70d8ee31d7e) (ReplayFast.packedGroup 6 0x54d46a48135005e1ceca1d939707f9005e4928e151bee3984641400f8496198c1224005801e005c00283e92a5256da007c017001e299200bc01d002e06940cd800500ce27b4423897a803b005c00283e92a5250744dc4017800a0fa4a9481c0801f5074002c00f01b6176c047809100de019c00b8a71130a00140cc8a5b135613bc5e34017801e036c0478091033e176c0378067132a00144c484ef03362f1c4bb400f830e0244037800f0042007400b89f513b627a44eb89f92bf215e44b5890f081a1b8a06dc08f027e023c1078195011f173c0488067001e07dc265892501b6023c3208187012201bc4fa89db13ae27e44f189df114a1f441d2896483ef173c048806704ca52540fb80da84cb173c0c3809100de22dc32d80db0592023e0378057011d061e3ea80670bae149c1f685c500c60fa40078017030e1d4c0ca820f1675061e3ea806f0c1a18442ff818710a21e1436e87e483ef07dc02b82ce83ef01bcaea89f4830f024403180db093a0f92078c39d28020c7a06dc06f15420a4c4f640918122019ca4a809101b6179403340db80de319a048c60d0c22185430385ff0122018cae4409181222a7403394e5124a264c4dd81a514d9024603785db01e101be03385d70c1a184430a86070bfe01bc0c382830122572454e880d15524fe41e495d913e102461f4956303ee024413280db0b9e01bc5228a9914f615f41e94265875a036c03383e907da0fac27c9439020e130a0fbc091030e29e2048c091077e01bc30686070e02061cae340918a5a0ebc1df86df01b60eb415785cf00de003c306801d0bfe171c0fb8a77151a552c447891712821cbc01182650122293c9b78251062907de2ba852d075e0a0c03383ad055e01bc2eb83d3150207dca1488db123a231451f812d061a26ec1f195d9279a240a1d7c3ad01b6173c033800f07da0eba1e9c3bf0dbe0eb4157952109b2245c4a0965f00450efe1d680db0966042454743af8b2a50e4083893e875b036c2e7806f001e1834010801d0bfe005c01186dd26de569c226428381b601bc2e7860d0bfe0fa4ab181870c2218543038a6d14ca296c4ed8a4d14c2572426c853b12220f1c048819d25660f4c4d5418781b6019c27e859080df019c0378283030e572c5324283830e2994141818700ce036c048885109fe175c1f485cf075a5764a9483d11486296cadf84d325ba0efc4ed43ad830e26aa141c18701b62a4c52b418781b62a4c0c38a7f0346277a0c3c0db10a2061c55281a313f1061e50680db01220ebc0c382830b9e10e2141ca0d00ce036c04883af030e20342be8ba10dbe175c3f884d3034652e44cd878d2bb2274a0fbc57d2a3d061e2e8806701b602445d086df10a213fc2eb83e9004200743038017137227b4aec95290b9e0a0c524818703ee0f4454b8a8b029e1fcc29083f10aee25bc90992dd1046077c215876720590a0e3e88a5281b7036c14189ab12ee4d340d589b885074d341414397885e40c2141c0db050626444c24283834a134209fc97b0506276a06dd34d00ce175caec83ed0c1a0fac00e8607002e024406d8547079212ec9fc83e50e021cf409f837d8566008a1a0c5990bda0c8a176d197234a0c1c88c4195832a25ec141c1ab13d9065624e8af4830f29243c68aa4827f181c00b81f70122183400e8265063e48a49008297220d03c630686110c2a181c2ff80f0815b06540674083810631846d883b11b59020e04183ad2b25020e65383af192d00de1d183a118e5008e01180ad0b562b2c0d58082804702b4011803712ba2d8a01bc2ed0159008e05680830346271c0118c5b006e316403fc117279900de0568083034600dc09f8c48806f01fc092813d087a0df405683970cf6254c3b58083034600dc0448087189a4d845bf413f81060df403f8125027a10f4056839711fe231401b940f097a0da40d18115055e32f4621407f815a020c0d1837d004600dc3ac86c300fe247c0bd964526ee061c2e08c5b18920d443b18c59050604fc4718341087a2dfc626828911b6137c62788a718ad0a0e056857f03460df401b8c4705060b9c3c5874714d60abc2d184548ec7008c0568083034651dc62d4759815a020c0d1837d00461d8420b843d0ed6316ca3b8c588d8702b404181a3138e1b0c4e28dea8d8702b404181a3087a271405680830346271c3618c4d11364012361c0ad0106068c4e3803711b6313c0c990050b8201d40aa88a7109605ec0be8c5712b60d442cc93c318b111565c9811486fb020c51080ac85070e7c1d18c468047008c04141e18afe57a2011c0ad035206ac0d1802303c2311a011cb63004610f4a94815707d227146878aca83c3008c21e8b63088e31246228c592aae061c0f0402381060a0c01185ab015a15d401b8c592bf225ac487840d18890a0e2d58c48804716ac6248083015a06a42d58b6301060e9405681ab0b5615d429680370b32271c4e28c4515960a0c6238157051e0e0c9999619024a04ec09a8b8319de01845bf8023189a50a46278a8708aa1f4c62b8c51097a1b0a141c0830fa216ac01b837d06a60b9c1418c428b57020c0d180ac881b1e246d142578f121f440c483bd2d1e25a44b58a0b0cf6243c59f839684131f443c6814f031216ac10440bf891a2e0c80240ad817e4d2c6aa80ad1abe095c6cb8c55006e358c0c48653279a)) (q (ReplayFast.packedGroup 6 0xae6220886a852744ec138906085070a0c88b428584ca464a141d12304ea413a132d1ed04ea41ea123c24706060c24ab482732469091e1ed827322620bf4897424584ee09f494b830524f1083e10789a5060a09e484e420fa1ce09e485541bb81b2140450b8733218e0c1483641b5a35e478c18091bc83335b6c64896b4828f551493a413f881628ba071c7e303b5030e92592d904ea432200fcf391f323e743b98f8a80371284a6791a4802b09c48e3400d801a276400680c3002a29bc518813f0036297c223801e8037292c00d818914820b9c0da81bb01c64f3453983cd0fa223f48d583990616122a071c1251496006c52081b503764f3453983cd0a7223f2061c00d13b204fc006801514de251c00fc19d134d006e1ce83bd27f229ca00ac00d027e005406189a6802b003409f8015100a29cc3d1843b13b2184c300801b0f0a051c2c6813d0a4a2edc1238cf11789006e006813f002a1e8c21d880514e6008c52589d90faa15fc518841729461f9452f86410ed6177c0d08983003629045e28359176e049444a401b8372506439b8a1304a2499200ac00d13b204fc02b8146801b00340d4813e801b0914141801f001a006c0dd80150332038c4cc894713aa58541cf82e7036f0f2495840e3833227cc0cc89d5036e008c12281990506184c0dc86011332083c071878524e609444e440e381c60914141813f036a06ec292858d027a1dd439682478bb218242f28bb7178a05c423e937a841f1d843b5820e836f09141b4813f0afe066414189d5133227dc3c495f912d6243c6a881b70d250916132813e841f105c4f341b788b6279a0ccc1a3027d038e10780e3050604fc1328199034606a44fb89ef133209144b888c5048e0d4c1b481b6848f582c0114245a87a22b40dbc9f3128e27420ccc3a3074a27da071c13f05720a141228285050604fc0718199035226620ccc057033606ac4ba40e3850a0a4c09f81b7037654a420b87610346038c3ce815706960c441bf839d0f622702071c13f05060a1415f876103460da4149857f0332184c0da801f001a006c0db8609002a58543c5839f0766401c3a3872d07122784157808701c6091a15fc13f050a0a0c4ea805703562602149c20f027e0a1414982b9834627ba149c293048b27341418244852704fc14181a30afe007c006801b002a279c3b582932c2a0e7c3a382cb00450a4e3b583690346272415f83a10f6235740d489c10cd22664a3789dc850b0664142813e833304fc0cc8293050602fca3a86090c1e1c0c0dc81b5001a008c159825124660b7c16e941510765b5418a926e817f02fc2a04293852604fa05fc191017d0a4e0d189c8850b068c4f94283827e203414181a313ed0a0e09f88130faa068c0d489f313321e444a389a884cb068c4e6420f827e06660d189d4832b0944011413f80c628ec1328195036e06ec09f8a9f0332291c3ce89eb041e0d2c0cd89b506fe27fc141805f033e263a141c7d514a2288c4f581b9036a006c00a881128322a6c01186f904a206fc54880e5019a43c2107c26500c6066452389eb02ae066c4da41998046018c51d8a5105ce0c640dc81bb14460f24a66413f80c6294451d8265027e06e40dd820f136a20c41738023050627fc1c2819924690a0e0dc81b5037606fc0cc9184841f0994031820e84cb018c531419580c60652122c05712b107de4038369277657e20caca63154607dc51d819514c62a8c52885ad13d506661288a22832b28ec5318199055e2a8c0ca8265027e0f8c45d83c7048909963e88a50848b57d454f8831136a083e0cd89ea827f0d4c09f8a4683ef0ec44f541c1889a008a0ccc0631546298c51d81b9036a06ec5288023145e0b9c1ba819593d6201c0cd8a9f106226d20c3c50d2a76449a09fc36906ce2a7c4a389b482571b04a15966504c1036e64280911bf2036c5e5819f002e2c5a06dc19b1bf102fe2ec87d50a4a1dfc51b8e230d6604aa048cdf903463212033c06710262044709406780ce32140338c8300ce023c002802300ce30d433582d1139a1e8c05f838902ae343c64085c701b631ec1e186c50d8e31f4576809081b7001403389cd0f4602fc1c481571a1e008c61a866b0afe165c044969302760b74a7c8c7d127e53bca909001109d02fe0338c350cd60dcc16887a305ba008c94082d3011253e463e8fa70d8e4a0a048cc7f018e3172047c1a916cd019e73080571026384a00bc005124a005c2cc8a3b1bee111c641801d1c2e0ec4033828f28f637b46f283cd19f6008c2788e1300fe4ddc0be8b0102aa064ca4785c1267e590445380f5008901fe002902480df00142cc80be80cf249451d8017003a166409a806702ae58641c18cef079e00143ca834907f61b3cb6b93ef0d421f22033c023000a24946fb8a3b002e00746f28c831bda062470b80670f72384c6d2880b0261019e6f2878d0fa2320c0c48cfb0cf236941ff8b03064d0086142835a803b001403f4017924a385400b8e131bee320c02b8a7d0bca008c6f68e0d03120e8c00e8dff082600845db8bc52732238c36f8da52a6a0ae406682ab110e222c50588ed0f6d00864928dff0bca383409e813b1c22008470281fb0dbe3522010d4a30a161b64a458492803b249400b8e131c2a320c02b8023147629f43ea85d90b2e02242889323021e4d640d6937b0322) (q (ReplayFast.packedGroup 6 0x15d463c802318ea185430b8c890f1a0eac3f18c77079a0084a7a8c35097a0b643a690d28c2f320430a802309b2142c9ac825b0fc6229c36084148c2b018c64185c70aea31e40118c7518ee11442f08c890f1a0084a7a891918691786a5184d9804631f430a8c7900c6320c2e480db0596205426c8617190e15fc4a885e1123a231422883e28c2f018c64180db09b231e440a86c7059651d405f86df19021a3439746158faa18543c889a88c2b31e4643895100c6320c40995190faa31f42e4800d178a13bc3f287610bca53bc5dd46138c36191c1058674850f0a1c248461192924a5c13a90aa8c1f197424944e38c3e10cc271460da176418c18390ec8bb7452c93e8307253516b68c6907304da46722c9d25f21ae09c48ee40758a02055c9998383051e33bc03a87d306f113065fa80630b25117622e85db098111765fa859316f11046a49819281232494208809108ba2ccc2d6805700de3a9a2d6c091196511764928161012206846594091924a01bc04885ad19ce0da406d4091924a10440b0806f012216b46518ce919ce57e43c4857f12d6243c206845c8b5b24942c9c1a302c101be0b084470022164c754806f1d35164e0b085930346328a2c9c161012210440088bd50b260b9c0d18903079a4ac41bd860c882305842088ea90b27068c674455386f61b3c55344118822058440685b3088e3a6a208c1610b66203403780118f2a4e7c1c18157154e0a3c999813b026a1b3c304834b0022164c59c406f9bf2393c5ea806f196623f41a8835526aa3454667969a80df37e43b08cb31c9e2f541db82e70fa229a40c488fd07320d4445781a105f62ccc467812500dd08262a98411041113060318160874316640ab8383051e58641d044738b320e1471784730f96090c93a43bb867609220b0c16100450e8667786e082c3338475080db1cd619946e983a107763bc40fb8ef31c923a840cd8c2702c216b416e8ea11cd6374c128808701b60eec2608ef106fe51bc4718cf106d2402c0e18eb70276491410d84332916490a2d6ce491d4239ac6e983a104a2199491483c90faa066c06d83bb184e3bc41b4922706fe34b448a96412a8105860b08ea089830eec7788dd317aa39ac128915519c10eee1dd84c1279a3bca260cce117aa3a842d68e6a87773a843328ce10336309c0ab8383033e2d546678d2d05ba24545e0836523310b3e26083bb059d0a26673836919c215fc2e3876b0512238c0438bd5073e1e2c3a38bbb055e5aca144cce70ed6171c61e937919821a9414496a1282e131c66583ef0ea63352306c7e7051e240c6518bd503562b84a3d8023004230f222dd0e721c21e9c87441d783ae54b422d434d83ca50ac3f241cf839e46148c98301230d0ce613883ec848b0ce40ed420f848a083a0acc6bd092501ee3ca815906990016002807a8bd300142f4449b800a126a304c0050c91181e00286808c0300144f245ff800a2a22299c0050a6517b6002875e8083001402045d1800a21922e7c0052a2113d600284f48b5700149d945a3800a20620a0c00502811646002864e8aaf00147034547800a52122a0c0051c550ce60028338822f001408b4419800a10621a3c005068d14fe0028d228a5b00146874527800a14fa286c00512411406002886289fb0014a7d4159800a056227cc00528e113c600287b889df001462544eb800a35b2274c0052919137600293ee89ab00149dc44d1800a21e2261c0051fb10de60028378851b001414644bb800a23da259c00526c51286002933e893b00149934493800a185a20ac66f082a09cc18a448b84a2455222dd4532c8111561aa836d1c61110652e835506ca0dac5e8443d863a513465b443b840639ec74884c91d4107260e4834a86ef0ddc51e8d16885710ac7d04439885e3d247ce83051f1510be21787fd1eb510be17e830b1f2110ae7b0830b1f8d102e31480fa87fb0c2c97e90ed20964c1c939862d013e03ea1f2c3e51e1d0fee2cc87c8828f26340a3829c87db0fb48638305215d0fb617e830b21710fae8fa827121d90fa687291eb04e249aa14dc29b1ee63eac79943e584da3d0a0a3c30d060e051a14ec9a10805084e2ab85670f8d081e01785c50a0e4d9c4c641cf839e492417e923c839f0c2c182923480d7177c14e87e8808f039c16c802320da073c8c384070e821ce43a191bf238646f402390f7020e3fd421a806b22f61b340028605238e177c00680630fc62a242878ba6839f3d2c7a480a18d820984a1581ce808f008c8c38047053e02848e14047840e470c24b8046840f008c050c739080d011e8e385df230e0284073870b2386081c3a091bf265624e442288f3008e13a42758ff508da10942178fe12375081e203802283fb084c1f2820703f90f9681581ff238d0f6e7898f3f04ee3daa1e9c44d0bba1f8c00d84dd061a1c821e1d11704da413a1dfc90b076209bc13a81e6875f0ebc1d882ff09aa44b21d8c99f21190ebe495826f04ea0bfc84e43ad82c641620b2c16502d23f2a051c43301450d6e1ad890a871f242c1a482ff05a50b46168838f25460c1c96b438f85a20c3417f92bc86b70d24180929721ce09b49364349a4f242dc136923a862345d417f92be85a724ac89c42d1a2e6454c180915c815b191c05642cfa39e130413b9288859328cc93c8277216d0afe28f84e5071d) (ReplayFast.packedGroup 6 0xb9449383cf174e01940ca830b231106560318cf11dce055c6b48eb91dea1f440c48399263622bc458961911c60bec45485550ab606444a6957d1d9a3fe46ea87d702a905161ef8063000a0d9469783671852005c7208dd50bb2055c1a8805f074600340cf8b570a5a58644718d691dce15542b9812503223ae43ea8483174e05141808395115e22c417d88a911460554766414580c63b9c75c8189028a239c0aa8ecd0a260fc492f415585762e1476e8a9502c105160ca94228263067c58f4117a982105202fc1a300c604c400b8e1f02ae0014006805f033e2c9c2968e67028a17643ea879d022e50647368e490dbe0da440881612742398c0aa812502f2528c3f28b2510c24c8a0bcc0230fc653040a7415580c639b400681570a5a399cb498e5703f6547472e414f8322101c22681770e7a031a0a2c0630262003400b8e1f02ae067c593852d1cce017c01180051cde5c34403880b1cda05841478aa7199e023c1eb81250ec2342472e8e5706ca06fc2bb954280bf018c00b8e1f0262051408b805e828b018c0a2805f9cda017c213414580c6005c70f8131079e0514213414b802e018cb85413180c6068cb814017802e008a06dd22323020c1490440178346005a063c00d02de05cc08780290abe01642e2943b08c60de202dcf4d1e9e016c8be4061833e2d6200bc01700c101d616c838880c30c641e4800500c6018403a93f90182066c5d9848b17c901d603196f880c3053c1d4831900c601d4063806127f237541598ba7254a48a42df927680c3018c6eb8ef505660182063c07507520c640028063018e0b9c8aa824f1736434ca8283e124ed031e3d18075000a0d4c1d4831900c639bc6d787d51c92501c24082b3033e1fec86986df24fe2c9c5db881102e624dc09281612dfe045473393230a162c9203ac00506a6053c1d4831900c60abc030807505b60b741c48bc1008e06fc6988d1b2a0a12c468440758752053c1578061000a018c03a8ef51cde2e6c8aa40758632018c724950500ea031c0cf8b271cc20b640b040c78752001417388a122aa0ee485880bd04e208cc7f840758632018c6ea8e6d254a5332030c00506a60c6403193f91cde2e6c1738395115e219c19283210f0e2e2c239838502420ee200bc00506a60ea418c800d00c61f9c47e878d033e066c1e88b2713f639b46d78be50b320f04159816109e234240df832703be227c43b8221043e197c03080172b2a07c40f781d52b1e071c3c9815514320a6c2b8401783be00140df859922fa096c5c783130f8500160028063190637dcb14819b002e2f22033c7e30f85001600280671bd201d46fd81311bfa031c40780db1a921be46f981a1161e3684066802304a239240c4857f033a177c5df814b0fc61cd439b92650f4e49820a5c00d0faa12042968df51a921be46f986df1bd2008c6d082511c9203c43f2876102962f140f094c102f10786b4988e31bde33dc20982b1085105e61288125284626fc44382aa82971bc4006879d02f212ec880924f0c7e042415a40c780ce01d46fd8063018d03b6076856b274104c60318805018f015c67a407580ce001403a8df5033a111c5df407580ce031c002814b1bfa01d46f8813101b6171c29083bd0fa206242e6806319ea07846f984590b5e22d40118d8304a236820f0c19d177e16642e385750a4237f41de85cd001a175c27f8da1079e05146f0878d03c24f4c2ef8fa309e2016c67b81df242907863c6814f12d208244b541458b320e0c14793332c3204d40f541318aea272c4048911078e4acc6d0407580ce052c6fe80c7000a0624006802303c2036c40481a1033a2c3c5df81451be613cc6d08075026237820a2c809099a127c0a241e180ce008c00280c7029637f41de806319ea023e36c808e82970014033819d003a2efa063c0671bd1023e28583cf1aad019e0d1800580c6320c0068c79000a2054406881301b6322464382a1011d001600280631906003463c802318ee052c5b38067191258cc06381e1062a321c2cc844707ae14cc26e8c8118f61d8446d8c7d08c233d218acc7903c200140318c832bf225bc365831506e630d467a8cf105b2021c64085e302290c5663c95f912e223141f182b318b90786002835107060dfc643898b1869031e63c80671912052c5b38c770046001406d80c706a20e0c2bd8c86818f036c63c8c7700ce3224b19800502962d9c0ab8063190633d46788cef190231ec2e384df03c200446434067800a052c5b3815718f2008c0318c83001a33d408b852d190e320418a80db00ce0b2c1bf947928de049409d8c7b269e3174a1480c718fa20ec63f431580c633d463c80230faa31dc62e8d491c920acc12892330e720b643f2926f04b60c520a5cc7900c606a4641400580c6320c0028b67035231e2002c00500c6320c0068c79102a203440980db1912321c4a285e080434d542f7400598ea018c641800d18f233d400285010d3e31f426c8c7b0b9232242be84d318ee114471c400598f2018c6418c810aea171c01080db000a322426c8023059631d400e8c7708a2321ca8c895100ce1084b05808718f622ec45f88c30a0a221448786cb021e0d7c29d8c5d017a1c540a5400580460b2c63a8063190600343c683ab18ee22b4a7a8971099a137c4628c7f18f60f8c1a880048043018c6418c810b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x94400680630df61bf414687e5018e22c41ca82e5055a127424986a90c6e18e45788381180208345c6866d24b5031e362800d28ea1bf437d828d0dbe09440028063110622241408185055606fc56080bd171a0e049c481db0ab24c84354407590160552039c19b0046018402d8795002e017c0c483a30ba6018c0398075007a008c0318bb304a200340a08c1f0a42179427f8c2b079e023c3e88d83181a22cc2e5890708ae558406386f32a660a3450a924f27be1ce423784710191031e25b8a07035a03d4106924c80eb2ecc12881890746305c351807500ff0aac443888b14160a2c1ff85a9032d01d65d986df0dd63524615407380c60acc5d9405b8296005e00b806300e604c400b807300c6016c030805f074601d40b08023003a0b2c72183cd101601fc0638e34819303d497040c7800a018c978928b018e2c248ea830b037e4b241c28d00818f076c97483850cda340203fc023082e166400680890be60ab403f85051aae1a0c24e407f8b3202242f980631c7a001471b86f71c7611eca0a84cb26fe04ec233407580c2017c1d1807500460074047407580b601842cc800d09ba005c039806300b6105c71e8e3700c2017c1d183851a0201d42b587910f1e1e4c58083cd1c6a0fc420b8005001a008c2d581bf0fca170c48f85132722472203ac01700e6018c6808e3700b6105c71e80610b32017c1d18005004600749ef81bf079a38d42f387c307e24dfc8e4405b801a01d4063805b02e601fa02dc01700e6018c0308075070a34043de859900be0e8c0028023003a1df40df81d3079a3fdc8e6820b00b501d60398061001a01d431880c907921642064c073002e018c098807300be0f3403180171c86032403080750b320e8c5c18183063605ec2b481910276033434b86851b560584372880b07ba4bba066c05f0746005c03186791a025abc0fa8148819301d4039806100be0e8c00b800500c608f406380870cf23404011801d037e0f348dc40c780c601cc00b8130818b03e482d407580c216649f98075104a0c8a03ac07300be0f341d18017000a018c0cf8b1f010e169c33c8d01237206fc011407380e60184999838302ae1e542cc83cf00ea0d2c02880c51e5a4fca062d33302ae1e541c1834b04620c8a03ac06107061e5403a8135051d01d69978b1880e7225c030c023000a05141b4801700c6046403a80c503aa066c1598061033e2c7c5af8ac10f3a39249d08b4b01c2033487e90ff06fe0b6a030c05f074600140fb836900c6067c1f180610c4e22ec6a480ed110a1b7c0398b4a818b01d408c805f000a05141b483a3002e018c0b0866505be20442bd83e300c222ec3ea88ab072a0b940cf85d9000a018c58f8b0b246607942fd81ad2a6613ec4848801041e0cc4152407580c60514730816100ae0f844fd819b0232017c1d18017000a003403a83cf1c8630ac0ab852d1dd21dac06281e50bf60d342b284fa818b0014031922924ae0b6412d891b037e462203ac063028a39840b0805707c20464002836900be0e8c72480c5079248a403a9240818b018c0a28e6102c2017c6a486f10dbe005c002836900ae066c72480c70faa4ea42ec83e102320e8c0c4800d0f3a1fec0e381df0af21dac06280c908da536c097888705560aa406686a303ba12040a78329265e49220a7c46d0f3a1f542ec8005001a018c24d834b0fca0dfc0bc96411a524de40df8eb10ee20fc48c5412f800a1dac2bc8881141619eca11839509320c0c13f84790501032602f8d490dbe1f542ec81890746003403180c90556221c505867b07360e540b585a905ca14c40cb849b07de4f2476040c980c60334351814f1d81031602f81890746001442c885d1102282c33d942311120e5412c816b025204bc15581b3060614c406280c904fe0a041f38625103e11e449986c883bf1b7c0318c1f1dae053c0668a4505561164445828b032d071e3ce87fb0de21bd42868347065221849134119828a018c08c81611cc2017c0318251038d018603180608233017c128811903ab018c0e3c19f1615046602f8251049e00140a28369002e015c0cd80c78e1600340318dab126a2ecc3ce85d90faa35240ab86df023214b46e8814f1b8e07ec6e1946f0b2e1444991937919de0644063414f970a075c36c850b029e10420a2c0630b3a0514011406582ae0b741bf96190696019411181ce828b018c6ea805f04a206241d181d502c2051477a85b302ab360c16b92b2828b018c0ea816100be375412881c7001a005c7208157032a14b477381450bb21e743ea93991c921b7c01781df05ba0dfc6b488e31d72070c09281910a0e0784925924508ae22a4392871b02aa152c76641e180c6005c720819511c60dfc6ea805f04a2071c0c483a3001a217445883ff072a16a417281971dba056cb7941df84a20014031922706fe34bcb2087fe83ab018c6ea805f04a2071c0ca8145002e39040c483a303aa217445883ff1b0616a43e78ef528324ea436f8edd032f03340cb82ab0a9e222c47684a283ab018c6ea8883111207541e78d490bca1b7c0398edc83ab07541bf82d924fd075600280631a5e06fc14086c503aa59043f291891e9e13ea0ead42b291e2e3c8c441c780c60df46ea419580c64c720a2c06300be0e8c00b8e41000a0d9c61483651a5e05140ab8351263a5864471855b2afa) (ReplayFast.packedGroup 6 0xd448a68743003d0a261a8813e85032264236847908ee46b41d381b484ff07ec011425d86d60d941aa836d08ba2f545538ea683f70bf4185842f06a2072419c827d247a4af40ecc6b70fc21c1a03dc01f270a018c0d3800d09361b6469087430e721d043f08023087201ec0e480b316be4d646a68a2b1236073c128836506da39420e4c3ed03f501ee2a68523123607b43cf94510ada072200fc1a70fc2018c21c8899001a007c317819100f616cc2ec885305461acc249407b8c5e003410982ad0d66174427c84930f8e2c6432896cd0881007e0d3801f25421eb43d482fd23d1007e0ed81a700c616cc01181e50132073c128801f1ca1014e3a081a725420f7c03193850e863a8c2ef81b480a31e542cc8157001a001c028805300f61824398932f067e0fec0ec8f5c84b33d3c7c782fd1f2d093e29c8a58845f3e347ca82fd1e9908868999257061e462210fc58d209a4d9441f421b83b62d143e1420f867613b2106c005002e0da461f42098a8a1ca43b79340840f0e1c34b838a83f741ac180907a80bb01740bb839083eb12548f5870b1ffe009c21a81f523ba5a2427b936483eb11d41f941f1845e01720f7d5532aca257a0f5c5030bea0f3a0eec1dd1591078639a8606829f0f2418f814e81070f3c0a78037810610f418e803682a30bb40a8913f060a45220a8c3031471053e0a8814e83bf465489e830f24e5077600b8ae683ab001450181d480cf155403341d59f263d7c1828fc4838f14542a3810c836f3fd47f2830f2051068e5018438833f06a42c1419b82760de45978556832f1d6cb6b41958bae12a2022c0450941061e0c3912123c60c348de4187830e45bc185915a830f0c2418792ce830b168428c4179802e56b20a5c187236e052c960416b8b420f340aad2f123aa0c14958415182a2474c18391aa82a30c3c18192ae829f453c88f830522d1053697891d5061e45aa0a2c14523c646bc1839120828b051495a830322dd052e187915682934b948e5830525550516182830f22a1050669384db08a504c60318c3b002e344a097c0630876005c09781611982131c66a412f80c604bc07c84c9197d04be26f84cd197504668ef939881f3018c66980171d2103be0318cc9002e3a1a064c06315be005c598407fac5624ec65781a11d3101d60318075002e032203ac07f01de06a403a40ef99c21b1c66440eda31e44dc181923881c3018c01e40c981921b1c066c161033a1302064ce591d0d01fe65586c7196501d65b886c716f101ce5ba81a919b10196030918f04fa4252030c27304ea41d202fd24525a609d4861405b8046005c031801f0fc6016c47c806500be018416f82c080c3005c01187d500b6017c031806511f2007c3f185d905820b740308415002e08cc41094c104460324b66847d160d018601188f90faa50643f185d9002e53b435d85250a0e238c20a8b070466030a02fc2b3059631ba02dc01f0fc6008c3ea85d9002e00140318be300c201cc032805b29da01d4064838b00fe017c165816117aa328c66d8443024a0a22064cf9f0e0e030a03fc3890466392420a405fa5323e24383805e80eb10dc95c81b680cb01945a0405b803e01cc03f807500b501fe3bd8017000a018c03a838b0766323c0d48b6880eb1f5400684810a5901ce0028017003e2f8c3f18023001a018c03a819500e6019401e813d140a1dd40c98389031a063c2f48527057d01d600b8063194206ac569405f84ba48ca02ad4c10325007e064805500fe28d41c5805f0faa1f9401185d9002e00140a8885300ea5b6c00f85c12892081c12883c918be12c463840758716005c002806300ea069a064c05500fe0e2c3ea87e5002e0014031839d086e1feca03950500ca54ac0d3401f8faa17640069343109218ec00f86b3097626a203fc02300aa017c20b8073000a005c03087d50fca17643d783c90ff6501ca8285610f3654ac5db86b10a0e1c0c5d28173095e487a039c005002e018c0ca806500fe15fc0d58ae115a224ec165807280ff018c00b8065000a338466c8c8f059615e4039c76b073e1d1a032c81300e501861a983691925017e02a8023002e0014031805b082e322c6508ca3194a327c2d282cb0afe1dac077874680b7005c031814d194101563ea87e50d8a008c00b800500c6506407886df00aa32846518ca50b4a0b2c1b483e30356230456989410e5e14d439584cd1932197c64e847b029901563ea87e528321b7c01180f10d8a005c002806300b631b4638809918de0da4165960b0356230456689410e5e14d439584cd18ca197c634847b00a9016e3ea80230f3a1fec47c94190fca176400b800504a20acc02d8b0700be0b740308065065201fc8ca80c7a47e0c14939407f802e018c03ac52b0b3a06a4039c81119c1019601780052492073c8c3833d06760c3c89881912dae1c6404294dc80c307e49a1823516125b6c11982232486086c92291312492402c4c391f880bf00149189227065248941838305225a5b6c8c1405b91f2005c031841700b6017c91988151022338a02fc7d50f3a1fec3f2800505be0b741bf808728de01940cc81c30775016e00b800500c6058466d8ce710261dac93940178346008c031807302c20b2c0cd805b002e018402f818907462ecc1288075185602fca3a8e490dbe031c60b86a300fd031e3ea94750046)) (q (ReplayFast.packedGroup 6 0x187c002876103122e3c0e9939122ba0b442fc8007006a02e44648319103a40ec0f9920e831310cc00283e7036207e4111920f0c8e060433b876b0eca0fd4464881d0bee09544634181886624a449688cb106e21040598b9882ff05fc21b8cb5076a38c20bfc4371ca105960b283ad1fa504f612182bc812708f441387ca80a32adc00b8aac802300140288011012604f40c480170ca62c6a09ec01115a2008c049800505ce0edc02888ad12d2282c1ca82511599004600880939642005c56940118126018c008803c8127024c49d80c9000a04f459a821915a904f60648093127615d4002813d2c4a083209ec01715c5024e06480050aa2024c56a8ae3035207640118aad0586163409e817f03b9024e0648051002e2cd42bf9403033a25ac55b890f082e161c678405180a2203406440518fce018c3438b5f161e03842cc829d02ae2a9c9cf838307ae14dc3b09333004619f40c08ae71a4a024c09381bf00a207ca14ecb1b15aa1f9c0318b5f01c22c3c4c1868709e22b9c1aa88fd16410a3e5418aaf00f507de07b80a3056e07da0a3c147131a0a74147826d24f60bfc942428f828e0a3c86342a587b60f94138826b1e2d0a863899250853754b40128d70851f051c20182ff21710a2e287828b23ea1eb48f4428b8f561ea48f54001a3523d1c0004289a4aa433c13891d085030de42cc807884cb268ca0f425d88662104016903684af2ef4a738856846b08d487190c30f52439211ac4bf0f4e217a05cd39103a6002c05c40f38f2603ca10cc80504ad0836403840c840f00342ff41f7805a138a0ecc3a503ed010636880408373014c4d6409d837202720e4c32f293506ee3ea9317128a15043c887c327120ca41508206810b0b8404241b58f2e1f6a020c77f008106b6100900282bb1a6411a9343089d02de05b837082b344d4136905c81d32f541ab845c804b1f8c074802506a252fc004800529822084130838e823744f417f923e81d303a408d412b9c66005c64a411b8d8a009400294c10c7e20841d740e9a97e002413040a5a1760bfc831406d918e21d445c8873106e191c024861f0866244c33a96d300d901d646583f480ab426c13790e88087156c216402580aa1f8c01280a50246170c2db85bd04b6010c7fd953729da1d242ea82270476156cb668bc5079a168485e404380860094a5f803b04b6018c485803d047601d203dca831d31010e01280a5140a096ca768ffb121608eca5f803b0c7e1e143ab837f008601d63a884ff2b6a0432021c063178a0f342d080431ade2d7a012c0a50b86096c031863f004a2814a7687851ff61d5c485837f00ea26a42d940758b8626a4021c3cd0b42434a012d4bf014a00ec0318025121606b409540258246096c112838b004a17542ae8b97297e530401284010b82010c12d85c30076018c01e810d2a261454255896c804b52fc2e0804307160c6412d823b044a048c01d80252686018ca6094ed1ff600f4073807505a60d240d9811b00f603a47ed90d5210e43840ac90e881d309b4915926724de47ec0ac900e80f7096c0fc94bf00764d0c03d901b251a481494780492756187c21980ae814b52fc2e0804300160024003825b01d20294112838507021eec3df815d036a0f249fc85a100ea4a220aec0630e921d442db85bd02ba00f42b881950a7a10720dad4bf007600949a183c927f216846b7807525da40cc97092e72432056639384e2814b52fc00480a48257043401e40e98f7a0296130890a813b192c0ac407ba686428c8548625297e00ec7e794c120aa009412d81f9000a42b403d823b044a429c83f84330e3601243098929125a232c41b881a80f7530482a8005213e0bfc410909c80a708e42f5401f86a222640c8812b00020c0413f8351001a073c09f801f04ca01ec02985ab0bda1e642914095894a11aa00fc351039e007c1324053839e04fc9c282648003027413f80230002014c05280e906a2226401c81b50b2a162ca5d93e5012a0b6400f8261229906d613f800100a60294074810706a206d47f881bb0882090c4d741bb814a0d4443e41b586a206ec1b3836506a62d840da8b6883770d445b6835706d6323461b81b58486258a074c107010e03a48d585031fe206d41ea8c36836b0d941aa8c8c81d30d4412f8b18814b0d4413f800100a6042c0da91b500c6226405280b7011203a41b2836d1d4639fc26f84c709a6097474a86d71d1503a668d820d0f5235d205bc54d06ed02961a8827f0002014c08581b50392008c8da82d90486007c8d891b3229a1eac38e84770d82123c768405380a6018c01e800d05be13a416d405384fe46d402980632635014e3d491b6800309fc1a88001036a014c7f991b500c60d440d3810302d21ea42ef8ac11bbe2d5a029c09d0002008c13f8351021e06b48a68053003d02761a88023085e06ec0ec813e800309fc7f9802306a2226421780a521ea07240748191000228cc0868485043100061a88899032210bc01180a504fe3fcc0008743229a50ac241400186a222640b490f5039203a404e8027236a007c8d9824d054e20d441e80b708da0a043638479236211748d687ab02763acc2128000849b07e416e421985123fcc1a880d91466086435b824d0dba5b64162424d8e7e09340ed92a115dd02960118289014a0d4444c842f0d821afc28342898512) (q (ReplayFast.packedGroup 6 0x1e54232815280f30e145a8904080df0e1409e806f266638bc9aa8023004a01e2037c13d001a0e141408135032216640378d070f8e024c348823100461f8c2a981c1013a049c165406f810e0afc1c2800d000a018c3c787950f220bdc01184f100de06e415a826901b104f600683850502064415f859904ee090c09e81db04d31df41344277801a0e1414082bf0b3238bc211935509aa0a34234841884d3159c2b0800d0ba213541344079870a166403c833484a716846b7801082db0b3458492bb0681035606a93f9112e168206ad3f9002235bc0118599001a00140dc86a7059e236435b87e328920064553819305e605b40b986370336076c13b860081a7034c81792dd08664b8a069c0d3205a10d496f40d388620e5a001c0d300060352102c261040a098a0c0c025000a094c3b68025000a242c0c0894a838f003403181c702290c5673c812d17d50ae615c807285d70e049ce404d822a013408942b9aade3a62027c04f05710b4e03182d2857335f443682b90dd900d630f803485cb00bc20f8f2481cb0b6401e40598052157c02c85c5014e0392080c10107890a5682b905320b60a5482842d1a1de43d418390f88553157c294860e80a30aa41b3805083030c341724031929600141688181006228b2168c94b05d609d413782d085d7252418383b083cf079c1ad42d1a13a42ac183905483ef07dc4c6827505a10a1614282eb229a0c1c14141d980ae1dac65781d9193d0bee1e4831f081d09ee1198b8e83b3076466f41e7877e017c0f3830104f61842072c0e5095a17c2176c06305c10bae0de914d060a0a12051c29701450ba600b80571b7d09661bf803c83c7078c12c92bd060645ca12cc30f060a454a0f1d1ed22460c1c8d94075886600d45cc876b00ea20d2016c02d086606d602481e3207501ce0398cae82f304c40bc95a9186d066e2ec958b079a096204ed399036a02720bac00d1afa05d40cd42e78b022fca127c5a1079a093a16bc13b09190a1614282d704e209f493642e592921844018894285c305ec01e42d397e6005c5bb42c98c661d2a13cd6ff0b1d07461e78037081d04161e78037059d0406082810103a1068e0d1800484ef0014302864d2dae10e2090c33d024101a6013806884ab05ec291425385a207dc13d825514a908ee13b882883ef08ec20141e9879a16845d241b39af62fb20a1c03f03d2032c3e181770285015625c81f700aa06cca9990ea83ef0abc13d826d24de0014012931103ee00fc4db825283ef09ec9a192fb055e0094988800504da49bc9b793910bfa18d4579930b257e0c0496c8053044a41240fb9220836712e4157805521d21c443558005004a4d0c87690d70c460f9c16481f904f24dbc2fe863515e6439485d864503660c043aa90c90ce617dc11c876b11920fd47ee4279800a00fc13c42c9800a4e445c78279936e183213bc2772d8a1424519827b05fe58f213bc27704f2431417e82c880030c2c180800084ab095418682ff24f509568a48301227d079e485835b03ce09bc4be83b0847708ec85c82ff218d08ee1868307215d060694b9147060e49e2094c319207500c6002826d04f600c205cc01b02a228bc1828307078502be12a821a80db2414169827d025100d62198647030219da018d26d006a44e442a85fd268649743148b8f0cc6499c01880af06025b5c91d4031a68649740298031201d00d69a1925d0c520c3418392472476014c807803126fe02e49338319065600d48fd88c90c8e082c40e957e806300c40fc823b044a08cc93391fb245e10cc323806d03020adc33a42d7a13209cc87342d3a0e643641399092835311740b080cd035232ca166c025004508362b1820c859716841e682ce8433043407580118022005c10c426b805e353c135826d1e19011e16d81bf008d0afe2cc82be858719842ca81db0f8e1a3c3c785a2857f0e1433342b5859a0b2c00841ad835a0ad215ec3eb24e50aa656a8b1b05522cd4590802322aa094458242a9a79a004212ec1bf055107fe69081ff16bd0806872907d0402422210bc99d20964bf412e930e83ff131426d87f51dba201c76f414196be136c26b81411d72201c75d41ad835a485c0ff9030835b085c0d642b5a39a45f41058ff68567191426784e10ce21bba158c2b106ca0da41a98d028563115468b835919fd01868c7806123cd0aae8f180ff20f50aa68f5918104163ffa153c7c31756076a14ecb8f2921095630682752622094e95f830722e9086e91f913d060e49ca008c011166d08660088ae4841b3d341a785a083bb00342e88383043506c64068cea835f47cc938827121d5068659b81899d4a068465b4129a31a09d4839405f880e017c4858129257629d2094c0af0312242c2038129035e09d48fc822303a617e4366877921fd06be841822303a634449c84129815e062401683e70c36101c0d7864700920e34094903b063206c484786ad04a6001442481dd215d06c60578189041610cc0c086130e36030a0c4c407031209d49a192428313101c9a190be825321d445c8871119610cc42086c70c2502be4858407248e43140d8809f000a4aec9a18a75259610cc01383e70c3e062496b825b298207e4111915d241e01241068871015e232c09483f4841b012432381b12076231c18c825510f64a8c0eec2e905d650120c4d3432596) (ReplayFast.packedGroup 6 0x5ec182844506f602a41bf81d905b505ee00287690ed61d8420b82af0006006483e91951ffe024404f893b01f6015c8f28caf03b21d0c02d40f7890e20ba072c0e50721034607b80d081ab08cc06a416d8416095a0a1c27b00a9005600c80c32192492cb6d801481ab00640b6800481a34d0c00c802304ea497c584926b12fe234441c843303f2088c5cc91fe8027000c00c901304ea4122001c19f0006004c864800520fa0c2c18482fd21da418c36790ba8027004c001800501aa034401d823d02f6209c2fe860d035e050c1c841af824e40f4466414381aa0344413808881a3000c00990630032001483e830f21da008c063c7e30829013e00c80d0802705cc00980d50721004e0018f2b018e05cc00280d5070e1e54027964b20fa08f41fc80130285013e3ca81730c7a00e419694a90b16013a06ac019047e08e406840c78032209c063823f01a30dd401140c78c7a1efc0018f2b03e205cc3de8827040205e2001c003004502b600c82bc8007067c00c84150fc6067c00c837500060b6c115823f082a034439c81af0e861c2c05683e900c64e14063827107d61abc8c0828b23ca187414c8b0d05663752068c19f00320dd400182de815b000c0cf801900460dd412182da8007008c001819f00320dd40de841480971d0416e40038376039c0cf801900c6012c011837504e210541f48107021643ec8f287e3015a06bc38a829f176a125c49c88450006005c02b80cd003a3a9a056c10721f6042c28e9181049a02b2067c387003a0e22056c2970c8e039c06780ad23aa0354174404b804606ec04f80e7033e00641ba8271082a0fa4083810b05b21ce487d91e5035e0a7c5da84971272211406880030096005c8c08db700e23cd20ddc1bb033e0064937802306ea071c3f180c78032465400280c724e6077c08f830b249618ac80681c90195071e00c81bb24de067c0118375037b1d0412182dc8377067c00c86c50357105401141a5800a4c3c1869170812f007404b8126833f4aec01d802303375ad402a4185800a4bf4186916c83070014831830d219105ee11c959e80ab006402a82c082db086c306826d0bb505ae0d281ab0e8a30a20aac0631a421f8c2c28005037a3b4cb6f807a8033006401141538f2a1a2a0a8c94f0e4e1c32055c0050d720ca40a540a9ac1234343fd409d9e163c341818f18803307941a685fb013a1f7ca9986c104c202a405584fb0b8a51cc00c40ab90b625b42b2401984c20064131860b05f21f7ca99800512da00dc7a68f3b06063e3204ec7df2a660984724896d006e15940558f1b013a3d3209ec00507920c7c5d2837b0cfd049e00e82a6820b0ac46f08cf706c237ea07ac3810cce0a3206fc2371dd9036672782511b7901d630e807481ab007416e8023001a0014031825f069a03640ed80d50f8e099c3428691046e090c50184d50d721f940c885172dae537415d808528e606bc06f80f5033e080a07ac00523ca0ff496840df979a058206ccd3305b9035600281db046e069a062d3912c82002c76440af8b162e8a050c3d901425c34404819d17f1028623f8cb080df00dc0d6401d80de186400e4093879a094a048d07d01ee3ffa02cd05120ca0c0c840402185ba1cf402c401d80de00743dd83830042003404889450796024ca5e87e3004616842078565014208141068f1b013b09f47d2409380de00741c1800d012225141e58351004200142d0802304b6061404981bf1e9e3d340504093800a04c40498017101a3102049cd1919fe341447e8c36812301bc3be802103a6008401182dd0121007600e80930b322e0c037802105ae5abc0068005013a093c0cd85a1079a0de4117802301571f8c3ef840f0156141a050c0a10fc6074204ec09303d60e82049c09300de0084412933306460274057802305b61f8c16540af80de0084204816c813b024c99993cc8127008c03780211a760b6c048c06f0fc6070406f810480b30164087408d800a0f2418f815480df0084044806e810f0014a968b8f015d01be010808705ba008c0468087154e1664006806f01261f84048879128ea1f0caaf941f0e3e192c2d182ad29b20212048c021011a021c553800500c602443a785a1079a06fc163919a812700143f287d70faa0bd404881e30e460542037caa700de1f943ea82ca80df154c156813b026a0644037817302de105c0438599001a001403181e504d628bc152801b060a024c359849d092620bcaaf862f1a561e4406e8091038e0ad428d84e52339023655393cd0119024e03780210b3217e4301864d03b9023655383cd0b4200140b58553029902269c8952d0fda247a043c023001a16640dd8021154e168404386d903ae023c16d82ca810f00342cc81bb154e0f342d084170046021c5c880f510de166490d8aa70042003404482ad0b561344249829d0c850226a6c85530325021e0068599037600841e682db01a901e67f380c5228501be0118b190f1e2a9c01081db27a241c4204800d000a01bc16d80d909a20b12037d3550b32060c0ed8021154e2c643c793d10812001483881a70f26084c9c48089040e16841e681e901222134478840f000209fc387953323e100861c2806f004201bc1c2817b070a01bc03c85690bdd01e60378079004606e4037800d011a0afc1c28005051a1f8c3ef87770476166417a82f90a92)))) (q (q (ReplayFast.packedGroup 6 0x7c16e80470b3a1ddc01a8ff9002900d63bb80010032074417d81910d9e00d2023c003000a0dbc40782d2806b1f7ca0c801900021bfc00680631ae61df409c84f5025e01b428a84910b721aeca0581ed01e9007e00c86ff000a1f94a48801f0fae5b5a019c0630032000401e8407001a0b640e880b7128a091200ac001003200141238283080e0bfc8a64001801a000443086d90fc64e143a18741002a000c03182d916be34840598005046a0c5c0ff84db02820d0c001806302d63a8a000c7e3000600340028063006a00cc2d985d9008e501c32c86b10f2e1e7425d82f50c5e07ec000828b02fe474a023c7e30346000c03180330b66176402d87e1002a006400282df007e073c090820f009209240e180470f2e1e7417a4047808e1fe2024c00d09fa020403b8ff90b8a12cc23194dc808f1ac42ec808b04920a8c354843f0ea61c0a019c0150fc6076c3428243003a00d43f080030032001403181a3008e0b7c9fc938928ea156435886a90e060214279845f0322061c25a85df00660f7c16980b11c99011e3f181a3002a076c34d822d000a00d4109801d003e1f84001801900c6347c16f83cf006e23bca6c837b05e60bd471182210016537404d825110762bfc0c340358006018c01a85b3002a1f8c0ed822d0fc20bc44b688ef027900d63f087e3002a000c00c800d000a176401a801d03b60b7ca3a824305461c7c35886a90e0613cc22f8507036e061c2ef82d302c605944e18271223900d602d85d90fc21f8c00c800d000a011c36d86d309761fe4024803f005e49241879131006a141c22f8aea8093016c00c8048808f016c3f18019008e01268c3803f80c6000c01f8098808f53740318003013200d401fc25101b239444078e4c806b00640029249039e0c3cb6b9130802b005416e402d83b600341fb82c30d51005600688610e861d0416d8005002a011c0df836506da0dac013802d01c602da016c00300c6007408281570fc61b5436c8cef1a42087c69a82091d3a134c1f891d6804f018c751801d17e50056001806301c6246a009c0030032018c833906f20e601ac83c4003803200540018027002643b408b80228027006401381ab004e00b40098022805b008c0168027000601540688b8e805b009c00180152622530401380190355009e001801500465b6c3f180ac8007008c00a8003004e00640638015000602b4013c019004e2ba4119863f00ad009e00c8025253649cc13690ec8007005400c802d004600fc013927321da000c136929a804f006400287e31042029401a82750235000e5849343000600148bb904b21da4c3c97e82ff004e059c10e84332582212406283190446488c02481b50166085a01fc0230032001406386b8806b0c44002402d8046006400a92db0fc6030a00ac005005a008c0438015006a00fc1868621250d00fe043914b04da060a01ac0050d3a021c01a803f061a45d413a8182807f2c2400c805e806b001434e8b0926861d84001952d030607e41118035205648448b092cd2c6e4b5418383f5254e2324424881d025100d63b08003000a0c340c281a51fd644ac3d58034802b008c0168761000600640028191002a0c2c180803f03aa105421581a7009e3ffc83e80910fc23fe41bd81690c0a0c6404682db0136043c36681fd230201240348833103a40ec02583e881371d0c57e94dc811b00b40118087000a00541858301007e41f404f80031ffe1d840b481a7032e0dec215819103aa006420a86b30122013c046833b0cb200dc8ea408d83f23ffc01391810492012404d806908da02ea01fc003007e5b6c5c789270336408495f80d12175021e00c800524960c341858301227a4654493923e80e708a419580ce80af0314043402d805a015cb6d81430045015e011802d0ec200649a1854300ae03540434057805a00140318849018a0dfc1c0803d0b3a1dac02b8072805b1d84002802d011a033c05a80ab27f200dc0a640b5805a1d8404680cf0f2a008c00e81d5000600640028191082a1b9c1ba87e10d6602d4b6b832b065a18140bc81bf04ba41f48ca8fff0e82026c04f82c915fa164c20591e4816b006401186e703221d840ea841528660dd405a80e7005a0074001800d000a1114182907d01821b5402086d90e821d0ca5d950107d24adc30e81f481830064011837505ba02361c080c106f60232060c0050316052a05ac02d01470074070402d80461d8400c8005082a1f84051838b005a052c0558ff90eb605343fd8036805b00641ba80a3072209041f4822903f20e2c18c84150fc21b9c3b081d50006018c0c880b5005a5b5c08f8d0d015200f407382d9006e53740d49035243a121c33488df036900b60c880190dce10543b081d50006001422280db060a41f47ff8091004e00b40da91dd084a388205ac0c10147006420a87e106ea1b9c3b081d500060014031841702f6067c0c8813b02ee1acc07b85930c5202d4222830520fa46547ff8091013e03ec8f2874315fa026c1f4851b021243ec051813301b502d600c8375082a000c002837b016a5b5a0cfc01906ea105400180050296064ca6c8ff9016b0cac1bf8605016a097468d417b8ec2105c00c8375055e10543f0800500c61dac0bd814b0326063403f80a903b105ee3b0841700320dd415784150fc21b9c0ea8005032204d409d80f70b26) (ReplayFast.packedGroup 6 0x202403180cc8093005c001806319b2203466f4045802e000c03181b119c500d60018005061e14bc2ef91d6806700340c9818d09fa063c26183908057006400280b9001e00ac016c0370d4d00ae007800106520f3200fc019003e006c011401f803e000411f810b05b5007e00f80230002006400d823f019e0b6c1948107001e000c0028063004206fc8f191d31a1643e2010c00300c6246c00e8178803f000c00c800d000a018c015802d028a007c2ef80c900460a1400d8021020e47c41688717092e058407c807110fe15ac2f6402d801e00040018019000a018c011828500360b8c3a1823f0216025c2d9402b800a000400c8023050a006c39c8027847e0b72010c019000a00cc1818292803f051415580ff21720c0c830400f8046006401581c10002003c00f80210f3a15bc2ad80448043000401680210faa196416e82410032007c0158035000a003c001805b009200fc076823f229a009c17d91911fde013438d816308b9012600c914d0506009e00c80050606009c13e8273009d00b6015804880430084015802d003e1042010c65900021f5401587e501ae00b400f8003003201b48a68021009e01548c884770bbe03ba02ac019000a0c0c13e9138809f006400290670606414a010c0010faa003c00f802b27421fe437a802d0fca196406b8bc51a6e013c00c81c10e76453403685d9000a018c01080590422019413980e500320704000815f06fe0b6c0b8816d1f9900860158019013e09c413a8061003200ac0e087d50fca008400f800f0002018c02a82d904b101561c882db01ce5a4c5a4877123b5013e00c8005005e0b9413a809c808b033c5ca838a805b1f543fc802b00321cf40e0402b8faa0034016802b09de5b82015c063001e016c01680210faa007c0008019001a00ac02786590ff201541bf8333007e00bc02b941f0cae18e40ca84a50956166c273807d0892011202bc019001e018c02d8055007e00bc3f18001003e00b4015804f0cb20ca4429833306fe1f543fc80210bb20034002849d0172195416f85710a0a166a02ac001001e007c0168bc5009f003403187970f3a1e6c24e838b009e2edc28f404f8f3a15bcb17402d8fc6007c002802d0f2e1e7417a814e805b1f543fc80010cb200540168063001e000c02d87e3003e00640068005005600fc5e2837f0652214c0a284eb0c5e03b4392968a802b1f8c3ea800d268a126c1948014805b00b45e2804d801e016c000837f005500b6031800f0006016c3ea87f90cb21f8c00f8001003200141c58329144a00fc0a282a301da1c940d440218faa007c0078001001a001401088eb0fca20fc2a1838b2d7e156c2c494190cb20ca4429850d09d6507c09784890289008600f800f000200842ad856f0f3a033c1c58b950fc60122010c7e30032070400687830ef61f543fc8bb90002196406b800105ba090400c801f000a003c031800300b600fc07686590bb200341e4837f0666064c0c7818d0352167410a8b5a803f003c000800d0faa007c09a80a900421f8c24d805b00560dfc0164033a47a09c485c402d801e0064002803f01e20f2491b9257060a4622015c00f0006006400280631a3a06fc04c82dd007e53aa010c001003e05dc0b9816f0faa06442ec8019038200ac16d80cf0f3a0084a0c402b803e000400c837f05f5007e3ea800f0002000c00c806307160e4418c8d3703f2007c0e0803d201a090407382d90352167402d803f00661c6c01691910056403a016c00300321c6c334900f036a47ea00fc001001e0e2c3ce865906520e440fc87d51a6e506418c80030032003400280630fc6126c429805b013200fc07081a90b3a039c58982b7298e403400f919324d247f480881c50cd206d200fc003003200143d3918f060a48e2007c0230032007c007800104d606443ea804f003a00b405f94bb28e600742ec8063007a015415d8afd009901562e2943b012a044a027c01f009300640e0403581ae1f92007c019003e070400093f90faa00b401a804906520bd450194d90c0a003a024c0230fc6007c00c80b9000900d600093f900461f5401687e3003e006400294dd11d202e2016c7e328e61ac49fc85d9001a2e7c9a2849b29b6343200fc01f001a251400f87d517ba51ca00fc01f05b9009e89c827120bd007e9fc8d33000100562ec800d05ea0bcc2fe86050c161d7429f94da801f0214a3940018046006400081c10fc6006400082a504d617741c981c100060014031813f00360c343d4830b0fc20f4c28396d7032e115c1ef8015001e007c2d98ea30db2177c74585ad0a2239fc2a5807b082e167200fc5fd0a0e1ad40c8801d0396076ca5d8175022a1cfc57e86dc801f00640008005027e0f4c0cb96d706f607043f082a504d6506432c820f003e00740e5802d297605d4007401f80320004002813f07a6065c32c820f002a177400183df2dae17f400d830b0f52018c7288dbf0b3a55045f38d16802b006400085dd0006006c3d48063007a007498d4001803200042038015003e00640af81d11a921cf439d806d0006006403183df0bbe009c7268dbb0f5a0944019c06524cd007e00a801d0032000437f8003001a018c2d987d500b61f9400f879d28320b7c16e803f2c3251e401781910d9e141c0ad81ed2de6502a00fc00100320bea00ac0630032000420380330352)) (q (ReplayFast.packedGroup 6 0x3aac3fb8cb50042004400080050332009c1a888fd1c6100ae014801700c6000400896db001e000cb5a803b2a5a001440287f7196e08640c48363017a2d7c17388a111c604aa014c0170022018c7518ea50db2000400180050fee32c43e88ced1c5a009c173836f02a9009e000952d06fe066200bc003008a204c00b80630006201c672401f81ce004400096b5007654b4b6d800f00c60bb401e837f0125006e000802326865b6c007801902b24512008c023001e000400882ef0ea2006c031803d09fe00943a487e5292221bc3ea88550bf21c2200dc00f0002009400882ef0e92014c9a1801d2a52006c58a810d052216d43f29491011216ec3ea87d705aa0dfc225401b801e00040128019000a018c03f931b0ed62524308826d04de116a008c00f0002009400c80050022198c49381e68023003c0c08000801f004400780011612000c031801b003e54b43f182d903b616ca00dc00100222c245748233003617e431f9391018a02240038391079e07cc0218126803f00040118011001e2c240018019000a018c00f87df03b616cc16c8b8f018a07da00fc001004600440078b092686000c00c800500c659043f2822305b25304a5f85b305ae017caed83cf006e004c0a9916522ce1c6c0744011801e00040118b0900321f54b20822304660b6400f87e5297e208416b805f004e4fe400893f2804f018c02d80fd008e379a00fc00f0002008c3ea964105b208cc584934300320014b6d96b50c761f8c00581db00b600fc4c6960905f21fe408c86050ea628a200dc0010466033a007c00d05be003c4308001001e1f5416d82332576018c3f294c105c10046b6683c8801f000401182db04460b7c00787390e86057400887e301bd0046001801900c62d7c49a86d91a4202cc0a0908521b60a64849400f8002008c584800f05b608cc001806301be2d7c9a187e528a6348405982352635003e00080232982006458482db0466017c11192bb001e09540008821079e0d12007c00110420b6c119822305be003cb668536801f00040118b0926864aec16d82331cca558c00e88212982006402f8223000a0f2c028800f002202cc14381b280230004584934325760064002829505fe0c5485a90b308663f42007c003000a018c1a9836706ba20345ec4001801e006401181d10002004400780050fc6020a000c02b031a0044007800100060064031812329b23434195802d0046524400d85b3003a167c0098027003d006e014801b001e0b643a0806f009d00b6015818d000234340078019005a008a014c0a3005100ae0088192805300a40318003001e16cc36c8023003200cc2078063263600ac0014029801e0f3c014402b87b21fdc0d08805077a32c2014c063001e00a40118019000a00dc98d807f0ed6074401180630006003c5af8d2101661f8c868402180420152014c0e10046004400d800f00320c4c20b81370b1a1f8c997817d26f610143ee85a1081d0086001800500c62a0c09682e7101a204c618401f803e44ca009c00300c616cc00e800500aa004c497812d08b9007e88f827120b5004e00180630b6600740028055125e2054404812d17f100460c8802b0046006c00780030032018c3f08013002216cc00e821904d60a9401e85c5022a029c57e84a72a010046009802b0fc21f8c011801b001e006400286d9043209ac15285c5014e5404253811502020042009c02b0fc6008c00780010006001400f80290db21d0c39c8033006e00d403982290292033c01085df066e06fc07780131e9e11d402e8b9d2d12472201ac00f005200ac3a18739006600dc3a086d90da21b543f180230036000400681ad006a007402085d10dd203ccb4485ed01a60dec1c08b89144e04c201ac01b001e000c0318d2112360b645af80b31faa040c8654033801e0f3a014c00f079e00ac3f1800f0052007c3f08033006a099415d8704806b003c00180630b66007401180010032001416e8d1f006e0e04144837b240e06a414c82a0806704cc0004029839a0002013c0a10351007e015801b001e0004001800d00c6009c2d981cd003d009e2d8855f0ac2158c2aa86d50da21d0c39c8741055208a416d8029021d007e2b080668037003c01183cf003e000400d900d0032003c016401b8002007c31e800f00320644011801b00561f8c01982a50d66009c1c085a1079a1a9a013c63d02e6033c01387952abe1f0c0f786950db900ce01587e3003e00040b9823f019e1e54013804b0f85009e01c80ae803700ac000801f02e600cc6be82ad0c56047401181910c7a006400680050fc61f8436c849d0576009c152801b145e2bf420d8305025e16b2019c023003e0644000863d003200343c095630efe00ac36987e10082174424380cb039a0a92015c02b0045007e00f80230fc600ae007801903a1007e019802b003e0014031931b0ed600f4475807e8067028c015c023000200cc000802b047e042c0078003000a00742cf83cf009e06fc0268055006a005c024880d025a2df202ac00500c60b4c09680491d31013e0078020809b003c00180632242447c2ef83d917a500d600e859f0056000411f804f0216000c002803516da30dc09681bf0bbe448201ac01f003a003c2cf802b000208fc027948f0fca042c0ce8bf91ad6205c026808f0ede0f3c01a911e809f018c15c404d8006) (q (ReplayFast.packedGroup 4 0x9400287e50fae1f6400584f926fd002e0058125000e018c0018009001e00040118025000a1f943eb85b30032076c01889670189002e00380630006002400780010046009400287e50b6606e49a1801d0016198c50d9453007a03740d4827902a1002e002800f004600644a54005801e00040318009000e000c01180250b664d0caf781b9000a5b6ca9681f900160bbc11283810b42004c1e6916920b645947f39163225201e403a400b800e018c004800300460004b5a800b2db6001400c800f004a051c2d981db044e21249aa83cf2dd5002601187d5001e000401287e500020024a03952b0cb1002601185d9000e1f8c3ea80012d6a002c00480a910a654b411282ef26865b6c2a1803b0c76003c0018019001a018c1e482eb0f3a50641bf833300b600fca0f84eb005e168cada86550ae2166c08880eb0d110026000802326865b6c00387e32d6a00ec005863b001e006400281472c124e64a0f82f915d61d4c1764007801e000400680112d6a18eca96803b0da2001c24d85cf03c24c4c00a824a800f0044368800100465ad401d8009000e003c012952d0c76003400b829b0d2e2e1c2e88225109217b40798a1d0431005e00886d900c6000c690800100464d0cb6d800f004a150c1478017005254b400f8b5f299234d41f8801b0056) (ReplayFast.packedGroup 0 0xc600340018001001e001c00485b30046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35632 : (runProg 6 (evenMask 217) (s35632,get4 s35632 0) p35632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h70 h78 h79 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z6794,(R u1 Z3 1)⟩,⟨Z993,Z4296,Z7504,Z993⟩,⟨Z1772,Z5024,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z5622 u90 90),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3528,(R Z6948 u70 70),Z179⟩,⟨(R Z1117 u30 30),Z4608,Z7647,(R Z1117 u30 30)⟩,⟨Z1967,(R (R Z5241 u79 79) u90 90),Z1967,Z1967⟩,⟨Z2661,(R Z5760 u96 96),Z2661,Z2661⟩⟩,⟨⟨(R u16 Z370 16),Z3716,Z7099,(R u16 Z370 16)⟩,⟨Z1311,(R Z4812 u86 86),Z7835,Z1311⟩,⟨Z2086,Z5358,Z2086,Z2086⟩,⟨(R Z2835 u87 87),Z6006,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z615,(R Z4006 u93 93),(R Z7410 u128 128),Z615⟩,⟨Z1448,(R Z4939 u90 90),Z1448,Z1448⟩,⟨(R u43 Z2250 43),(R Z5483 u86 86),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,Z6440,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R Z6838 u128 128),(R u65 Z32 65)⟩,⟨Z1011,(R Z4400 u87 87),(R Z7563 u128 128),Z1011⟩,⟨(R u107 Z1828 107),Z5043,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z5660 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R Z6974 u70 70),(R u1 Z206 1)⟩,⟨Z1165,Z4700,Z7692,Z1165⟩,⟨Z2021,(R (R Z5263 u79 79) u93 93),Z2021,Z2021⟩,⟨Z2677,(R Z5779 u96 96),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7196,(R u65 Z446 65)⟩,⟨Z1381,(R (R Z4849 u93 93) u96 96),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5391,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2854,(R Z6078 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z786 16),(R Z4068 u87 87),Z7430,(R u16 Z786 16)⟩,⟨Z1574,(R Z4959 u86 86),Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R (R (R Z5511 u87 87) u90 90) u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R Z6568 u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,Z6871,(R u65 Z70 65)⟩,⟨Z1033,(R Z4474 u96 96),Z7589,Z1033⟩,⟨Z1867,(R Z5207 u79 79),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z5699,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3617,(R Z6995 u70 70),Z309⟩,⟨Z1211,Z4746,(R Z7732 u128 128),Z1211⟩,⟨Z2051,(R Z5281 u79 79),Z2051,Z2051⟩,⟨(R u113 Z2726 113),Z5818,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3829,Z7228,(R u78 Z503 78)⟩,⟨Z1401,Z4877,Z1401,Z1401⟩,⟨(R Z2204 u110 110),(R (R Z5425 u86 86) u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2879,Z6302,Z2879,Z2879⟩⟩,⟨⟨Z897,(R Z4190 u79 79),Z7449,Z897⟩,⟨Z1590,(R Z4982 u90 90),Z1590,Z1590⟩,⟨(R u109 Z2326 109),(R (R Z5550 u87 87) u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,(R Z6698 u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z6915 u70 70),Z141⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z4568 u96 96),Z7618,(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u109 Z1924 109),(R (R (R Z5224 u79 79) u87 87) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2633,(R Z5731 u93 93),Z2633,Z2633⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3675,(R Z7027 u70 70),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z4780 u79 79),Z7799,(R (R Z1252 u87 87) u96 96)⟩,⟨Z2067,(R Z5303 u79 79),Z2067,Z2067⟩,⟨Z2791,Z5847,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R Z7256 u128 128),(R u16 Z570 16)⟩,⟨Z1422,(R Z4921 u79 79),Z1422,Z1422⟩,⟨(R u107 Z2233 107),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z6348 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z943,(R Z4222 u79 79),Z7475,Z943⟩,⟨(R u16 Z1645 16),(R Z5005 u93 93),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2456,(R (R Z5588 u90 90) u96 96),Z2456,Z2456⟩,⟨(R u126 (R u94 Z3193 94) 126),Z6742,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,(R Z6805 u128 128),(R u65 Z20 65)⟩,⟨Z998,(R (R Z4332 u86 86) u96 96),(R Z7521 u128 128),Z998⟩,⟨Z1779,Z5029,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z5629 u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3540,(R (R Z6958 u70 70) u128 128),Z185⟩,⟨Z1152,Z4630,Z7663,Z1152⟩,⟨Z1981,(R (R Z5246 u79 79) u90 90),Z1981,Z1981⟩,⟨Z2665,(R Z5764 u96 96),Z2665,Z2665⟩⟩,⟨⟨Z389,Z3735,(R Z7117 u128 128),Z389⟩,⟨Z1321,(R Z4820 u87 87),Z7843,Z1321⟩,⟨Z2090,(R Z5368 u93 93),Z2090,Z2090⟩,⟨(R Z2839 u87 87),(R Z6026 u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4020,Z7415,(R u45 Z634 45)⟩,⟨(R (R Z1461 u90 90) u96 96),Z4943,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2270 107),(R Z5489 u86 86),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R Z6490 u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z6846,(R u1 Z37 1)⟩,⟨Z1020,(R Z4408 u87 87),Z7570,Z1020⟩,⟨Z1841,Z5048,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z5665 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3585,(R Z6978 u70 70),(R u65 Z237 65)⟩,⟨Z1170,Z4720,Z7705,Z1170⟩,⟨Z2028,(R (R Z5268 u79 79) u96 96),Z2028,Z2028⟩,⟨Z2681,(R Z5785 u96 96),Z2681,Z2681⟩⟩,⟨⟨Z469,Z3794,Z7207,Z469⟩,⟨Z1387,(R Z4859 u96 96),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5398,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2861,(R (R Z6098 u70 70) u128 128),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z796 16),(R Z4083 u96 96),Z7434,(R u16 Z796 16)⟩,⟨Z1578,(R Z4963 u86 86),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R (R Z5522 u87 87) u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3065,Z6618,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R Z6880 u128 128),(R u1 Z91 1)⟩,⟨Z1039,Z4496,Z7595,Z1039⟩,⟨Z1881,(R (R (R Z5211 u79 79) u86 86) u93 93),Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R (R Z5710 u93 93) u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3632,(R (R Z7000 u70 70) u128 128),Z317⟩,⟨Z1215,(R Z4768 u79 79),(R Z7747 u128 128),Z1215⟩,⟨Z2055,(R Z5287 u79 79),Z2055,Z2055⟩,⟨(R Z2755 u62 62),Z5827,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),Z3843,Z7236,(R u43 Z522 43)⟩,⟨Z1409,Z4883,Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R (R Z5430 u86 86) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),Z6310,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z905,(R (R Z4198 u79 79) u87 87),Z7461,Z905⟩,⟨(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96),(R Z4986 u90 90),(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1619 u79 79) u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2331 45),(R Z5562 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,(R Z6713 u70 70),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z162,Z3493,(R Z6934 u70 70),Z162⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4574 u96 96),Z7625,(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1936 109),(R (R Z5228 u79 79) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2645,(R Z5740 u93 93),Z2645,Z2645⟩⟩,⟨⟨Z354,Z3683,(R (R Z7033 u70 70) u128 128),Z354⟩,⟨Z1257,Z4793,(R Z7811 u128 128),Z1257⟩,⟨Z2073,(R Z5309 u79 79),Z2073,Z2073⟩,⟨Z2801,Z5856,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z582 16),Z3882,Z7270,(R u16 Z582 16)⟩,⟨Z1426,(R Z4925 u79 79),Z1426,Z1426⟩,⟨(R u107 Z2237 107),(R (R Z5466 u86 86) u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2961,Z6402,Z2961,Z2961⟩⟩,⟨⟨Z960,(R Z4232 u79 79),Z7481,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5011 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z5598 u90 90) u93 93) u96 96),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3220,Z6758,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3282,Z6816,(R u65 Z24 65)⟩,⟨Z1002,(R Z4352 u86 86),(R Z7530 u128 128),Z1002⟩,⟨Z1784,Z5033,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z5638 u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3553,(R Z6963 u70 70),Z189⟩,⟨Z1157,Z4654,Z7679,Z1157⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5254 u79 79),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2669,(R Z5769 u96 96),Z2669,Z2669⟩⟩,⟨⟨(R Z402 u70 70),Z3758,Z7158,(R Z402 u70 70)⟩,⟨(R Z1328 u30 30),(R Z4830 u90 90),(R Z7851 u128 128),(R Z1328 u30 30)⟩,⟨Z2094,(R Z5376 u96 96),Z2094,Z2094⟩,⟨Z2844,(R Z6050 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4032,Z7419,(R u94 (R u78 Z703 78) 94)⟩,⟨(R (R Z1465 u90 90) u96 96),Z4949,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u107 Z2274 107),(R Z5496 u86 86),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3031 107),Z6526,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z6858,(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4430 u90 90) u96 96),Z7576,Z1025⟩,⟨Z1850,Z5055,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z5669 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z260,Z3594,(R Z6984 u70 70),Z260⟩,⟨Z1202,(R Z4737 u87 87),(R Z7711 u128 128),Z1202⟩,⟨Z2041,(R (R Z5272 u79 79) u96 96),Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z5797,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3810,Z7217,(R Z480 u14 14)⟩,⟨Z1391,(R Z4863 u96 96),Z1391,Z1391⟩,⟨Z2176,Z5411,Z2176,Z2176⟩,⟨Z2865,Z6138,Z2865,Z2865⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4096,Z7439,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R Z4971 u87 87),Z1582,Z1582⟩,⟨(R u109 Z2318 109),(R (R Z5541 u87 87) u93 93),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3074,Z6638,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R Z6903 u70 70),(R u65 Z117 65)⟩,⟨Z1044,(R Z4534 u93 93),Z7607,Z1044⟩,⟨Z1887,(R (R Z5215 u79 79) u86 86),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R (R Z5714 u93 93) u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z3641,(R Z7014 u70 70),Z323⟩,⟨Z1219,(R Z4772 u79 79),(R Z7758 u128 128),Z1219⟩,⟨Z2059,(R Z5292 u79 79),Z2059,Z2059⟩,⟨(R u126 Z2762 126),Z5832,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u43 Z532 43),Z3858,Z7242,(R u43 Z532 43)⟩,⟨Z1413,Z4891,Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R (R Z5435 u86 86) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u128 128),Z6322,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z925,(R Z4206 u79 79),Z7465,Z925⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z4992 u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5572 u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3121 45),(R Z6720 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z166,Z3500,(R Z6939 u70 70),Z166⟩,⟨Z1101,(R Z4580 u96 96),(R Z7631 u128 128),Z1101⟩,⟨Z1946,(R (R Z5232 u79 79) u87 87),Z1946,Z1946⟩,⟨Z2649,(R Z5747 u93 93),Z2649,Z2649⟩⟩,⟨⟨Z359,Z3690,Z7069,Z359⟩,⟨Z1296,(R (R Z4799 u86 86) u87 87),(R Z7817 u128 128),Z1296⟩,⟨Z2078,(R Z5322 u86 86),Z2078,Z2078⟩,⟨Z2815,Z5863,Z2815,Z2815⟩⟩,⟨⟨Z599,Z3886,(R Z7286 u128 128),Z599⟩,⟨Z1430,(R Z4929 u79 79),Z1430,Z1430⟩,⟨(R u107 Z2241 107),(R (R Z5470 u86 86) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2970,Z6418,Z2970,Z2970⟩⟩,⟨⟨(R Z984 u87 87),(R Z4240 u79 79),Z7486,(R Z984 u87 87)⟩,⟨Z1742,(R Z5015 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R Z5609 u90 90) u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3236,Z6781,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z6824,(R u65 Z28 65)⟩,⟨Z1006,(R Z4388 u87 87),Z7542,Z1006⟩,⟨(R u107 Z1815 107),Z5038,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z5647 u90 90),Z2522,Z2522⟩⟩,⟨⟨Z193,Z3572,(R Z6969 u70 70),Z193⟩,⟨Z1161,Z4680,(R Z7684 u128 128),Z1161⟩,⟨Z2015,(R (R Z5259 u79 79) u93 93),Z2015,Z2015⟩,⟨Z2673,(R Z5774 u96 96),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z408 1),Z3762,Z7190,(R u1 Z408 1)⟩,⟨Z1360,(R Z4837 u90 90),Z1360,Z1360⟩,⟨Z2098,(R Z5381 u96 96),Z2098,Z2098⟩,⟨Z2849,(R Z6058 u70 70),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z782 16),(R Z4054 u79 79),Z7424,(R u16 Z782 16)⟩,⟨(R Z1489 u30 30),(R (R Z4955 u86 86) u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2278 107),(R Z5502 u86 86),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3041 107),Z6542,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z6864,(R u65 Z63 65)⟩,⟨Z1029,(R Z4448 u90 90),Z7583,Z1029⟩,⟨Z1859,(R Z5199 u79 79),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z5683,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3613,(R Z6990 u70 70),(R Z272 u14 14)⟩,⟨Z1206,Z4742,Z7725,Z1206⟩,⟨Z2047,(R Z5277 u79 79),Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z5808,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3824,Z7223,(R u78 Z492 78)⟩,⟨Z1395,Z4868,Z1395,Z1395⟩,⟨Z2196,(R (R (R Z5421 u86 86) u87 87) u96 96),Z2196,Z2196⟩,⟨Z2870,Z6194,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4104,Z7445,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R Z4978 u87 87),Z1586,Z1586⟩,⟨(R u109 Z2322 109),(R (R Z5545 u87 87) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3078,Z6658,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z6907 u70 70),(R u65 Z127 65)⟩,⟨Z1057,(R Z4558 u96 96),(R Z7611 u128 128),Z1057⟩,⟨(R u45 Z1892 45),(R (R Z5219 u79 79) u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R Z5721 u93 93),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3656,(R Z7023 u70 70),Z333⟩,⟨Z1246,(R Z4776 u79 79),(R Z7765 u128 128),Z1246⟩,⟨Z2063,(R Z5298 u79 79),Z2063,Z2063⟩,⟨(R u126 Z2774 126),Z5840,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u107 Z554 107),Z3862,Z7249,(R u107 Z554 107)⟩,⟨Z1417,Z4897,Z1417,Z1417⟩,⟨(R u107 Z2228 107),(R (R Z5440 u86 86) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),Z6338,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4214 u79 79) u96 96),Z7469,(R Z933 u90 90)⟩,⟨(R u16 Z1635 16),Z5001,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5581 u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6725 u70 70),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z175,Z3517,(R Z6943 u70 70),Z175⟩,⟨Z1108,Z4596,Z7639,Z1108⟩,⟨Z1962,(R (R (R Z5237 u79 79) u90 90) u96 96),Z1962,Z1962⟩,⟨Z2653,(R Z5755 u96 96),Z2653,Z2653⟩⟩,⟨⟨Z365,Z3710,Z7080,Z365⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4807 u86 86),(R Z7826 u128 128),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2082,(R Z5344 u90 90),Z2082,Z2082⟩,⟨Z2821,(R Z5954 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z611,(R Z3982 u79 79),Z7399,Z611⟩,⟨Z1434,(R Z4933 u79 79),Z1434,Z1434⟩,⟨(R u43 Z2245 43),(R Z5476 u86 86),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2975,Z6430,Z2975,Z2975⟩⟩,⟨⟨Z989,(R Z4252 u79 79),Z7491,Z989⟩,⟨Z1768,(R Z5020 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R (R Z5613 u90 90) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),Z6786,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3269,Z6798,(R u1 Z8 1)⟩,⟨Z995,(R (R Z4329 u86 86) u96 96),Z7507,Z995⟩,⟨Z1774,Z5025,Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z5626 u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3531,(R Z6949 u70 70),Z181⟩,⟨Z1149,Z4612,Z7648,Z1149⟩,⟨Z1969,(R (R Z5242 u79 79) u90 90),Z1969,Z1969⟩,⟨Z2662,(R Z5761 u96 96),Z2662,Z2662⟩⟩,⟨⟨(R u16 Z371 16),Z3719,Z7102,(R u16 Z371 16)⟩,⟨Z1315,(R (R Z4813 u87 87) u90 90),(R Z7836 u128 128),Z1315⟩,⟨Z2087,Z5360,Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z6008,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4010 u96 96),Z7411,(R Z616 u80 80)⟩,⟨Z1449,Z4940,Z1449,Z1449⟩,⟨(R u43 Z2251 43),(R Z5484 u86 86),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z2989 126),Z6442,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z6840,(R u65 Z34 65)⟩,⟨Z1016,(R Z4402 u87 87),(R Z7566 u128 128),Z1016⟩,⟨Z1833,Z5044,Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z5662 u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3579,(R Z6975 u70 70),(R u65 Z231 65)⟩,⟨Z1166,Z4706,Z7693,Z1166⟩,⟨Z2022,(R (R Z5264 u79 79) u93 93),Z2022,Z2022⟩,⟨Z2678,(R Z5780 u96 96),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z449 65),Z3773,Z7198,(R u65 Z449 65)⟩,⟨Z1382,(R Z4851 u93 93),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5392,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2855,(R Z6082 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u16 Z787 16),(R Z4080 u93 93),Z7431,(R u16 Z787 16)⟩,⟨Z1575,(R Z4960 u86 86),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R (R Z5515 u87 87) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z6606,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,Z6872,(R u65 Z71 65)⟩,⟨Z1034,(R Z4476 u96 96),Z7590,Z1034⟩,⟨Z1875,(R (R (R Z5208 u79 79) u86 86) u87 87),Z1875,Z1875⟩,⟨Z2574,Z5701,Z2574,Z2574⟩⟩,⟨⟨Z310,Z3618,(R Z6996 u70 70),Z310⟩,⟨Z1212,Z4747,Z7743,Z1212⟩,⟨Z2052,(R Z5282 u79 79),Z2052,Z2052⟩,⟨Z2731,Z5823,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u90 90),Z3830,Z7230,(R Z509 u90 90)⟩,⟨Z1403,Z4878,Z1403,Z1403⟩,⟨(R Z2206 u110 110),(R (R Z5426 u86 86) u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2882,Z6304,Z2882,Z2882⟩⟩,⟨⟨Z898,(R Z4192 u79 79),Z7450,Z898⟩,⟨Z1591,(R Z4983 u90 90),Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R Z5554 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3099 u128 128),(R Z6706 u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3488,(R (R Z6916 u70 70) u128 128),Z159⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4570 u96 96),Z7619,(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u109 Z1925 109),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2636,(R Z5733 u93 93),Z2636,Z2636⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3677,(R Z7029 u70 70),(R (R Z351 u79 79) u87 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z4781 u79 79),Z7803,(R (R Z1253 u86 86) u96 96)⟩,⟨Z2068,(R Z5304 u79 79),Z2068,Z2068⟩,⟨Z2795,Z5851,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z576 16),Z3875,Z7265,(R u16 Z576 16)⟩,⟨Z1423,(R (R Z4922 u79 79) u86 86),Z1423,Z1423⟩,⟨(R u107 Z2234 107),(R (R Z5459 u86 86) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2949,Z6350,Z2949,Z2949⟩⟩,⟨⟨Z957,(R Z4224 u79 79),Z7477,Z957⟩,⟨(R Z1647 u30 30),(R Z5006 u93 93),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z5590 u90 90),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z6751,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,Z6808,(R u65 Z21 65)⟩,⟨Z999,(R Z4338 u86 86),Z7523,Z999⟩,⟨Z1780,Z5030,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z5631 u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,Z3542,(R Z6959 u70 70),Z186⟩,⟨Z1154,Z4632,(R Z7666 u128 128),Z1154⟩,⟨(R Z1990 u110 110),(R (R Z5247 u79 79) u93 93),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2666,(R Z5765 u96 96),Z2666,Z2666⟩⟩,⟨⟨Z398,Z3739,Z7132,Z398⟩,⟨Z1322,(R Z4821 u87 87),(R Z7845 u128 128),Z1322⟩,⟨Z2091,(R Z5373 u96 96),Z2091,Z2091⟩,⟨Z2840,(R Z6034 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),Z4026,Z7416,(R u45 Z638 45)⟩,⟨(R (R Z1462 u90 90) u96 96),Z4946,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2271 107),(R Z5491 u86 86),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z6494,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z6847 u128 128),(R u1 Z38 1)⟩,⟨Z1021,(R Z4410 u87 87),Z7571,Z1021⟩,⟨Z1844,Z5050,Z1844,Z1844⟩,⟨(R u49 Z2531 49),(R Z5666 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R Z6980 u70 70),(R u65 Z239 65)⟩,⟨Z1172,Z4728,Z7706,Z1172⟩,⟨Z2032,(R (R Z5269 u79 79) u96 96),Z2032,Z2032⟩,⟨(R u49 Z2682 49),(R Z5787 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z474,Z3797,(R Z7214 u128 128),Z474⟩,⟨Z1388,(R Z4860 u96 96),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5403,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2862,(R (R Z6100 u70 70) u128 128),Z2862,Z2862⟩⟩,⟨⟨(R u16 Z797 16),(R Z4084 u96 96),Z7436,(R u16 Z797 16)⟩,⟨Z1579,(R Z4965 u86 86),Z1579,Z1579⟩,⟨(R u45 Z2310 45),(R Z5527 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z6620,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,(R Z6883 u128 128),(R u1 Z100 1)⟩,⟨Z1040,(R (R Z4514 u93 93) u96 96),(R Z7596 u128 128),Z1040⟩,⟨Z1884,(R (R (R Z5212 u79 79) u86 86) u96 96),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R (R Z5711 u93 93) u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3633,(R Z7010 u70 70),Z318⟩,⟨Z1216,(R (R Z4769 u79 79) u86 86),Z7750,Z1216⟩,⟨Z2056,(R Z5288 u79 79),Z2056,Z2056⟩,⟨(R Z2756 u62 62),Z5828,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u43 Z525 43),Z3847,(R Z7237 u128 128),(R u43 Z525 43)⟩,⟨Z1410,Z4884,Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R (R (R Z5432 u86 86) u90 90) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,Z6312,Z2889,Z2889⟩⟩,⟨⟨Z906,(R (R Z4200 u79 79) u87 87),Z7462,Z906⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z4987 u90 90),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2334 45),(R Z5563 u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3103 u128 128),(R Z6714 u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3495,(R Z6935 u70 70),Z163⟩,⟨Z1096,(R Z4575 u96 96),(R Z7626 u128 128),Z1096⟩,⟨Z1939,(R (R Z5229 u79 79) u87 87),Z1939,Z1939⟩,⟨Z2646,(R Z5743 u93 93),Z2646,Z2646⟩⟩,⟨⟨(R u16 Z355 16),Z3684,(R (R Z7035 u70 70) u128 128),(R u16 Z355 16)⟩,⟨Z1258,Z4794,Z7813,Z1258⟩,⟨Z2074,(R Z5311 u79 79),Z2074,Z2074⟩,⟨Z2807,Z5857,Z2807,Z2807⟩⟩,⟨⟨Z589,Z3883,(R Z7271 u128 128),Z589⟩,⟨Z1427,(R (R Z4926 u79 79) u93 93),Z1427,Z1427⟩,⟨(R u107 Z2238 107),(R (R Z5467 u86 86) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,Z6404,Z2962,Z2962⟩⟩,⟨⟨Z970,(R Z4234 u79 79),(R Z7482 u128 128),Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5012 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5600 u90 90) u93 93),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3232,(R Z6763 u128 128),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3283,(R Z6817 u128 128),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4382 u87 87) u96 96),Z7539,Z1003⟩,⟨(R u43 Z1789 43),Z5035,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z5643 u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3564,(R Z6965 u70 70),Z190⟩,⟨Z1158,Z4656,(R Z7681 u128 128),Z1158⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5255 u79 79),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2670,(R Z5770 u96 96),Z2670,Z2670⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3759,Z7164,(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1329 u30 30),(R Z4832 u90 90),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2095,(R Z5377 u96 96),Z2095,Z2095⟩,⟨Z2845,(R Z6052 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4036,Z7421,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1477,Z4951,Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R Z5498 u86 86),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3033 107),(R Z6530 u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z6859,(R u1 Z43 1)⟩,⟨Z1026,(R (R Z4432 u90 90) u96 96),(R Z7577 u128 128),Z1026⟩,⟨Z1853,(R (R Z5193 u79 79) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z5671 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3595,(R Z6985 u70 70),Z263⟩,⟨Z1203,(R Z4738 u90 90),Z7713,Z1203⟩,⟨Z2043,(R (R Z5273 u79 79) u96 96),Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z5802,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3813,Z7219,(R Z484 u14 14)⟩,⟨Z1392,(R Z4864 u96 96),Z1392,Z1392⟩,⟨Z2177,Z5412,Z2177,Z2177⟩,⟨Z2866,Z6140,Z2866,Z2866⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4101,Z7440,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R Z4974 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2319 109),(R (R Z5542 u87 87) u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3075,(R Z6650 u128 128),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z6904 u70 70),(R u65 Z118 65)⟩,⟨Z1045,(R Z4536 u93 93),Z7608,Z1045⟩,⟨Z1888,(R (R Z5216 u79 79) u86 86),Z1888,Z1888⟩,⟨(R u113 Z2612 113),(R (R Z5716 u93 93) u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z324,Z3652,(R (R Z7015 u70 70) u128 128),Z324⟩,⟨Z1221,(R (R Z4773 u79 79) u93 93),Z7759,Z1221⟩,⟨Z2060,(R Z5293 u79 79),Z2060,Z2060⟩,⟨(R u126 Z2768 126),Z5834,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3859,Z7244,(R u107 Z542 107)⟩,⟨Z1414,Z4893,Z1414,Z1414⟩,⟨(R u43 Z2225 43),(R (R Z5436 u86 86) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,Z6326,Z2893,Z2893⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4208 u79 79),Z7466,(R (R Z930 u86 86) u90 90)⟩,⟨Z1630,Z4997,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5577 u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3125 45),(R Z6721 u70 70),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z167,Z3505,(R Z6940 u70 70),Z167⟩,⟨Z1102,(R Z4586 u96 96),(R Z7632 u128 128),Z1102⟩,⟨Z1955,(R (R Z5234 u79 79) u87 87),Z1955,Z1955⟩,⟨Z2650,(R Z5749 u93 93),Z2650,Z2650⟩⟩,⟨⟨Z360,Z3694,Z7070,Z360⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z4803 u86 86) u96 96),Z7818,(R (R Z1301 u90 90) u93 93)⟩,⟨Z2079,(R (R Z5327 u87 87) u90 90),Z2079,Z2079⟩,⟨Z2816,Z5865,Z2816,Z2816⟩⟩,⟨⟨Z605,Z3954,Z7288,Z605⟩,⟨Z1431,(R Z4930 u79 79),Z1431,Z1431⟩,⟨Z2242,(R (R Z5472 u86 86) u96 96),Z2242,Z2242⟩,⟨(R Z2971 u62 62),Z6420,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4242 u79 79),(R Z7487 u128 128),(R Z985 u87 87)⟩,⟨Z1754,(R Z5016 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2496 49),(R (R Z5610 u90 90) u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,Z6782,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,Z6825,(R u65 Z29 65)⟩,⟨Z1008,(R Z4390 u87 87),Z7544,Z1008⟩,⟨(R u107 Z1818 107),Z5039,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R Z5651 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3574,(R (R Z6970 u70 70) u128 128),Z194⟩,⟨Z1162,Z4694,(R Z7687 u128 128),Z1162⟩,⟨Z2017,(R (R Z5260 u79 79) u93 93),Z2017,Z2017⟩,⟨Z2674,(R Z5775 u96 96),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7191,(R u1 Z414 1)⟩,⟨Z1362,(R Z4839 u96 96),Z1362,Z1362⟩,⟨Z2099,Z5382,Z2099,Z2099⟩,⟨Z2851,(R Z6070 u70 70),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z783 16),(R Z4056 u79 79),Z7426,(R u16 Z783 16)⟩,⟨(R Z1490 u30 30),(R (R Z4956 u86 86) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2294,(R Z5503 u86 86),Z2294,Z2294⟩,⟨(R u107 Z3042 107),Z6560,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z6868 u128 128),(R u65 Z64 65)⟩,⟨Z1030,(R Z4450 u90 90),Z7584,Z1030⟩,⟨Z1862,(R Z5203 u79 79),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z5688,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3614,(R (R Z6991 u70 70) u128 128),(R Z273 u14 14)⟩,⟨Z1208,Z4743,(R Z7726 u128 128),Z1208⟩,⟨Z2048,(R Z5278 u79 79),Z2048,Z2048⟩,⟨(R u113 Z2719 113),Z5810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3826,Z7225,(R u78 Z496 78)⟩,⟨Z1397,Z4870,Z1397,Z1397⟩,⟨Z2201,(R (R Z5422 u86 86) u87 87),Z2201,Z2201⟩,⟨Z2873,Z6202,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4108,Z7446,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,(R Z4979 u90 90),Z1587,Z1587⟩,⟨(R u109 Z2323 109),(R (R Z5546 u87 87) u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z6662,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R Z6909 u70 70),(R u65 Z128 65)⟩,⟨Z1063,(R Z4560 u96 96),Z7613,Z1063⟩,⟨(R u45 Z1898 45),(R (R Z5221 u79 79) u86 86),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),(R Z5725 u93 93),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3671,(R Z7024 u70 70),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z4777 u79 79),(R Z7768 u128 128),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2064,(R Z5299 u79 79),Z2064,Z2064⟩,⟨(R u126 Z2777 126),Z5843,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u107 Z558 107),Z3863,Z7251,(R u107 Z558 107)⟩,⟨Z1418,Z4898,Z1418,Z1418⟩,⟨(R u107 Z2229 107),(R (R Z5442 u86 86) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),Z6342,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z4216 u79 79) u96 96),Z7470,(R (R Z934 u86 86) u90 90)⟩,⟨(R u16 Z1642 16),(R (R Z5002 u93 93) u96 96),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2435,(R Z5583 u87 87),Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R Z6727 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z176,Z3519,(R Z6944 u70 70),Z176⟩,⟨Z1111,Z4600,Z7641,Z1111⟩,⟨Z1964,(R (R Z5238 u79 79) u90 90),Z1964,Z1964⟩,⟨Z2654,(R Z5756 u96 96),Z2654,Z2654⟩⟩,⟨⟨Z366,Z3712,(R Z7081 u128 128),Z366⟩,⟨(R Z1306 u93 93),(R Z4808 u86 86),(R Z7829 u128 128),(R Z1306 u93 93)⟩,⟨Z2083,(R Z5347 u90 90),Z2083,Z2083⟩,⟨Z2827,Z5970,Z2827,Z2827⟩⟩,⟨⟨(R Z612 u80 80),(R Z3984 u79 79),Z7401,(R Z612 u80 80)⟩,⟨Z1435,(R Z4934 u79 79),Z1435,Z1435⟩,⟨(R u43 Z2246 43),(R Z5477 u86 86),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z2978 126),Z6434,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z990,(R Z4274 u96 96),Z7497,Z990⟩,⟨Z1769,Z5021,Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R (R Z5614 u90 90) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),Z6787,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3270,Z6800,(R u1 Z18 1)⟩,⟨Z996,(R (R Z4330 u86 86) u96 96),Z7508,Z996⟩,⟨Z1775,Z5026,Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z5627 u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3536,(R Z6953 u70 70),Z182⟩,⟨Z1150,Z4624,Z7650,Z1150⟩,⟨Z1972,(R (R Z5243 u79 79) u90 90),Z1972,Z1972⟩,⟨Z2663,(R Z5762 u96 96),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z373 16),Z3722,Z7108,(R u16 Z373 16)⟩,⟨Z1316,(R (R Z4816 u87 87) u96 96),(R Z7839 u128 128),Z1316⟩,⟨Z2088,(R (R Z5363 u93 93) u96 96),Z2088,Z2088⟩,⟨(R Z2837 u87 87),Z6010,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4012 u96 96),Z7412,(R Z617 u80 80)⟩,⟨Z1459,(R Z4941 u93 93),Z1459,Z1459⟩,⟨(R u43 Z2252 43),(R Z5485 u86 86),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2996 u90 90),(R Z6446 u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z35,Z3324,Z6842,Z35⟩,⟨Z1017,(R Z4404 u87 87),Z7567,Z1017⟩,⟨Z1837,Z5046,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z5663 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,(R Z6976 u70 70),(R u65 Z232 65)⟩,⟨Z1167,Z4708,Z7695,Z1167⟩,⟨Z2025,(R (R Z5265 u79 79) u93 93),Z2025,Z2025⟩,⟨Z2679,(R Z5782 u96 96),Z2679,Z2679⟩⟩,⟨⟨Z459,Z3774,Z7200,Z459⟩,⟨Z1383,(R Z4853 u93 93),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5393,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2857,(R Z6086 u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z794 16),(R Z4081 u96 96),Z7432,(R u16 Z794 16)⟩,⟨Z1576,(R Z4961 u86 86),Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R (R Z5516 u87 87) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3057,Z6614,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3388,(R Z6873 u128 128),(R Z87 u70 70)⟩,⟨Z1036,Z4492,Z7592,Z1036⟩,⟨Z1877,(R (R (R Z5209 u79 79) u86 86) u90 90),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R (R Z5708 u93 93) u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z3619,(R Z6997 u70 70),Z314⟩,⟨Z1213,Z4748,Z7744,Z1213⟩,⟨Z2053,(R Z5284 u79 79),Z2053,Z2053⟩,⟨Z2734,Z5824,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3831,Z7231,Z512⟩,⟨Z1407,Z4879,Z1407,Z1407⟩,⟨(R u43 Z2211 43),(R (R Z5427 u86 86) u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2885,Z6306,Z2885,Z2885⟩⟩,⟨⟨Z900,(R (R Z4194 u79 79) u86 86),Z7451,Z900⟩,⟨Z1592,(R Z4984 u90 90),Z1592,Z1592⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5559 u87 87),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3100 u128 128),(R Z6710 u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3489,(R Z6932 u70 70),Z160⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4572 u96 96),Z7621,(R (R Z1091 u86 86) u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5226 u79 79) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2639,(R Z5734 u93 93),Z2639,Z2639⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3680,(R (R Z7030 u70 70) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨Z1254,(R Z4783 u79 79),Z7806,Z1254⟩,⟨Z2069,(R Z5306 u79 79),Z2069,Z2069⟩,⟨Z2796,Z5853,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),Z3880,Z7267,(R u16 Z577 16)⟩,⟨Z1424,(R (R Z4923 u79 79) u87 87),Z1424,Z1424⟩,⟨(R u107 Z2235 107),(R (R Z5464 u86 86) u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2950,Z6378,Z2950,Z2950⟩⟩,⟨⟨Z958,(R Z4228 u79 79),(R Z7478 u128 128),Z958⟩,⟨Z1678,(R Z5007 u93 93),Z1678,Z1678⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5593 u90 90),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z6754,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,Z6812,(R u65 Z22 65)⟩,⟨Z1000,(R Z4349 u86 86),Z7526,Z1000⟩,⟨Z1781,Z5031,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z5633 u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z187,Z3543,(R Z6960 u70 70),Z187⟩,⟨Z1155,Z4636,Z7669,Z1155⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5248 u79 79) u96 96),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2667,(R Z5767 u96 96),Z2667,Z2667⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3741,Z7147,(R (R Z400 u70 70) u80 80)⟩,⟨Z1323,(R Z4823 u87 87),(R Z7847 u128 128),Z1323⟩,⟨Z2092,(R Z5374 u96 96),Z2092,Z2092⟩,⟨Z2841,(R Z6042 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4028,Z7417,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1463 u90 90),Z4947,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2272 107),(R Z5493 u86 86),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3018 43),Z6502,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z6856,(R u1 Z39 1)⟩,⟨Z1022,(R Z4412 u87 87),Z7573,Z1022⟩,⟨Z1847,Z5051,Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z5667 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3591,(R (R Z6981 u70 70) u128 128),(R Z244 u70 70)⟩,⟨Z1173,(R Z4734 u79 79),Z7708,Z1173⟩,⟨Z2035,(R (R Z5270 u79 79) u96 96),Z2035,Z2035⟩,⟨(R u49 Z2688 49),Z5791,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z475,Z3799,Z7215,Z475⟩,⟨Z1389,(R Z4861 u96 96),Z1389,Z1389⟩,⟨Z2155,Z5408,Z2155,Z2155⟩,⟨Z2863,Z6120,Z2863,Z2863⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4088,Z7437,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,(R (R Z4969 u87 87) u96 96),Z1580,Z1580⟩,⟨(R u45 Z2311 45),(R (R (R Z5532 u87 87) u93 93) u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3070,Z6630,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z6889 u70 70),(R u65 Z115 65)⟩,⟨Z1041,(R (R Z4516 u93 93) u96 96),Z7605,Z1041⟩,⟨Z1885,(R (R Z5213 u79 79) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R (R Z5712 u93 93) u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3635,(R Z7012 u70 70),Z320⟩,⟨Z1217,(R (R Z4770 u79 79) u87 87),(R Z7753 u128 128),Z1217⟩,⟨Z2057,(R Z5289 u79 79),Z2057,Z2057⟩,⟨Z2757,Z5829,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z530 43),Z3848,Z7238,(R u43 Z530 43)⟩,⟨Z1411,Z4889,Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R (R (R Z5433 u86 86) u90 90) u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),Z6318,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z907,(R (R Z4202 u79 79) u90 90),Z7463,Z907⟩,⟨(R (R (R Z1621 u79 79) u93 93) u96 96),(R Z4988 u90 90),(R (R (R Z1621 u79 79) u93 93) u96 96),(R (R (R Z1621 u79 79) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5567 u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3104 u128 128),(R Z6716 u70 70),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3496,(R Z6936 u70 70),Z164⟩,⟨Z1098,(R Z4576 u96 96),Z7628,Z1098⟩,⟨Z1943,(R (R Z5230 u79 79) u87 87),Z1943,Z1943⟩,⟨Z2647,(R Z5744 u93 93),Z2647,Z2647⟩⟩,⟨⟨Z356,Z3686,(R (R Z7036 u70 70) u128 128),Z356⟩,⟨Z1261,Z4795,(R Z7814 u128 128),Z1261⟩,⟨Z2076,(R (R Z5314 u86 86) u90 90),Z2076,Z2076⟩,⟨Z2809,Z5859,Z2809,Z2809⟩⟩,⟨⟨Z593,Z3884,(R Z7277 u128 128),Z593⟩,⟨Z1428,(R (R Z4927 u79 79) u96 96),Z1428,Z1428⟩,⟨(R u107 Z2239 107),(R (R Z5468 u86 86) u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2967 u62 62),Z6406,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z971,(R Z4236 u79 79),Z7484,Z971⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5013 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z5603 u90 90) u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3234,Z6779,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3284,Z6821,(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4384 u87 87) u96 96),Z7540,Z1004⟩,⟨(R u43 Z1792 43),Z5036,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),(R Z5644 u90 90),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z191,Z3569,(R Z6966 u70 70),Z191⟩,⟨Z1159,Z4674,Z7682,Z1159⟩,⟨Z1996,(R Z5257 u79 79),Z1996,Z1996⟩,⟨Z2671,(R Z5771 u96 96),Z2671,Z2671⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3760,(R Z7166 u128 128),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1330 u30 30),(R Z4833 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2096,(R Z5378 u96 96),Z2096,Z2096⟩,⟨Z2846,(R Z6054 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z732 16),Z4040,(R Z7422 u128 128),(R u16 Z732 16)⟩,⟨(R Z1487 u30 30),(R (R Z4952 u86 86) u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2276 107),(R Z5499 u86 86),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),Z6538,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R Z6862 u128 128),(R u1 Z44 1)⟩,⟨Z1027,(R Z4436 u90 90),Z7578,Z1027⟩,⟨Z1856,(R (R Z5195 u79 79) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z5675,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3596,(R Z6987 u70 70),(R Z268 u14 14)⟩,⟨Z1204,(R Z4740 u93 93),Z7721,Z1204⟩,⟨Z2044,(R (R Z5274 u79 79) u96 96),Z2044,Z2044⟩,⟨(R u113 Z2713 113),Z5804,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3818,Z7220,(R u78 Z486 78)⟩,⟨Z1393,(R Z4865 u96 96),Z1393,Z1393⟩,⟨Z2178,Z5414,Z2178,Z2178⟩,⟨Z2867,Z6160,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4102,Z7442,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R Z4975 u87 87),Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R (R Z5543 u87 87) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3076,(R Z6652 u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R Z6905 u70 70),(R u65 Z125 65)⟩,⟨Z1046,(R Z4554 u96 96),Z7609,Z1046⟩,⟨Z1889,(R (R Z5217 u79 79) u86 86),Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z5718 u93 93),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z325,Z3653,(R Z7018 u70 70),Z325⟩,⟨Z1222,(R (R Z4774 u79 79) u96 96),(R Z7762 u128 128),Z1222⟩,⟨Z2061,(R Z5294 u79 79),Z2061,Z2061⟩,⟨(R u126 Z2771 126),Z5836,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z547 107),Z3860,Z7246,(R u107 Z547 107)⟩,⟨Z1415,Z4894,Z1415,Z1415⟩,⟨(R u107 Z2226 107),(R (R Z5438 u86 86) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),Z6334,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4210 u79 79) u93 93),(R Z7467 u128 128),(R (R Z931 u86 86) u90 90)⟩,⟨(R u16 Z1631 16),Z4998,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5578 u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6723 u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z172,Z3506,(R Z6941 u70 70),Z172⟩,⟨Z1105,(R Z4588 u96 96),Z7633,Z1105⟩,⟨Z1956,(R (R Z5235 u79 79) u90 90),Z1956,Z1956⟩,⟨Z2651,(R Z5753 u96 96),Z2651,Z2651⟩⟩,⟨⟨(R u16 Z361 16),Z3707,Z7071,(R u16 Z361 16)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4804 u86 86),Z7821,(R (R Z1302 u90 90) u93 93)⟩,⟨Z2080,(R Z5335 u87 87),Z2080,Z2080⟩,⟨Z2818,Z5867,Z2818,Z2818⟩⟩,⟨⟨Z606,Z3974,(R Z7289 u128 128),Z606⟩,⟨Z1432,(R Z4931 u79 79),Z1432,Z1432⟩,⟨(R u43 Z2243 43),(R Z5473 u86 86),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u62 62),Z6422,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z986,(R Z4244 u79 79),(R Z7488 u128 128),Z986⟩,⟨Z1755,(R Z5017 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R (R Z5611 u90 90) u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3252,Z6783,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,Z6833,(R u65 Z30 65)⟩,⟨Z1009,(R Z4392 u87 87),(R Z7545 u128 128),Z1009⟩,⟨(R u107 Z1819 107),Z5041,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R (R Z5653 u93 93) u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R Z6971 u70 70),(R u1 Z195 1)⟩,⟨Z1163,Z4696,Z7689,Z1163⟩,⟨Z2018,(R (R Z5261 u79 79) u93 93),Z2018,Z2018⟩,⟨Z2675,(R Z5776 u96 96),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z3764,Z7192,(R u65 Z434 65)⟩,⟨Z1365,Z4843,Z1365,Z1365⟩,⟨Z2100,Z5384,Z2100,Z2100⟩,⟨Z2852,(R Z6072 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z784 16),(R Z4062 u86 86),Z7428,(R u16 Z784 16)⟩,⟨Z1572,(R Z4957 u86 86),Z1572,Z1572⟩,⟨(R u45 Z2297 45),(R Z5505 u86 86),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3044 107),Z6562,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,Z6869,(R u65 Z65 65)⟩,⟨Z1031,(R Z4452 u90 90),Z7586,Z1031⟩,⟨Z1863,(R Z5204 u79 79),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z5693,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3615,(R Z6993 u70 70),Z300⟩,⟨Z1209,Z4744,Z7728,Z1209⟩,⟨Z2049,(R Z5279 u79 79),Z2049,Z2049⟩,⟨(R u113 Z2720 113),Z5811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3827,(R Z7226 u128 128),(R u78 Z498 78)⟩,⟨Z1398,Z4871,Z1398,Z1398⟩,⟨(R Z2202 u110 110),(R (R Z5423 u86 86) u87 87),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2876,Z6298,Z2876,Z2876⟩⟩,⟨⟨Z883,Z4112,Z7447,Z883⟩,⟨Z1588,(R (R Z4980 u90 90) u93 93),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z5547 u87 87) u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z6670 u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z6910 u70 70),(R u65 Z130 65)⟩,⟨Z1064,(R Z4564 u96 96),Z7614,Z1064⟩,⟨(R u45 Z1899 45),(R (R (R Z5222 u79 79) u87 87) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,(R Z5727 u93 93),Z2626,Z2626⟩⟩,⟨⟨(R Z348 u79 79),Z3672,(R Z7025 u70 70),(R Z348 u79 79)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z4778 u79 79),Z7797,(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2065,(R Z5300 u79 79),Z2065,Z2065⟩,⟨(R Z2783 u86 86),Z5844,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z559 u79 79),Z3864,Z7253,(R Z559 u79 79)⟩,⟨Z1419,Z4900,Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R (R Z5444 u86 86) u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z6344,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z936,(R Z4218 u79 79),(R Z7473 u128 128),Z936⟩,⟨Z1643,(R Z5003 u93 93),Z1643,Z1643⟩,⟨(R u16 Z2450 16),(R Z5585 u87 87),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u109 Z3145 109),(R (R Z6730 u70 70) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z177,Z3521,(R (R Z6945 u70 70) u128 128),Z177⟩,⟨Z1114,Z4602,(R Z7642 u128 128),Z1114⟩,⟨Z1965,(R (R Z5239 u79 79) u90 90),Z1965,Z1965⟩,⟨Z2659,(R Z5757 u96 96),Z2659,Z2659⟩⟩,⟨⟨(R u16 Z367 16),Z3713,Z7095,(R u16 Z367 16)⟩,⟨Z1309,(R Z4809 u86 86),(R Z7832 u128 128),Z1309⟩,⟨Z2084,(R Z5349 u90 90),Z2084,Z2084⟩,⟨Z2830,Z5978,Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),(R Z3996 u87 87),Z7403,(R Z613 u80 80)⟩,⟨Z1437,(R Z4936 u79 79),Z1437,Z1437⟩,⟨(R u43 Z2247 43),(R Z5478 u86 86),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z2983 126),Z6436,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z991,(R Z4276 u96 96),Z7499,Z991⟩,⟨Z1770,Z5022,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z5616 u90 90) u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),Z6788,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3271,Z6801,(R u65 Z19 65)⟩,⟨Z997,(R (R Z4331 u86 86) u96 96),Z7514,Z997⟩,⟨Z1778,Z5028,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z5628 u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,Z3538,(R Z6955 u70 70),Z184⟩,⟨Z1151,Z4628,(R Z7651 u128 128),Z1151⟩,⟨Z1975,(R (R Z5244 u79 79) u90 90),Z1975,Z1975⟩,⟨Z2664,(R Z5763 u96 96),Z2664,Z2664⟩⟩,⟨⟨Z385,Z3733,Z7110,Z385⟩,⟨Z1317,(R Z4818 u87 87),(R Z7842 u128 128),Z1317⟩,⟨Z2089,(R Z5365 u93 93),Z2089,Z2089⟩,⟨(R Z2838 u87 87),Z6014,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z618,Z4016,Z7413,Z618⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z4942 u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2269 107),(R Z5487 u86 86),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z6448 u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z6844,(R u1 Z36 1)⟩,⟨Z1019,(R Z4406 u87 87),Z7568,Z1019⟩,⟨Z1840,Z5047,Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z5664 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,(R Z6977 u70 70),(R u65 Z233 65)⟩,⟨Z1168,Z4712,(R Z7696 u128 128),Z1168⟩,⟨Z2026,(R (R Z5267 u79 79) u93 93),Z2026,Z2026⟩,⟨Z2680,(R Z5783 u96 96),Z2680,Z2680⟩⟩,⟨⟨Z463,Z3793,(R Z7201 u128 128),Z463⟩,⟨Z1385,(R Z4854 u93 93),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5396,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2858,(R Z6088 u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z795 16),(R Z4082 u96 96),(R Z7433 u128 128),(R u16 Z795 16)⟩,⟨Z1577,(R Z4962 u86 86),Z1577,Z1577⟩,⟨(R u45 Z2307 45),(R (R Z5521 u87 87) u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3063,Z6616,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R Z6877 u128 128),(R u1 Z89 1)⟩,⟨Z1038,Z4494,Z7593,Z1038⟩,⟨Z1879,(R (R Z5210 u79 79) u86 86),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R (R Z5709 u93 93) u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z3620,(R Z6999 u70 70),Z315⟩,⟨Z1214,Z4750,Z7746,Z1214⟩,⟨Z2054,(R Z5286 u79 79),Z2054,Z2054⟩,⟨Z2750,Z5825,Z2750,Z2750⟩⟩,⟨⟨(R u43 Z519 43),Z3842,Z7234,(R u43 Z519 43)⟩,⟨Z1408,Z4882,Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R (R Z5428 u86 86) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),Z6308,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z904,(R (R Z4196 u79 79) u86 86),(R Z7452 u128 128),Z904⟩,⟨Z1597,(R Z4985 u90 90),Z1597,Z1597⟩,⟨(R u45 Z2330 45),(R Z5561 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3101 u128 128),(R Z6712 u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R Z6933 u70 70),Z161⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4573 u96 96),Z7623,(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 Z1931 109),(R (R Z5227 u79 79) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2642,(R Z5738 u93 93),Z2642,Z2642⟩⟩,⟨⟨Z353,Z3682,(R Z7032 u70 70),Z353⟩,⟨Z1255,(R Z4789 u96 96),Z7808,Z1255⟩,⟨Z2072,(R Z5307 u79 79),Z2072,Z2072⟩,⟨Z2797,Z5854,Z2797,Z2797⟩⟩,⟨⟨Z579,Z3881,Z7268,Z579⟩,⟨Z1425,(R (R Z4924 u79 79) u90 90),Z1425,Z1425⟩,⟨(R u107 Z2236 107),(R (R Z5465 u86 86) u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2960,(R Z6398 u128 128),Z2960,Z2960⟩⟩,⟨⟨Z959,(R Z4230 u79 79),Z7479,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5008 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z5595 u90 90),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3211,Z6756,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3281,Z6814,(R u65 Z23 65)⟩,⟨Z1001,(R Z4350 u86 86),Z7527,Z1001⟩,⟨Z1782,Z5032,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z5635 u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z188,Z3546,(R Z6961 u70 70),Z188⟩,⟨Z1156,Z4640,Z7678,Z1156⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5253 u79 79),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2668,(R Z5768 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3756,Z7152,(R (R Z401 u70 70) u80 80)⟩,⟨Z1327,(R (R Z4828 u90 90) u96 96),(R Z7848 u128 128),Z1327⟩,⟨Z2093,(R Z5375 u96 96),Z2093,Z2093⟩,⟨Z2842,(R Z6044 u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4030,Z7418,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u96 96),Z4948,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u107 Z2273 107),(R Z5494 u86 86),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3028 107),Z6504,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z6857,(R u1 Z41 1)⟩,⟨Z1023,(R Z4420 u87 87),Z7574,Z1023⟩,⟨Z1849,Z5053,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z5668 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3593,(R Z6982 u70 70),Z251⟩,⟨Z1201,(R Z4736 u86 86),Z7710,Z1201⟩,⟨Z2038,(R (R Z5271 u79 79) u96 96),Z2038,Z2038⟩,⟨(R u49 Z2694 49),Z5792,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z479,Z3800,Z7216,Z479⟩,⟨Z1390,(R Z4862 u96 96),Z1390,Z1390⟩,⟨Z2175,Z5409,Z2175,Z2175⟩,⟨Z2864,Z6130,Z2864,Z2864⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4092,Z7438,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,(R Z4970 u87 87),Z1581,Z1581⟩,⟨(R u45 Z2312 45),(R (R Z5537 u87 87) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3073,Z6634,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z6902 u70 70),(R u65 Z116 65)⟩,⟨Z1042,(R Z4524 u93 93),Z7606,Z1042⟩,⟨Z1886,(R (R Z5214 u79 79) u86 86),Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R (R Z5713 u93 93) u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,Z3639,(R Z7013 u70 70),Z321⟩,⟨Z1218,(R (R Z4771 u79 79) u90 90),Z7757,Z1218⟩,⟨Z2058,(R Z5291 u79 79),Z2058,Z2058⟩,⟨(R Z2759 u62 62),Z5831,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z531 43),Z3854,Z7240,(R u43 Z531 43)⟩,⟨Z1412,Z4890,Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R (R Z5434 u86 86) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u128 128),Z6320,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4204 u79 79) u90 90),Z7464,Z908⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96),(R Z4990 u90 90),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5568 u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R Z6719 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z165,Z3498,(R Z6938 u70 70),Z165⟩,⟨Z1099,(R Z4578 u96 96),(R Z7629 u128 128),Z1099⟩,⟨Z1944,(R (R Z5231 u79 79) u87 87),Z1944,Z1944⟩,⟨Z2648,(R Z5746 u93 93),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z358 16),Z3688,Z7038,(R u16 Z358 16)⟩,⟨Z1278,Z4796,(R Z7816 u128 128),Z1278⟩,⟨Z2077,(R (R Z5317 u86 86) u96 96),Z2077,Z2077⟩,⟨Z2810,Z5861,Z2810,Z2810⟩⟩,⟨⟨Z594,Z3885,Z7281,Z594⟩,⟨Z1429,(R Z4928 u79 79),Z1429,Z1429⟩,⟨(R u107 Z2240 107),(R (R Z5469 u86 86) u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2968 u62 62),Z6410,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4238 u79 79),(R Z7485 u128 128),(R Z983 u87 87)⟩,⟨Z1731,(R Z5014 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R (R Z5608 u90 90) u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3235,Z6780,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z6823,(R u65 Z27 65)⟩,⟨Z1005,(R Z4386 u87 87),Z7541,Z1005⟩,⟨(R u43 Z1793 43),Z5037,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),(R Z5646 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z192,Z3570,(R Z6967 u70 70),Z192⟩,⟨Z1160,Z4676,Z7683,Z1160⟩,⟨Z2006,(R (R (R Z5258 u79 79) u93 93) u96 96),Z2006,Z2006⟩,⟨Z2672,(R Z5773 u96 96),Z2672,Z2672⟩⟩,⟨⟨Z406,Z3761,Z7189,Z406⟩,⟨(R Z1333 u30 30),(R Z4834 u90 90),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2097,(R Z5379 u96 96),Z2097,Z2097⟩,⟨Z2848,(R Z6056 u70 70),Z2848,Z2848⟩⟩,⟨⟨Z750,Z4048,Z7423,Z750⟩,⟨(R Z1488 u30 30),(R (R Z4953 u86 86) u90 90),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2277 107),(R Z5500 u86 86),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),Z6540,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z6863,(R u1 Z45 1)⟩,⟨Z1028,(R Z4440 u90 90),Z7580,Z1028⟩,⟨Z1858,(R (R Z5198 u79 79) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z5682,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3606,(R Z6988 u70 70),(R Z269 u14 14)⟩,⟨Z1205,(R Z4741 u96 96),(R Z7722 u128 128),Z1205⟩,⟨Z2046,(R (R Z5276 u79 79) u96 96),Z2046,Z2046⟩,⟨(R u113 Z2714 113),Z5807,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z3823,Z7222,Z489⟩,⟨Z1394,(R Z4867 u96 96),Z1394,Z1394⟩,⟨Z2179,(R (R (R Z5418 u86 86) u87 87) u90 90),Z2179,Z2179⟩,⟨Z2869,Z6182,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4103,(R Z7443 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,(R Z4976 u87 87),Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R (R Z5544 u87 87) u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3077,Z6654,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z6906 u70 70),(R u65 Z126 65)⟩,⟨Z1056,(R Z4556 u96 96),Z7610,Z1056⟩,⟨Z1890,(R (R Z5218 u79 79) u86 86),Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z5720 u93 93),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3654,(R (R Z7021 u70 70) u128 128),Z330⟩,⟨Z1223,(R Z4775 u79 79),Z7764,Z1223⟩,⟨Z2062,(R Z5295 u79 79),Z2062,Z2062⟩,⟨Z2772,Z5838,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z548 107),Z3861,(R Z7247 u128 128),(R u107 Z548 107)⟩,⟨Z1416,Z4895,Z1416,Z1416⟩,⟨(R u107 Z2227 107),(R (R Z5439 u86 86) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2921 113),Z6336,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4212 u79 79) u93 93),Z7468,(R Z932 u86 86)⟩,⟨Z1632,Z4999,Z1632,Z1632⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5580 u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6724 u70 70),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z173,Z3512,(R Z6942 u70 70),Z173⟩,⟨Z1107,Z4592,Z7635,Z1107⟩,⟨Z1959,(R (R (R Z5236 u79 79) u90 90) u93 93),Z1959,Z1959⟩,⟨Z2652,(R Z5754 u96 96),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z364 16),Z3708,Z7072,(R u16 Z364 16)⟩,⟨(R Z1304 u90 90),(R Z4805 u86 86),(R Z7822 u128 128),(R Z1304 u90 90)⟩,⟨Z2081,(R (R Z5342 u90 90) u96 96),Z2081,Z2081⟩,⟨Z2819,Z5870,Z2819,Z2819⟩⟩,⟨⟨Z607,Z3976,(R Z7292 u128 128),Z607⟩,⟨Z1433,(R Z4932 u79 79),Z1433,Z1433⟩,⟨(R u43 Z2244 43),(R Z5475 u86 86),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z2973 126),Z6426,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4250 u79 79),Z7489,(R Z988 u87 87)⟩,⟨Z1756,(R Z5018 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R Z5612 u90 90) u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,Z6785,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,Z6837,(R u65 Z31 65)⟩,⟨Z1010,(R Z4398 u87 87),Z7552,Z1010⟩,⟨(R u107 Z1827 107),Z5042,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z5658 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3577,(R Z6972 u70 70),(R u1 Z200 1)⟩,⟨Z1164,Z4698,Z7690,Z1164⟩,⟨Z2020,(R (R Z5262 u79 79) u93 93),Z2020,Z2020⟩,⟨Z2676,(R Z5778 u96 96),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z440 65),Z3765,Z7194,(R u65 Z440 65)⟩,⟨Z1371,Z4844,Z1371,Z1371⟩,⟨Z2101,Z5385,Z2101,Z2101⟩,⟨Z2853,(R Z6074 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z785 16),(R Z4064 u86 86),Z7429,(R u16 Z785 16)⟩,⟨Z1573,(R Z4958 u86 86),Z1573,Z1573⟩,⟨(R u45 Z2298 45),(R Z5507 u86 86),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3045 107),(R Z6566 u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z6870,(R u65 Z69 65)⟩,⟨Z1032,(R Z4456 u90 90),(R Z7587 u128 128),Z1032⟩,⟨Z1866,(R Z5205 u79 79),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z5698,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3616,(R Z6994 u70 70),Z308⟩,⟨Z1210,Z4745,(R Z7729 u128 128),Z1210⟩,⟨Z2050,(R Z5280 u79 79),Z2050,Z2050⟩,⟨(R u113 Z2725 113),Z5815,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z500,Z3828,Z7227,Z500⟩,⟨Z1399,Z4872,Z1399,Z1399⟩,⟨(R Z2203 u110 110),(R (R Z5424 u86 86) u87 87),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2878,Z6300,Z2878,Z2878⟩⟩,⟨⟨Z894,Z4120,Z7448,Z894⟩,⟨Z1589,(R (R Z4981 u90 90) u96 96),Z1589,Z1589⟩,⟨(R u109 Z2325 109),(R (R Z5548 u87 87) u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3094,(R Z6686 u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R Z6913 u70 70),Z139⟩,⟨Z1065,(R Z4566 u96 96),(R Z7617 u128 128),Z1065⟩,⟨(R u109 Z1918 109),(R (R Z5223 u79 79) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R Z5728 u93 93),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z3674,(R (R Z7026 u70 70) u128 128),(R Z349 u87 87)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R Z4779 u79 79),Z7798,(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2066,(R Z5302 u79 79),Z2066,Z2066⟩,⟨Z2787,Z5846,Z2787,Z2787⟩⟩,⟨⟨Z565,Z3866,Z7255,Z565⟩,⟨Z1420,Z4902,Z1420,Z1420⟩,⟨(R u107 Z2232 107),(R Z5449 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z6346 u128 128),Z2942,Z2942⟩⟩,⟨⟨Z941,(R Z4220 u79 79),Z7474,Z941⟩,⟨(R u16 Z1644 16),(R Z5004 u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u16 Z2455 16),(R (R Z5587 u90 90) u93 93),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z6736,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨Z178,Z3525,(R Z6947 u70 70),Z178⟩,⟨(R Z1116 u30 30),Z4604,Z7644,(R Z1116 u30 30)⟩,⟨Z1966,(R (R Z5240 u79 79) u90 90),Z1966,Z1966⟩,⟨Z2660,(R Z5758 u96 96),Z2660,Z2660⟩⟩,⟨⟨(R u16 Z368 16),Z3715,Z7097,(R u16 Z368 16)⟩,⟨Z1310,(R Z4810 u86 86),Z7834,Z1310⟩,⟨Z2085,(R Z5353 u96 96),Z2085,Z2085⟩,⟨Z2834,Z6002,Z2834,Z2834⟩⟩,⟨⟨(R Z614 u80 80),(R Z3998 u90 90),Z7406,(R Z614 u80 80)⟩,⟨Z1447,(R Z4937 u86 86),Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R Z5480 u86 86),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z2984 126),Z6438,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z992,Z4294,(R Z7500 u128 128),Z992⟩,⟨Z1771,Z5023,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z5620 u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),(R Z6792 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35632 ok35632)
