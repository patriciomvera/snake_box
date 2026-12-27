import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526956208386795044880) (lf 57349) (lf 57349)) (node (lf 1324114369164148775) (lf 136352327729216) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1035941177416278150) (lf 846754800640425998) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16846282987)) (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723173) (lf 950352989795991572) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 1044938478381236284) (lf 44535523156041) (lf 44535523156041)) (lf 1117027413064843444)) (node (node (lf 44531361898509) (lf 112160789856286) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 97862910869554) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 7010609518202224869418) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 10330573028832560988168) (lf 116561655005256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12886450356) (lf 765699906978791436) (lf 12886450356) (lf 12886450356)) (lf 1990887) (lf 3227973))) (node (node (node (lf 1409359877) (lf 9150341744470226436112) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 136353133035596) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 801722100888240148) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906676909)) (node (node (lf 5033271307) (lf 100065759117336) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763674252) (lf 129757338665068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045589) (lf 855774093315014692) (lf 64327672045589) (lf 64327672045589)) (lf 66528306077753)) (node (node (lf 87970662170764) (lf 1376296) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 1062972120760156228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007691) (lf 1044938474622779440) (lf 1007691) (lf 1007691)) (lf 3408159)) (node (node (lf 156136825651220) (lf 1835104) (lf 156136825651220) (lf 156136825651220)) (node (lf 140200686117047) (lf 9002749775282748817420) (lf 140200686117047) (lf 140200686117047)) (lf 15638241477) (lf 3473749))) (node (node (node (lf 11074183301) (lf 9150449830861283524624) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1004392885984198664) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 765702107344224292) (lf 59928820162629) (lf 59928820162629)) (lf 15973843176)) (node (node (lf 42334217707533) (lf 113259898847256) (lf 42334217707533) (lf 42334217707533)) (node (lf 100067639189650) (lf 122606686961702) (lf 100067639189650) (lf 100067639189650)) (node (lf 729159) (lf 8707709969688055742500) (lf 729159) (lf 729159)) (lf 115457101795695841518534718)) (node (node (lf 99516071190675) (lf 9150485872852442087464) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 87970057420808) (lf 35737953558569) (lf 35737953558569)) (node (lf 794717) (lf 1044938474622779448) (lf 794717) (lf 794717)) (lf 3326247)) (node (node (lf 88521357598865) (lf 116560312827956) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362575929) (lf 846753699786522636) (lf 4362575929) (lf 4362575929)) (lf 16040911047) (lf 3178857))) (node (node (node (lf 13356032135) (lf 9372062961325334003728) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 122604942131212) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 1071950180540858410) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724918087124272316468)) (node (node (lf 43432789811215) (lf 139648580960286) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538930286629) (lf 1062965521945559082) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728663) (lf 8707709970787567370278) (lf 1728663) (lf 1728663)) (lf 3195139)) (node (node (lf 3691241495) (lf 112162266251316) (lf 3691241495) (lf 3691241495)) (node (lf 94300641436780481642561560) (lf 7231970428395444469768) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1843297) (lf 3506487)) (node (node (lf 10773132750418941878276) (lf 7527172407557188288576) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 112713432342661) (lf 7231979437793722482700) (lf 112713432342661) (lf 112713432342661)) (lf 15638241481) (lf 3195253)))) (node (node (node (node (lf 155655) (lf 6198817656675055681552) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 8265069196502723313736) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 87970862792724) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 1044957719029415956) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 747687701318516772) (lf 44535523123217) (lf 44535523123217)) (lf 16712130803)) (node (node (lf 26939175837705) (lf 123155906297886) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 127558314950712) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 8707709972986590625834) (lf 14564368585) (lf 14564368585)) (lf 3227925)) (node (node (lf 119307817394313) (lf 113263388508236) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 846764700271607820) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3408201))) (node (node (node (lf 2483134469) (lf 100065222246416) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 136353267253326) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 6936777493816350752788) (lf 1663051) (lf 1663051)) (lf 1648386740300103782)) (node (node (lf 10403029131) (lf 7822284261949826400280) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 122606552743972) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 1071946878650023972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521933528)) (node (node (lf 3422724115) (lf 7822230227550390878248) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 1071984269629177960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 882809985133166640) (lf 1810635) (lf 1810635)) (lf 3522847)) (node (node (lf 1288081172555022350) (lf 7527091336166825705524) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139650863194294) (lf 765688905688498188) (lf 139650863194294) (lf 139650863194294)) (lf 15906676901) (lf 3424599))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (node (lf 127554691580068) (lf 1004406080123928584) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 1044925284241702948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1949928)) (node (node (lf 112709673787531) (lf 123155503644696) (lf 112709673787531) (lf 112709673787531)) (node (lf 133053122240658) (lf 1004407181648838694) (lf 133053122240658) (lf 133053122240658)) (node (lf 679959) (lf 91263223595046) (lf 679959) (lf 679959)) (lf 140204310388927)) (node (node (lf 117108257235077) (lf 112161460944936) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136281) (lf 738665111048454152) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305045) (lf 882809985133166648) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 123705863954577) (lf 7379562420672666271798) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421857) (lf 1062926485121531916) (lf 106115691421857) (lf 106115691421857)) (lf 9076870068535266164902) (lf 3342697))) (node (node (node (lf 40134926016521) (lf 7084261376612771282968) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 1004410478438940684) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 103364830920752) (lf 61028197556295) (lf 61028197556295)) (lf 136905641320661)) (node (node (lf 113809185431691) (lf 7379517371482252951582) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 122607492284464) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 93462246850602) (lf 2023623) (lf 2023623)) (lf 3293443)) (node (node (lf 12282175639) (lf 136351522422836) (lf 12282175639) (lf 12282175639)) (node (lf 8254890027) (lf 8781496930589865377800) (lf 8254890027) (lf 8254890027)) (lf 1013431976714764448) (lf 3326265)) (node (node (lf 99517413531813) (lf 9150485886046581620800) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 87970460073998) (lf 117111747289221) (lf 117111747289221)) (lf 16712016073) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 86871082516496) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 123158724870216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 6567779561946705330196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13429720636300764741676)) (node (node (lf 7379382255801213173892) (lf 6715425574329711493144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 116009886548010) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 8560036937906308562980) (lf 53331750395921) (lf 53331750395921)) (lf 17114783987)) (node (node (lf 10035244958226898321416) (lf 9150359772062875484200) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098977826827436180) (lf 1044951124644003900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 97860293378096) (lf 16711950553) (lf 16711950553)) (lf 3424537)) (node (node (lf 972865490711134344) (lf 123159127523406) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356211743) (lf 1062937482385784844) (lf 35738356211743) (lf 35738356211743)) (lf 7852630117) (lf 3457357))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 139652204838996) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 81369229623316) (lf 13758980235) (lf 13758980235)) (lf 16040943823)) (node (node (lf 11476787339) (lf 8265042148516679974936) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227708629008) (lf 1004406082002976804) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705007206549) (lf 9002812838871671652388) (lf 134705007206549) (lf 134705007206549)) (lf 136905708339416)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 630578717843881992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 7010609522600271380530) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 88521357615247) (lf 7822284277342989189172) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796011678) (lf 7010528436916257636364) (lf 139650796011678) (lf 139650796011678)) (lf 1892455) (lf 3490139))) (node (node (node (lf 9597689991) (lf 112159850332176) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966025822218) (lf 74773166686216) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 130306960629957) (lf 93469226172458) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691)) (node (node (lf 774698310208405636) (lf 7084306415907579953182) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 116009885696042) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 6936777503711955402790) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148553160883421374)) (node (node (lf 954846693886673028) (lf 139649252048936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279119897) (lf 6936741458422261956616) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 8707746011679214305340) (lf 794719) (lf 794719)) (lf 3260721)) (node (node (lf 123708011454617) (lf 109963377180726) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953551008) (lf 1062926485121597452) (lf 12953551008) (lf 12953551008)) (lf 13282196222757367775272) (lf 3260781))) (node (node (node (lf 79791760605864921497911300) (lf 9150296712871999160344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 1004392886386851854) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 130852622024752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905641205941)) (node (node (lf 7600770206283894702214) (lf 7527136360068471586846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299797) (lf 122608297689136) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 93463857463338) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 12282224791) (lf 116560447045686) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 1071931485487497224) (lf 1548349) (lf 1548349)) (lf 876645) (lf 3506491)) (node (node (lf 125906229502117) (lf 9150503900445091135552) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 6936723447322287325198) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9150634525732254580904) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 7084306408210998558736) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 9150512914241415659596) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 9002749779680795328532) (lf 128106595131529) (lf 128106595131529)) (lf 15906726093)) (node (node (lf 7379454317793767399556) (lf 7600869289869380583448) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 122608164274236) (lf 130304812884109) (lf 130304812884109)) (node (lf 1745107) (lf 765702101975515172) (lf 1745107) (lf 1745107)) (lf 16577781943)) (node (node (lf 88520417992841) (lf 109962437656616) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339772796967) (lf 122608297836606) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 127550328602672) (lf 16711884953) (lf 16711884953)) (lf 3473693)) (node (node (lf 86871821664394) (lf 123159530176596) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341879) (lf 6936714439023520940044) (lf 8523341879) (lf 8523341879)) (lf 7852564517) (lf 3211601))) (node (node (node (lf 13221568645) (lf 7379517363785671557136) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 139654620758136) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679437) (lf 9002857866071852417044) (lf 1679437) (lf 1679437)) (lf 140203773485263)) (node (node (lf 7453250302387237781643) (lf 9150503878454858579992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1062972118612672548) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1098968476816965668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816755)) (node (node (lf 5704458261) (lf 105564391079976) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558581) (lf 639585919246123016) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056347) (lf 9002857882564526833714) (lf 2056347) (lf 2056347)) (lf 3211559)) (node (node (lf 8191075032088930599054) (lf 9150503893848021368884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 8707628891700623392780) (lf 35738356228145) (lf 35738356228145)) (lf 16040927463) (lf 3408225))) (node (node (node (lf 10134610055) (lf 113259361976336) (lf 10134610055) (lf 10134610055)) (node (lf 128654404575370) (lf 1004384090159480844) (lf 128654404575370) (lf 128654404575370)) (node (lf 1062970472097464516) (lf 882798996190953514) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16846315699)) (node (node (lf 918828891447050372) (lf 98966650126366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325524299827) (lf 950367284923760682) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023641) (lf 1044926379994841126) (lf 2023641) (lf 2023641)) (lf 8523620417)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 6936777487219280986120) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 1071960072789819452) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 1008911880453079192) (lf 116560447045686) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940565910847266820) (lf 8560136003903971360780) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257833) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 6715371531134182948888) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350157) (lf 950362884998135822) (lf 33538393350157) (lf 33538393350157)) (node (lf 999912930287337614) (lf 127554087092280) (lf 999912930287337614) (lf 999912930287337614)) (lf 1117027414004498612)) (node (node (lf 927828394254614662) (lf 9150485867354883948574) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995733) (lf 127558314950704) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385241) (lf 1098971775351783466) (lf 5973385241) (lf 5973385241)) (lf 3195149)) (node (node (lf 31337759285257) (lf 123158187999296) (lf 31337759285257) (lf 31337759285257)) (node (lf 499757) (lf 720657313635139596) (lf 499757) (lf 499757)) (lf 1892581) (lf 3408193)) (node (node (lf 1026919682362613892) (lf 113262583201856) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893181639) (lf 1044913185855242254) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 9150269686876188377104) (lf 90117) (lf 90117)) (node (lf 1324114368224616454) (lf 9372062987713613070400) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1646665) (lf 8560136005003482988558) (lf 1646665) (lf 1646665)) (lf 16040943819)) (node (node (lf 92918464454789) (lf 6641602569237720039448) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 1004396185324437524) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1071960076145508412) (lf 53331750412365) (lf 53331750412365)) (lf 8523817079)) (node (node (lf 26939175854089) (lf 9150512888952648220702) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 116011093688376) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973286937) (lf 7231970447087142141994) (lf 5973286937) (lf 5973286937)) (lf 3375377)) (node (node (lf 10330573028832560971784) (lf 136352864600136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12886450348) (lf 87970325856268) (lf 12886450348) (lf 12886450348)) (lf 1990891) (lf 3260741))) (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 139651667968076) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 81367618945044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906480301)) (node (node (lf 2885804043) (lf 7379562404179991855128) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763625100) (lf 1004393987374891044) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 90165322580004) (lf 64327135043605) (lf 64327135043605)) (lf 8121032761)) (node (node (lf 87970662170760) (lf 139649252048936) (lf 87970662170760) (lf 87970662170760)) (node (lf 105015642841255) (lf 127558314950736) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844770111562) (lf 1062952873400696880) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3440927)) (node (node (lf 156136825651212) (lf 139653010145376) (lf 156136825651212) (lf 156136825651212)) (node (lf 140200686117023) (lf 6272640659568023879692) (lf 140200686117023) (lf 140200686117023)) (lf 15638241445) (lf 3490133))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 950352988990685192) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 90170691289124) (lf 44535388872717) (lf 44535388872717)) (lf 15973843176)) (node (node (lf 5167751181) (lf 9150539907251877609496) (lf 5167751181) (lf 5167751181)) (node (lf 133053122248883) (lf 122606687027238) (lf 133053122248883) (lf 133053122248883)) (node (lf 974937) (lf 8781496945983028166692) (lf 974937) (lf 974937)) (lf 140204578889967)) (node (node (lf 117108257235091) (lf 109962437656616) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 87970057486344) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 1062952873400696888) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575921) (lf 855760899175481356) (lf 4362575921) (lf 4362575921)) (lf 16040911015) (lf 3211625))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 122604942196748) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 1098971778305130538) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 112434528969722038816768052)) (node (node (lf 9961376916589078724614) (lf 6715425577628246376478) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538930286613) (lf 1071972721200316458) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827015) (lf 8781496947082539794470) (lf 1827015) (lf 1827015)) (lf 3219847)) (node (node (lf 10268893331) (lf 113261777895476) (lf 10268893331) (lf 10268893331)) (node (lf 4228358195) (lf 846751502105542664) (lf 4228358195) (lf 4228358195)) (lf 12986944728738600517712) (lf 3178809)) (node (node (lf 10773348927599370633253) (lf 7600959383852160712768) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 125908377215173) (lf 8707718963693170966540) (lf 125908377215173) (lf 125908377215173)) (lf 15638241449) (lf 3228021)))) (node (node (node (node (lf 155659) (lf 86871082516496) (lf 155659) (lf 155659)) (node (lf 100066833784966) (lf 9150512912042392404040) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729796874249) (lf 846764700808478740) (lf 57729796874249) (lf 57729796874249)) (lf 9224444023324234301610)) (node (node (lf 110512261177481) (lf 112160387203096) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 1062972117538930708) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 747687701855387684) (lf 53331750412305) (lf 53331750412305)) (lf 17114800375)) (node (node (lf 44531361882121) (lf 136350046027806) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 129757338239032) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711885013) (lf 8781496949281563050026) (lf 16711885013) (lf 16711885013)) (lf 3277077)) (node (node (lf 720660063086346376) (lf 136353133035596) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592311) (lf 882793497290637324) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 3424585))) (node (node (node (lf 4630618117) (lf 109960827043856) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 139651802185806) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 801722102901522452) (lf 5302231115) (lf 5302231115)) (lf 1648386740300103758)) (node (node (lf 11476770955) (lf 9150449835259330035736) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 1004400584444756004) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007239381) (lf 1098968476816900132) (lf 134705007239381) (lf 134705007239381)) (lf 136905708437736)) (node (node (lf 10403094675) (lf 9150395800859894513704) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1099008066416705644) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 846774590507515954) (lf 2056413) (lf 2056413)) (lf 3178789)) (node (node (lf 1288081174635470870) (lf 100067638165556) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1144019871287656606) (lf 6567806579146423091212) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16443547845) (lf 3539287))) (node (node (node (lf 1006706695) (lf 9371846788543219826704) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1004407179635572744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1062939682751217700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1933544)) (node (node (lf 112711552835723) (lf 136349643374616) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 116009885630506) (lf 1482805) (lf 1482805)) (node (lf 778311) (lf 846767993437683750) (lf 778311) (lf 778311)) (lf 1148555360443678942)) (node (node (lf 117110136316053) (lf 113260972589096) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 6936723444023752441864) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 8707718990081450033212) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 123708011454623) (lf 7527136373262611120182) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953567420) (lf 1098955282677366796) (lf 12953567420) (lf 12953567420)) (lf 1908841) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 7379409281792660979736) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 1044957718492545036) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 107762877497392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905641320629)) (node (node (lf 113810124972175) (lf 100066161770526) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864341) (lf 14965735472) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 846770192460939306) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 10671546515) (lf 1474612) (lf 10671546515) (lf 10671546515)) (node (lf 4228276267) (lf 882780299124572168) (lf 4228276267) (lf 4228276267)) (lf 123709958095008) (lf 3359035)) (node (node (lf 125905692598437) (lf 109964048269376) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964864197) (lf 846764700405825550) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16712016041) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 136352864600136) (lf 126456052375686) (lf 126456052375686)) (node (lf 99135754527527676485861384) (lf 738671706507608084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1639370194860736556)) (node (node (lf 7379454313395251101828) (lf 7084360455804573614104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 122606956314666) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 765702099828031524) (lf 53331750363153) (lf 53331750363153)) (lf 16577880247)) (node (node (lf 10035389073414974177288) (lf 94569274638376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 1044957721713770556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 846774590507466800) (lf 15101272217) (lf 15101272217)) (lf 3375389)) (node (node (lf 972865490711117960) (lf 136353267253326) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956087) (lf 1098966279404814348) (lf 69823350956087) (lf 69823350956087)) (lf 7315693637) (lf 3359055))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 136354475212896) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 1044916484390191124) (lf 15772278987) (lf 15772278987)) (lf 17114718439)) (node (node (lf 13624270987) (lf 9150485864056349065240) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381414416) (lf 1004407181514620964) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470204565) (lf 846766893926121508) (lf 134704470204565) (lf 134704470204565)) (lf 136905574121688)) (node (node (lf 1220629) (lf 7379562412976084877352) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 6936606350433440595976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 846774591849726002) (lf 1728667) (lf 1728667)) (lf 3309861)) (node (node (lf 105014166282391) (lf 8265006135112823734324) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 7231889365801174908940) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3539291))) (node (node (node (lf 10134560903) (lf 9371864802941729341456) (lf 10134560903) (lf 10134560903)) (node (lf 11544125578) (lf 1044957718224109576) (lf 11544125578) (lf 11544125578)) (node (lf 121509793800333) (lf 801734202898137130) (lf 121509793800333) (lf 121509793800333)) (lf 16846332147)) (node (node (lf 918813498284261508) (lf 7379454321087469649950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864371) (lf 950362886877184042) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 801731998506172454) (lf 1777875) (lf 1777875)) (lf 9408965512754617893054)) (node (node (lf 954862087250813074) (lf 1409068) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953443865) (lf 765686708812726280) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 8781532987974186729532) (lf 778319) (lf 778319)) (lf 3309873)) (node (node (lf 123708011454609) (lf 9371846809433940754486) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 7010609501709550452748) (lf 1613893) (lf 1613893)) (lf 13282196222757233557544) (lf 3342701))) (node (node (node (lf 79791760605869319544422404) (lf 86871619387416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 950352989393338382) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532717199) (lf 134151156957232) (lf 131405532717199) (lf 131405532717199)) (lf 136905641074869)) (node (node (lf 927820697673220230) (lf 7822284265248361283614) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64324987297813) (lf 116011630624816) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1044928579018031146) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 12282159239) (lf 1490998) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 1098953083654373384) (lf 4362575925) (lf 4362575925)) (lf 876647) (lf 3522875)) (node (node (lf 810742502202318980) (lf 112163071557696) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1026937276964839556) (lf 6936741461720796839950) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925227) (lf 3359103)))) (node (node (node (node (lf 80273610948740) (lf 7379454313390888255504) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 6936723450620822208532) (lf 128107668906121) (lf 128107668906121)) (lf 15906726061)) (node (node (lf 1138699) (lf 7822230218754297856024) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 122608298491966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 8707628904894762926116) (lf 1990867) (lf 1990867)) (lf 2039929)) (node (node (lf 88520417976457) (lf 113260972589096) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638441930791) (lf 1044957721847988286) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 855787287454646320) (lf 761931) (lf 761931)) (lf 3490077)) (node (node (lf 4093812749) (lf 136353669906516) (lf 4093812749) (lf 4093812749)) (node (lf 8523341855) (lf 7010501415318493364236) (lf 8523341855) (lf 8523341855)) (lf 6778560549) (lf 3375445))) (node (node (node (lf 10000375941) (lf 9150404794865009737744) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1004379691844468744) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 882786896194338836) (lf 44535388921925) (lf 44535388921925)) (lf 140203773452495)) (node (node (lf 1155085) (lf 112160387203096) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1071979317867429924) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 7231970443788607258660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816747)) (node (node (lf 46732801155093) (lf 7527172394363048755240) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813353) (lf 6936642379230459625480) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 855787287454646328) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 112162266251316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592313) (lf 9002776796880513089548) (lf 4362592313) (lf 4362592313)) (lf 16577798375) (lf 3440993))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 15704875146) (lf 122606285062156) (lf 15704875146) (lf 15704875146)) (node (lf 990904631520952460) (lf 93469226434602) (lf 990904631520952460) (lf 990904631520952460)) (lf 9224480056519836713138)) (node (node (lf 918828891648401540) (lf 105563719991326) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 29140480991253) (lf 1004410480452206634) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 7231970444888118886438) (lf 1777815) (lf 1777815)) (lf 8120967233)) (node (node (lf 2080579607) (lf 9150503889449974857772) (lf 2080579607) (lf 2080579607)) (node (lf 94298575369917379513745432) (lf 801715505831755784) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827023) (lf 8781695117560772362300) (lf 1827023) (lf 1827023)) (lf 3506485)) (node (node (lf 1008911880453079184) (lf 123157516910646) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565911115702276) (lf 8707709956493916209164) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 136904835915977) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 7084306412609045069848) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 122605076611086) (lf 59927477755949) (lf 59927477755949)) (node (lf 1071978770998050958) (lf 134151156957240) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1117027414004367540)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 129757338239024) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288969) (lf 6936777505910978658346) (lf 6510288969) (lf 6510288969)) (lf 3244301)) (node (node (lf 10330428896601853558792) (lf 1572928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 6272559594774731063308) (lf 4362575925) (lf 4362575925)) (lf 1925349) (lf 3547567)) (node (node (lf 1026919682631049348) (lf 9150539929242110165056) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512007) (lf 6936777490517815869454) (lf 13490512007) (lf 13490512007)) (lf 16040960235) (lf 6198790635077291409424))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (node (lf 10847144912192706764806) (lf 139650862661696) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729796874309) (lf 765699907515662356) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787)) (node (node (lf 110510650499205) (lf 6715389545532692463640) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723149) (lf 122605479002132) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523155985) (lf 107762877595716) (lf 44535523155985) (lf 44535523155985)) (lf 8121147447)) (node (node (lf 44531361898505) (lf 113260301500446) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 122608163455032) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 846770193803214890) (lf 8120901657) (lf 8120901657)) (lf 3457297)) (node (node (lf 88520954929289) (lf 1638472) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685050028) (lf 801728703997820940) (lf 12685050028) (lf 12685050028)) (lf 133056612319460) (lf 3293509))) (node (node (node (lf 4630585349) (lf 9371702673355143708688) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 116562057658446) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874296258696) (lf 846758097833033748) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1067481769849749676)) (node (node (lf 5033517067) (lf 7527136356769936703512) (lf 5033517067) (lf 5033517067)) (node (lf 35737416605737) (lf 950352990869733412) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 1044925280483147812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775554793)) (node (node (lf 87970662154376) (lf 7379508369780556333096) (lf 87970662154376) (lf 87970662154376)) (node (lf 105015642841239) (lf 130856849883216) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827037) (lf 1071960072789655600) (lf 1827037) (lf 1827037)) (lf 3473695)) (node (node (lf 1279072875734794252) (lf 2031736) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140200551833759) (lf 747674507178983436) (lf 140200551833759) (lf 140200551833759)) (lf 16443613413) (lf 3539285))) (node (node (node (lf 13221798021) (lf 7527172381168909221904) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 122604673695752) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 90170691354660) (lf 59928820162573) (lf 59928820162573)) (lf 15973843176)) (node (node (lf 81000834017446539126980612) (lf 116558433779736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089971177462849682) (lf 950362886608748582) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 729111) (lf 9002857874867945439268) (lf 729111) (lf 729111)) (lf 140204578889919)) (node (node (lf 117110136283283) (lf 9371846801737359360040) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 1098966279136378888) (lf 66524816023607) (lf 66524816023607)) (node (lf 761941) (lf 1071960072789655608) (lf 761941) (lf 761941)) (lf 3195179)) (node (node (lf 123705863954585) (lf 136351522422836) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362543153) (lf 882782497342357516) (lf 4362543153) (lf 4362543153)) (lf 16577781927) (lf 3228009))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416811) (lf 950362884863918092) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523139599) (lf 97867272699952) (lf 44535523139599) (lf 44535523139599)) (lf 13724904574675183108148)) (node (node (lf 9961593089371192508422) (lf 9150395795362336374814) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325524332597) (lf 1098994318964588586) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023647) (lf 9002857875967457067046) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (node (lf 4228358187) (lf 8560136001704948105224) (lf 4228358187) (lf 4228358187)) (lf 123709958095064) (lf 3227961)) (node (node (lf 10773348923201055662084) (lf 7822320312737077985344) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 117111478853765) (lf 9003074034455920082956) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899593) (lf 3277173)))) (node (node (node (node (lf 1161938600137375748) (lf 6641539514444890226704) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052383911) (lf 113263120072776) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135754527527676485877828) (lf 855771900063236116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1941613)) (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059277) (lf 122606553661476) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 6936723459416915230756) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791)) (node (node (lf 44533509398541) (lf 139648580960286) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675319574692) (lf 130856849883192) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368537) (lf 9002857878166480322602) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 972865490711134356) (lf 1671244) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592287) (lf 87970326118412) (lf 4362592287) (lf 4362592287)) (lf 7047258181) (lf 3375437))) (node (node (node (lf 2483200005) (lf 112159850332176) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 9002812830075578630164) (lf 13893214411) (lf 13893214411)) (lf 1648386740300070990)) (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132547092496) (lf 122606552809508) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134705007206597) (lf 801730897383931940) (lf 134705007206597) (lf 134705007206597)) (lf 136905708437720)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 720652915320127496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 97861904039986) (lf 1810587) (lf 1810587)) (lf 3195173)) (node (node (lf 1288081174635470862) (lf 7379562419573154644020) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 139650863194270) (lf 765688906225369100) (lf 139650863194270) (lf 139650863194270)) (lf 16443547813) (lf 3359067))) (node (node (node (lf 2617319431) (lf 8265060158517142978576) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 74772361379848) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871749) (lf 91270202982438) (lf 130305886871749) (lf 130305886871749)) (lf 1990771)) (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538930286643) (lf 122606955397162) (lf 33538930286643) (lf 33538930286643)) (node (lf 581655) (lf 91264834207782) (lf 581655) (lf 581655)) (lf 1148555360443547838)) (node (node (lf 117110136283269) (lf 123156577386536) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 747672310303211528) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832804045) (lf 882808886426894396) (lf 14832804045) (lf 14832804045)) (lf 3211569)) (node (node (lf 106113677861009) (lf 7822284278442500816950) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115624304800) (lf 846753699786588172) (lf 106115624304800) (lf 106115624304800)) (lf 13282196222757368004648) (lf 3195245))) (node (node (node (lf 79790579942186610048679940) (lf 7526983234382605828120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 1099000914021089292) (lf 33538124898317) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 127554087092272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706483601589)) (node (node (lf 113810124955787) (lf 9371765731446508404766) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 116011093688368) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023575) (lf 855777391849898026) (lf 2023575) (lf 2023575)) (lf 3383707)) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357364871218) (lf 1044909887320621064) (lf 1414197357364871218) (lf 1414197357364871218)) (lf 123709958062240) (lf 3391803)) (node (node (lf 99517145063557) (lf 7600977398250670227520) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 738668407435853838) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638012073) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 6641584550441164013584) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 6936714443421567451156) (lf 110514274869385) (lf 110514274869385)) (lf 13429720636300764741676)) (node (node (lf 7379454317793297612932) (lf 7379508360984463310872) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 14966587440) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396576851988690042896) (lf 6936741473815424745508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 98967321215016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319459988) (lf 1062965523153518652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711885001) (lf 103358120001584) (lf 16711885001) (lf 16711885001)) (lf 3391773)) (node (node (lf 10671579283) (lf 1687630) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 6272631652368769122316) (lf 69823350956063) (lf 69823350956063)) (lf 7315693605) (lf 3457359))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 9372063005305799114848) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 1098959680723943444) (lf 13893197963) (lf 13893197963)) (lf 16040911055)) (node (node (lf 11476885643) (lf 109961363914776) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381381648) (lf 122606553006116) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406084) (lf 90165322645540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056315)) (node (node (lf 5704425491) (lf 7822284270745919422504) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974220062870) (lf 630578719991365640) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 8707709977384637136946) (lf 2056395) (lf 2056395)) (lf 3326245)) (node (node (lf 105014166282383) (lf 105565196386356) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 765688907835981836) (lf 35738356260921) (lf 35738356260921)) (lf 7047274535) (lf 3318163))) (node (node (node (lf 11208302727) (lf 8265069165716397735952) (lf 11208302727) (lf 11208302727)) (node (lf 15704883371) (lf 1062972116733624328) (lf 15704883371) (lf 15704883371)) (node (lf 130305886822541) (lf 93469226237994) (lf 130305886822541) (lf 130305886822541)) (lf 16443662515)) (node (node (lf 7527046280383705464964) (lf 92369580261406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661834789) (lf 1004406082405629994) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827033) (lf 846767993437749286) (lf 1827033) (lf 1827033)) (lf 8523817057)) (node (node (lf 954862087049461892) (lf 7527082324569524437036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 846751500763267080) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 1044938474622943292) (lf 1040479) (lf 1040479)) (lf 3162419)) (node (node (lf 864779649745617040) (lf 112162400469046) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 7231970430594467725324) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103) (lf 3162479))) (node (node (node (lf 79791760605869320014209030) (lf 9371657641756916432920) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 122605076348942) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 846774597218435122) (lf 131405532684431) (lf 131405532684431)) (lf 134705544077493)) (node (node (lf 927828394321764490) (lf 9150449838557864919070) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93091568025198314593337364) (lf 122608700391472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385289) (lf 1062942977795948586) (lf 5973385289) (lf 5973385289)) (lf 3293449)) (node (node (lf 6715326495144419672198) (lf 109964048269376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532541) (lf 720654015100207116) (lf 532541) (lf 532541)) (lf 942183) (lf 3350935)) (node (node (lf 1026919682631073957) (lf 8265069192104676802624) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 78069084061710) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 7527028265980833103888) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258756) (lf 765693303735009300) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307900154029)) (node (node (lf 1006739467) (lf 9150395792063801491480) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 122608701145156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 90163711967268) (lf 1728659) (lf 1728659)) (lf 8121131113)) (node (node (lf 720655664502898824) (lf 116559507521576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 1062972120357503038) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 882808885621522480) (lf 1007709) (lf 1007709)) (lf 3522845)) (node (node (lf 156134677839884) (lf 1736788) (lf 156134677839884) (lf 156134677839884)) (node (lf 69823216672799) (lf 8560027917512914272268) (lf 69823216672799) (lf 69823216672799)) (lf 15906709733) (lf 3391829))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 1004380791356112904) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921869) (lf 9002893894868871446548) (lf 44535388921869) (lf 44535388921869)) (lf 1144045712696983758)) (node (node (lf 3020038157) (lf 9371864807339775852568) (lf 3020038157) (lf 3020038157)) (node (lf 11289920813158069854226) (lf 1099000915631702052) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002017000365523092) (lf 846766895268331556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 5704687637) (lf 7600959370658021179432) (lf 5704687637) (lf 5704687637)) (node (lf 31339772813337) (lf 666607517010395144) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 882808885621522488) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 8191210140627843072142) (lf 113261777895476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592305) (lf 801717702841729036) (lf 4362592305) (lf 4362592305)) (lf 15638257863) (lf 3514795))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1004392886252634124) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1044928582776586282) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007157)) (node (node (lf 1171471) (lf 136350046027806) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 116009885892650) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 846767994779959334) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 3691192343) (lf 100067638165556) (lf 3691192343) (lf 3691192343)) (node (lf 94300641436780481776877608) (lf 846751500763332616) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2089183) (lf 9003074060844199149628) (lf 2089183) (lf 2089183)) (lf 3359031)) (node (node (lf 1008911880453030032) (lf 136351656640566) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747322053) (lf 8781496932788888633356) (lf 117111747322053) (lf 117111747322053)) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 7527028270378879615000) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 1044957718626762766) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998018190) (lf 855787294031331388) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9150688575524852891828)) (node (node (lf 9346855575561) (lf 9371846796239801221150) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 130856849883184) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 846770192461004842) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 139650862661696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 666609713886167052) (lf 4362575917) (lf 4362575917)) (lf 1990885) (lf 3178821)) (node (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 846754799298215950) (lf 15503843527) (lf 15503843527)) (lf 15906726091) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 90119) (lf 9371630615761105649680) (lf 90119) (lf 90119)) (node (lf 1324114369164140550) (lf 112163608428616) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535120437257) (lf 87970862727188) (lf 44535120437257) (lf 44535120437257)) (lf 16846250155)) (node (node (lf 92919001391241) (lf 98966247473176) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 122605479067668) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 127554087092304) (lf 53331750412361) (lf 53331750412361)) (lf 8523800631)) (node (node (lf 44533509398543) (lf 116558836432926) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460757) (lf 122608297689144) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 8560136020396645777450) (lf 15101272277) (lf 15101272277)) (lf 3178773)) (node (node (lf 88520954912905) (lf 139651399532616) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565801316524) (lf 87970325921804) (lf 105565801316524) (lf 105565801316524)) (lf 1876069) (lf 3342661))) (node (node (node (lf 1409392645) (lf 98965710602256) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 123159127523406) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296242312) (lf 1044916484390125588) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1957999)) (node (node (lf 9597722763) (lf 7600923333064909127704) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 1004396186398179364) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 1062939679261065252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641238745)) (node (node (lf 1204243) (lf 7600869298665473605672) (lf 1204243) (lf 1204243)) (node (lf 135802505322675) (lf 1062977070374420584) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810643) (lf 1098981670956531760) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 1302559) (lf 2080894) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 6936723446222775697420) (lf 105565935550622) (lf 105565935550622)) (lf 15906676933) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 9150485859658302554128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 122604673761288) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 846766900637040676) (lf 59928551661581) (lf 59928551661581)) (lf 1949932)) (node (node (lf 95117487743115) (lf 9150593950447406153752) (lf 95117487743115) (lf 95117487743115)) (node (lf 133052988022930) (lf 1004406082137194534) (lf 133052988022930) (lf 133052988022930)) (node (lf 680007) (lf 6936741474914936373286) (lf 680007) (lf 680007)) (lf 140204578824383)) (node (node (lf 99516071190661) (lf 9150503887250951602216) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 6936714436824497684488) (lf 31339772715033) (lf 31339772715033)) (node (lf 761933) (lf 1098981670956531768) (lf 761933) (lf 761933)) (lf 3244331)) (node (node (lf 106113677910161) (lf 139650057355316) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806208975238779568176) (lf 1044912086343614476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15503777959) (lf 3260777))) (node (node (node (lf 40133852274697) (lf 6641539518842936737816) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 1004406080392364044) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806735) (lf 10737877040) (lf 61028331806735) (lf 61028331806735)) (lf 13724918087123332661300)) (node (node (lf 87420906365067) (lf 98966650126366) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 1099000916034355242) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826967) (lf 801734195516145706) (lf 1826967) (lf 1826967)) (lf 3285391)) (node (node (lf 10268893319) (lf 123157382692916) (lf 10268893319) (lf 10268893319)) (node (lf 4094058539) (lf 8707709954294892953608) (lf 4094058539) (lf 4094058539)) (lf 1013431976714764448) (lf 3277113)) (node (node (lf 10773348927599102173188) (lf 8265042170506912530496) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125908377247941) (lf 6936642382528994508814) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899561) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 9150296708473952649232) (lf 1106053) (lf 1106053)) (node (lf 126455112851590) (lf 116561655005256) (lf 126455112851590) (lf 126455112851590)) (node (lf 99135164195684672269221896) (lf 87970862989332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1639370194860933164)) (node (node (lf 6198790635083801870468) (lf 139648178307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 122606687879206) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388905489) (lf 747687703466000420) (lf 44535388905489) (lf 44535388905489)) (lf 16712130743)) (node (node (lf 44533509398537) (lf 7822194198753371848744) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098981675319574676) (lf 1004407183125233724) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101272265) (lf 8707718980185845383210) (lf 15101272265) (lf 15101272265)) (lf 3408153)) (node (node (lf 972861642219094152) (lf 116562057658446) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523358271) (lf 1044923083876270092) (lf 8523358271) (lf 8523358271)) (lf 7047258149) (lf 3391821))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 846758097833099284) (lf 15772262603) (lf 15772262603)) (lf 17114718443)) (node (node (lf 10403045515) (lf 7822320290746845429784) (lf 10403045515) (lf 10403045515)) (node (lf 1369129474381414440) (lf 950362886474530852) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330671253) (lf 6936777502612443775012) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521933528)) (node (node (lf 12013723795) (lf 7379517376979811090472) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 6272523563778688778248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 1098976173398360114) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 7527136372163099492404) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019871287656606) (lf 6936741460621285212172) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15369543845) (lf 3391835))) (node (node (node (lf 2617368583) (lf 9150503874056812068880) (lf 2617368583) (lf 2617368583)) (node (lf 127554691563656) (lf 116007604191240) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886871693) (lf 846768000148668454) (lf 130305886871693) (lf 130305886871693)) (lf 7852679219)) (node (node (lf 112711552868493) (lf 92369580261406) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 950357389318963242) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 1044926379994775590) (lf 974871) (lf 974871)) (lf 1148555359906676926)) (node (node (lf 810731505810817156) (lf 136350717116456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638497305) (lf 765686706665242632) (lf 31339638497305) (lf 31339638497305)) (node (lf 123160135106764) (lf 8560172059089269456956) (lf 123160135106764) (lf 123160135106764)) (lf 3244337)) (node (node (lf 123705863905425) (lf 105565330604086) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953567392) (lf 1044912086343680012) (lf 12953567392) (lf 12953567392)) (lf 13282128667113555558440) (lf 3244397))) (node (node (node (lf 79791760533807327459983364) (lf 7600770210677578252312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723179) (lf 122606285078542) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 129753110380592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641205973)) (node (node (lf 711647915559436422) (lf 7379562407478526738462) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325524299813) (lf 122608163455024) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002143725928598) (lf 882798990016774186) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178761)) (node (node (lf 10671546503) (lf 113261912113206) (lf 10671546503) (lf 10671546503)) (node (lf 1414197357364871210) (lf 1062924286098538504) (lf 1414197357364871210) (lf 1414197357364871210)) (lf 843877) (lf 3440955)) (node (node (lf 99517413499013) (lf 8265060184905422045248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 6936714440123032567822) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835670185) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 6715371526736136437776) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 8265069198701746569292) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 738671708118220820) (lf 128106595147913) (lf 128106595147913)) (lf 1639370194458083372)) (node (node (lf 7379454317793767399558) (lf 7527082313574408159256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 14966587448) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 7010528450110397169700) (lf 696403) (lf 696403)) (lf 17114783927)) (node (node (lf 88520417992845) (lf 100066832859176) (lf 88520417992845) (lf 88520417992845)) (node (lf 1499191) (lf 1062972120223285308) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 5369167920) (lf 14564270233) (lf 14564270233)) (lf 3440925)) (node (node (lf 10671579275) (lf 139651802185806) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 738667307924226060) (lf 4228309023) (lf 4228309023)) (lf 7852564549) (lf 3539279))) (node (node (node (lf 11074084997) (lf 7084369458605781860368) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 139653010145376) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053955576194228362) (lf 8781496937186935144468) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 17114718415)) (node (node (lf 13624500363) (lf 9371846792941266337816) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132547092496) (lf 1044957720103157796) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8117540287063797563540) (lf 1044925280483213348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040507)) (node (node (lf 3556974613) (lf 8265006128515753967656) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 6936615357632695353352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 8781496953679609561138) (lf 1663131) (lf 1663131)) (lf 3162407)) (node (node (lf 105014032031887) (lf 109963242962996) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260913) (lf 8560054939110678544396) (lf 35738356260913) (lf 35738356260913)) (lf 7449927719) (lf 3375457))) (node (node (node (lf 13355786375) (lf 9150512881256066826256) (lf 13355786375) (lf 13355786375)) (node (lf 128654404575370) (lf 1071979315988381704) (lf 128654404575370) (lf 128654404575370)) (node (lf 130306960629901) (lf 846770199171924010) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 918828891648401546) (lf 9371702681051725103134) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538661834773) (lf 950363986388828202) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777863) (lf 91264834273318) (lf 1777863) (lf 1777863)) (lf 8523817025)) (node (node (lf 954862087250813060) (lf 7822230229749414133804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023577) (lf 74772159791112) (lf 66524816023577) (lf 66524816023577)) (node (lf 778271) (lf 1062952873400860732) (lf 778271) (lf 778271)) (lf 3227955)) (node (node (lf 1008894837821472912) (lf 113261912113206) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940561512800755716) (lf 846753701128798220) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15638257865) (lf 3244399))) (node (node (node (lf 79791760605869320014209028) (lf 6641584554839210524696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416805) (lf 122605076414478) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998051014) (lf 103364830920760) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1117027414004498644)) (node (node (lf 927828394321764486) (lf 105563719991326) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995749) (lf 14965932080) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901717) (lf 1071950177184907306) (lf 8120901717) (lf 8120901717)) (lf 3326217)) (node (node (lf 1253401) (lf 112163071557696) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 6936615359831718608908) (lf 499765) (lf 499765)) (lf 1594336947366314084) (lf 3375425)) (node (node (lf 1026915284316102788) (lf 9150512907644345892928) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302198343) (lf 846754799298150414) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 8264898028930557345808) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 123158993305676) (lf 31339370061863) (lf 31339370061863)) (node (lf 972888033719779464) (lf 6936741465019331723284) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906676941)) (node (node (lf 2885787659) (lf 98966247473176) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 127558315409512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 846766893926055972) (lf 1744981) (lf 1744981)) (lf 8121131065)) (node (node (lf 79724123619464) (lf 123156577386536) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 122608700489796) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 103359462211632) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 156136825323532) (lf 139652204838996) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115691372703) (lf 8707601870102859120652) (lf 106115691372703) (lf 106115691372703)) (lf 16443580645) (lf 3424597))) (node (node (node (lf 13221601413) (lf 7379562399781945344016) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 122606285029384) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1098959680724140052) (lf 42336231399437) (lf 42336231399437)) (lf 16040960233)) (node (node (lf 5167521805) (lf 9150512885654113337368) (lf 5167521805) (lf 5167521805)) (node (lf 133602945179827) (lf 950352991003951142) (lf 133602945179827) (lf 133602945179827)) (node (lf 729171) (lf 8560136017098110894116) (lf 729171) (lf 729171)) (lf 8523735103)) (node (node (lf 83418980840614172431630340) (lf 8265042157312772997160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 765699906710355976) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 103359462211640) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 9150539922645040398388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222010417) (lf 76969572433932) (lf 35738222010417) (lf 35738222010417)) (lf 15638257831) (lf 3195235))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 950352989259120652) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 1062942981286101034) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528305913909)) (node (node (lf 43431850270727) (lf 1294366) (lf 43431850270727) (lf 43431850270727)) (node (lf 64324987412501) (lf 1044951123436044330) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 8560136018197622521894) (lf 2023635) (lf 2023635)) (lf 3187075)) (node (node (lf 2080563207) (lf 109963242962996) (lf 2080563207) (lf 2080563207)) (node (lf 94300641405253634983526424) (lf 74772159856648) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1826975) (lf 3408183)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9002857861673805905932) (lf 125907840344261) (lf 125907840344261)) (lf 16712016101) (lf 3178869))) (node (node (node (lf 110512261111943) (lf 7822176175558769311768) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538124849165) (lf 1004392886789505044) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 882808891795603516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1103514964915290292)) (node (node (lf 26939175854093) (lf 9150503881753393463326) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 134155384815664) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288921) (lf 1062942977796014122) (lf 6510288921) (lf 6510288921)) (lf 3162383)) (node (node (lf 10330573028832560988180) (lf 113263120072776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115557138605) (lf 738678309214519308) (lf 106115557138605) (lf 106115557138605)) (lf 1925351) (lf 3195205)) (node (node (lf 1324087979945549830) (lf 123158187999296) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13893165191) (lf 7231970431693979353102) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p25667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5c4b08b7316de243c2c8828916a617dc05d8a51149a04fc24f84a309422dac1f984390c2a1f2c3e686df0dc61d0c3a6825106d2029405185230f5a1bb43818113056504fe5ab828716c60efc01e8707052e25845b98b6f0b220a245a985f71b46244430787cb0f9e1b7c37287430e121f8c12886670006002c1ac813e922325845b98b6f0b2217dc5ab860f055e37443e6490f8b46192a383c1f70b4616a4325428792c22dcc5ab8a4f12aa0c0c59e8b5f050e00f414981f71b52168c5b58b6d094608e4350890f1b6e2442143c95516be0bdc5ad8303167a25845b98da3166a009c1438da916d6165c251870b07b610e4383844716de16a46d2c5ff0c491c1e59a82871b522dac4b08b730b2e25541818b3d004e128c6d182f716b62d7c38583db0252193c5ab8b531b4a16a40fb800f1b4e1b7c383874b0fbe04fc33180bf06b20d5c1564da7813e25541818b3d05ee2d6c094896116e6193c5af8da30e861d5412882bd0bf20c645b88b4d0b86083a385c1290c9e1df43c186df0dce1d5438587e51baa0af26d2cb6b166a369c5b7428792aa0c0c59e802705ee2d6c094896116e6193c5af8da3050e0a540f781f116a62dbc2fb809f0b2209443a187470dbe1b9438387cb0fbe1d5c15e8da50872111c5b583f3093e37563318349027d36963088b6e92ab25845b98da31bde2dac2cb8da50b522dbc6e38b3508ba111c4aa82871b4e2d4a6e3c03d052607ca6d3c5f71ba936964b08b731bde2dac2cb81f503f20a1c1498295003a01045a98b3516de2cf404f85f7088e128c12883db0e861fb43be49618b5a36944b08b63060a0a1c0fa49619b4a369c145828916ae375c0588d6b04b62dc42bf8dd9169a16dc4b082ff16be2d6c1df821f1b8e37aa4b0cb3516de368c6f78b6b08ba111c4b04dd980b6083a6ebcb351b462d5c59c811f01fe209c1848db49ba31fbc3a64dc7862e0c645a6820b041a00542bf825a9b4f36942d681f70022094a6d2c5ad16a636940fa82ff060a37645ad4da59b4a371c6d38b629b8f2d4c6d28b6f0bee0c141498def166a2dac04f84470b2637426d3cb530b5a0dc41b382a116b600f417f81f89b4b2d4c2d6829516c60d9c5ad82ff1b56004c0fc4da38596369c6e3825d1bae07e40098da516e6368c6d5828b052a2d6c5a98dd986ce2d8a6d2c2cb1b4e375c0fc8041167a00f459a801d1b8e09746f78b6b0b2e0bc45b18287052a2d4c5b78ded013e111c1288db31b49375e6e385ad16e6375c59a82931bb1375e6e3825d1b4e16a46eb8b5316de37b42c382cb1bde2dac6eac09f088e374630887cb0dbe1d0c1284dc79b4e0b2c5ab81f503e616a401e8b6f1be237426d3c2cb1b8e2d7c6f48b5b1b4e2dcc1758de09b8f2d7c6f38b5b0596371c5b782951be5371e6ed8b5304ba379c5ad8dd516c60a4c59a809f1b8d379e12e8ddb16a60d9c5b18293166a027c14a8b6f1bce2d7a6fbc2410c95379e5a98dc78bee09443a186df0e96371a6edc28716c637546f38b5a8fa71bac3e94dd59bb604b46ea4ddb8596376a6f5cdeb055d37d63f687369be72d8c17182e5167a2dcc0968daa9bc32cf4020812d1bc1375e6d18dd11bae2dca6f8c27d166937566ea8b3c9bdf01142d781f89ba3368c5b982cb03e601046e88b3c9bdb368c5b98b6f059617cc2fb8b531bae07cc00882569baf0a1c6ec4da396de0b2c2d681f503f2007401e804500822cd45b58b3d1b4617dc6eb4da396de164c22386110f9e1b943c08da29baf375c5a94deb8e9e080439dc6e50e7537a616582d105a62cf46f28b729bcf2d7c16582cd05a20b4c5b18b3d16e60a1c6f2c0411bc716b40fd405d80ba11d42e084009bc307ec2be82c69bb337645b14ddb9b56376a6efc2af1bbb1cdc3f6874a9bb72dcc6ecc2e516bd375e1438b631bab0b8c5af4dd3807a2cd40088b5704fa36e45b74dd185d62d7a6e7c74b056137362d6865503f6004c1624dcb87860aba6e4cdbd080617426e3c21516ae37161e282ae9b870ee41574dc18e7236fe3f787449b7b01142d783ee9b7701142d783f09b7317fc12c4db78a1612ea6dac19b167936ce3f687429b63366c3e0c7370dbe1f042e64463802a095a22ec4630a521172218c43108bd1bf63da86fc9b5f1bec6d6c7e90f0136ae32a82c69b5301142d781f68e5f1fa43974da78b5a1954163801303f536963be8da3827a0f6a6d0c60504ad367e120830516da2dcc2c585b30b9936762a485070acd366e02782029b331fd438f40f789a21c8c3f587a881eb03d400a80f69b2f195417f867c9b2b01342da82029b2719542cf86769b2302c42ff825a9b1f170c2fd863c9b1b1564365853508ed35ce2ac85110ad12bd62ac8d7295e72bd457984ee9b170ebc55944278b6a0812210c42709ae10826c4c4b30b560fca6c3c6030c0214ea6c2c517031d360e28b81908ba71fc43ce45d18ba615bc2e84d818a8a129c0cf8d7f8f3e35f63f587169af715040cf85631af31c543f887b89aef10ac2244d718a1e15646b885290ac935d60a5818e9ae710b423c4d7187f2156423c4d6f8ab2152c2b24d6d8cb20b1a6b5c60504b535a638f87f50e19359e28c81909acb1c9c3de87f883270ddc1b6418b8326136c0c547998efe1fbc3cc4d618aae35826b1c2bb064135861c880ad82c206aa054c0a9015a14ea6afc03b01a5) (q (ReplayFast.packedGroup 6 0xc84726c36d0ebf1d7c725c7f10ed9392624b83d509491d763fa875c8ad3144c2b44e478d221a542c24e458ab2143c2b247958fba1e52721c0670301358e09c817e8d0b1a1419f8d629c830aec0c944b9829612e271fc0a9003538f634786ac9c7713340be4e3980ce05f271bc5a303e938d627d84930ac5294624c8a508e531dec3944e338f7638c63f587109c5f1a3434485848fc71fa43f14e2d8c6e11da704c55d074606ec29c86cc8e3f382438f4e2b89fe15446b481aa9c531aec35c85849c4f126c35c865a9c4b154424685629c4712642a684b89c43126425c44b587ba12d270fc4990969387609682c09c370dd40d04e198342385e38a870e9c2b056c6e981aa9ad335a40bf409982b61e7204bc097001e02626f4c5df1bd1384e33586710b09384609c8df1892e37c2707c62f1c1b18cc2c24e0b8a320632704c7f50f6d381e28c8de6832f065c07381b89bf713e424b8dfa9c0b1a3c701c5150bd21ac23f9c7f50fe538062f4864a9bff17a43244dfd87f210923cec557071a06aa3c4c79d0fe21e223cfc7eb0f3d1fde3f887f69bf712a40bf8df98f3a1fc43874df38f3a1fc43904df1895237b63cf87eb0e2e06826f4c68b0aba17542c286bb0c5e1b2a6f3c1690319378624c866f1b0e1612393c7bd0e4d1c563f887149bb705a46ebc697066137566b08dd38342374638f87f50e2536762ac8d9c9b931a2c6e3c6731b8b142c3564db789fe158a6dac03103c936ae2a683dd096d369e0558da09b47171c2e284ee9b3f1a5c3664b718afe2d7e02a820e96af02ac0684b49877a0aba3a2c7450fde1d3415947e78e5a1fbc3a682b08dbf1b7c5b887e716be02945a48b5704561cb43f7874d1b89363628a86ac8dbf1b7c5ab42598bfe02ac1488258967b0ab46e8872c949f0c6c2db8a4e921f16fc37c47e78fce2d8c5af80a516922d5c1158b3d121d1f9e5af80a516922d5c11582e10fcd036e05a853a81af035c00880da96e714640c7490f814a2d240f181e10b32243c5b944638b8618142318212967b02945a482fb05f22dcc59e85991b1300b40f34b7196be02945a482e705d22cf45a98b7296df16ac33c4b6d8bf22d323f3c0a50fce2d2239bc04f0e6e080c2b78573149b078c5268b4c8e6f1cdc39c87ed0fde1cac3a281e30ae22d323f3c1e30fca07842ca8b730fce2dba02cc0ef00b213ba5adc4d709b236325a9c12d060236aa5a6c0a304a12ce60da83a694a3152425c4a4f843208021edc44707b529366d9872a8f0b1ed43c249619bea1caa227c0d9089e115c29d43fb87f6006a4aac4a307b1244600a80190426160416446df814a2d2412e827504be09dc36f490f814a2d2400e8031005a2dac59e84b3025a05523f3c5a5014a2d2400e8031005a00a45b58b3d166a12cc38347e58b320bbc0f147d18bea183a3e2c50909dd1e0e02184b302a91df630d85848dd7010c6c446b38dd61f9a355c6ab09b21aca3aac7e90f891be602d821288a31fbc37c40a588a202940f48da312d51d0e3a3873b1b35114622889528dbb1b74006470981fe0ab2381c7370fda1d2c15646e18dc20032228cb5708a216a45b7826516a615ec12e827d166a02ac12b445184ba2d5c2288b6304f2098413d86df966a2d4c5b780ab1b71114612e8b570dce2cf4228801d004e00bc59a8b6b0e062dbc13286de8e07115406d80fb0e05114612e8b5708a22dbc13e8265166a1b7e5a980ab04a519963f487ce88a309743738b3d1b46114459a803d03f60c1417b8b7316b62d7c38486df0e0610e422a8b6b0b2e1992381c6e7167a00f40fd830516e61c2406c80a716720c145b982f716b6193c5af80a5042a368c31285fb16e21c0c5b6824d0b161a843318d9f0fc21fbc3e1470396ae029410a8241169a16dc1e28d9b0dc7377415a46df84ba114459a803d03f62d7c17b8b5b060a2dcc3738b3d01f61b7c21c80da8dbf00f438481290c9e02946d187030dc61b7c5b6875504820af418c8b4c8e13127c2518b6b0e0f11541f946e38d42162c32780a5042a368c38586630dda1f845b586e308aa1f0c6e447038efa1bb45b5845501b51bb62cb84a307b51b9e020830303f5114612e8b5704c61b945a9444d88a2113429d46e58bfe0952052cb57014a097437281f7007a2cd41318dd316a51b96052825d1b522dac6d18b570b0e16a42d68b6f16e609f4132827b166a2d4c5b1803d1b8e02ac18182f7167a2d6c5af80d9094600bc21c86658e160f6a143c7ed0ea902965af86650b52029459a828716c61b9437386ed03f11b9e0528b35050e2d8c0208db48dcb19942d4828712c22d6c372870703ea010418746e58cca0a1c5b1828b06ce2d4a332c6e71bde01145ab828716c60efc4b08b7316de243c2c880a5166a368c372843907e6127c6da82fd16b6193c33287e10dc61d3405f82b28dcb1b9c6f7828716c6029459a86e516b61bb617e8db48dcb25845b98b6f0b22368c32786ed0f9e1b943f186148ddb25845b98b6f0b22185a373c96116e62dbc2c880a5166a2dac22386ed0dce1f4430b46ed814a2cd45b7896116e616441438b63121e368c0cd8b3d008207e417e8b5b0c9e1f9430ac69f0cc112863c086e50f9e185a1b4c783027f1f643f240a5850e2d8c01e870705120a5c5a9890f03f2029459e82fd06ce2d6a052cb57050e2d8c1df803d0e0e) (ReplayFast.packedGroup 6 0x1a2c7014f578a7a158a7aac63708ed3d4e2dc8e289ea31b343688e730d621aec35c8f4f8b72167c2c24f4d9c521b2a7a5c03d03f53d266cc8ef09e8f16942fd85849e8b17bc3584f43874238a43664f4180ca365231dc7870e6918e631d86390b093cfe2d383ee9e7b0f5409e87dc9e77144c6b74f378d961b3431383891e6e11c279cc40109dd1da62a18d770ed2129279bc7970e5206b279ac7131b321e4c780cf010ef53cce6cc81ac9e63160433c4f2f8b560faa796c0a701a13cae1fc84769e53065c0a1444b8a42112a793c6370d953c9621587ac9e4700fc1f64f2189da063278fc53708bd3c762d583f09e370fdc2354f198a323c5e2f586b09e2b0fc42d3845e9e27021c0c54f118d161b2a787c0870321179e2f385849e1b16bc1f94d85811a3612785c4910ac5364e1858d9306293c2627681909e0b3c142544f079d023c162e98f038f72158a780c4cd08d93bfe1cb8eb69dfb01541244efb8a1e15b277cc715033d38ce7198e349def13a423f4ef582ba0d246b14ef3874a06ea778c39b1d113bbe01f83ee9ddb056c070817d1da338c47684eeb89da06ea774c5eb0d5538ee1fb80e11c763b4275cceb9095138ee3c584108827104c20884a31c750f8e284866f07c6387a773c05101213b960ad81a981c206a20a7c091002e053a771c7950e49044e06e81129dc300ec0684edf9bf205ea76ec693057e196a76dc585086618c423b4ed9806a024276bc019029d3b562c086769da7104c3c4c78909493b4639181a89d9f391c3654ecd87a61172239cd8708e610da765c3f908f13b260ae834903013b1e1fb846c9d8b00e41f647f182e61fc2761c5110ac93b060ad877a8ed31e443d0416b82d6006a359c5ab07dd1a06330835d0d661da233dc6810afa19ea75fc5110ad92cf659e81e4881f1e242074e118a8e04e46b183d51c213af634b86cc9d7717b42104eb99bf205f2752c5490a0e159274dc0450b5e07ea235c42b08d539d617e8241066538d62a08eb49c2b13a43584e119bf23a026f0c5a107d536d61fc841c9b2b0d1c7524d81806a00e425b4d7b82e635d602b84ee8feb0f9c70f47f182da006a3f7c6691bc106a62a981a8828714340a147ed8a323a3a3f5c5451ce91fa62ab8e148fc31514708470b85a61c2a3eec4971b011f6e2a88d7a8fb30bc474d47d58aa238d23e8c59b1b691f362c487d087b7164c1ed47c9845236523dec50d1ae906b62ab81ac88db154c23644a9892e12a2252c49709491dee2ab81a8835f155c0d746c18aaa1b02238c55308e111ae2a9846a88df154c23747738ef61dca3d7c7bd0f5d1c6e3de871a8de71fa437947658fd21d922bbc7ef0aed1b863f786e08f7f1fbc3f0477f8fde1dfa396c7ef0e591ed63f787cc8f231f743c847058fba1c123d4c7eb0f511eae3f887aa8f1f1fc43c747598fe21d623d6c7f50f591dae3fa876a8eeb1dd43ed47b38eea1f223c3c7750f0d1c063da87008deb1ed437a47678fb21d9a36ec7ed0db91ec63f687d48dff1fb437f45778f7e15da291c7b30a451ebe3d885228f5b1eb429147ab8f5e148a268c7ab09a11ea63d484d08f4f1e9c2684eb782c206ae2ab81aa9d6b13fc2b1c5510ac512d6284854d09693ace0b281ba9d6314647424eaf83a6394a376c02f0dd9365e2d68d969b9b0bfc6e6465b8936196a098c49d0261159e2ac8566897b126425e44b7893212da25dc499097511e62ad84788adb15642b6447b8ab611ea23bc55b08ed11f62ad847c88ff156c23f46d38aba1b4a365c55d0d951b3e2ae86ce9d5b05a46b341bd8abe06f20dcc55f037106ee2af81ba8d9b157436646d18aba1b42713c6911c4d3aae2878d6e9d531aec35c86331bd23a9e70986aa837f157c0df4ea582ba36de27f8551030238cc6db4ea3885a117a715c15b1c553a862f486a89d3f00cc0474e9d8a92391274dc2eb05e632ca74cc6ad0d623a5e3348de8828706340c881431ca1065e2af81969bf70d1c0ae8dfa9d2b1a2c35847818c22199633287809d2719743554e9182d2063a747c68b0d5a1ac43358de89d1b19743564e8b9c3205ea744c55702b606aa70dc5450272386a3c5c7eb0f15129e24b81391c3635fc2534e8780d60d4c3fb471d8ef61c723fbc545027205ec70b8e1a8eaf1fa43ab476d8fee1db2742c68f0d613a0e35b83991c8115ae2ac81c90ad5367e2af83a51b3d3a0624b84a69cff02fc0d14e7d826e151432f8dfa8acb15642b24e7b8e2a1de2613cc27178e066c6904e7987ee104272ec5471cb937c62a28df09cef14643564e75827a37c2739c68b0d5939b609e81a08dd30c34736830e801b00343da86e89ce316742c24e6f82b605fa056c557073a02b2736c04103ed39ae044818a9c5b0fe471647a38f7a1e8a3c9c7f50f25060e01980d082f7060c262817a8ad315640e285689cd3125c27b813d0cbe151425444b5893212d26d5c4991b55399e26d84ed0d59399634685d50d51358e27c8d629cc733842228ba681cf05942af81c1037206440c680e702823942730c139034112e624c84b89afb385c0bf47118a8e02fc3888d7d033d05360a681450035397e1bb81370341397605f819e9cb710b429d4e598e26068a197c13d0a8a197c6f8432d865a13b41974e5782d214340c64e558ab215a26c1c0891b05394e2ac856a9ca3020403c801a9c9f))) (q (ReplayFast.packedGroup 6 0x1cd43e98fd70be6183a3f2cdcf04911bae27184e509ce13543e881e10fca2bcc0168aff08aa1bac54248cf8aba157c491839b119d24f652a8a8b16562c843a8c4b31fbd191680c8a5d0c8a24f43a8493f875a2aca49ecaa9127a15742af83ad15660ef44bd493d87660dfc553825d0ab6157c554829d0c7e2aec2fc893d01ea29c4051900f1fd524f62fc825d0ab6157c07d80c71fd60ab400380a30e9e29c439d80f900b62a8c417c5b704051d4680c8ab714ba0974165882f02ee24f41d98aad0ea22aa249ecab709c615642af84d5151a076c08d8a41049e2ad4212840b123120be54685590abe20bc0eb893b8236093a3a8c6a30ea20d82417cab70ab6138c2ac855f09aa2a340eb80cf02362ad42128a41081624fc49e848312751d4615787670ea11f5e1e28aac8c8b406452e87d715520a3455880ab04ba156c2af8645204e2aec4178aa30b6e25fc53880f501f203ec0248ddc92ff013c1018df50e96372a417d0271576156c8008a71105e40a448d482f95524004538855904862904081897f105e17ac36a883092ff409c55d855b0ab2033c55a84671312264424685ed12fd19161488ab91b9e1912807c1071569373e2ad855d201d2ae612e855b0abe2ae453880f5022e2a3255ccaa3156e2aa47f4824920211f5e80c8a5d15520a4455c80ab04ba156c2ae90130fae4004538902b156e373c55d900f8c0a403a6e7c55b0aba157c2fa85b311c2265c31480e10f62373a815d00114e2156c2ae90271576265c814c46715691f5e5548aa30492409c55d85f50fad409e2ad855d0c0a16e431e47d78ab6157c3eb50258236091a3ebc5b70c521f5c3d8873b0e96080c1588049009e03ec0788a70a04702c46b55021831e076280fc36715d140760bc8880a0371edc7ab501983d2248280ad0150d61405e2ac894ca02b1ab42ea8e12a02715744a84f5789e63d5a808c55b0abe233c070891aa01f170c31e500d863224c2805c05101e14026566828914c1401e0518feb9fd60ab2802c5c31bb1400e01481e0a003156c2af80b100b603e27fdcffb16122bac1178aac9fff14643584ffd85c60b9c6624ffb9ff62be41198aa89ff708ac11c8ab69ff31a7457c4ff78a2a146404a4ff58162095a7f9c06100b611e27f8c5b31fe13fb604f8fec9fe3163c7cd8fef805207927f6c5f905623fae6df82509fd3013c2da8ddd856237741014fe78ade15cc3084fe580e23f8e3c386f686430cf41904fb3806604547d946358c6a0ff423b4fe187ce11627efc4190b4200e41f8412b825602bc00d4fdd898213347edc5630e3e06aa7eccbc1193e0a0c6914fd784aa096c05582a29fab00e42d0841907dd3f4e144803d01b13f46655827f17952e765ce8cbf17b209d46904b9d9fa22f1c1398b9c9fa309fc13c8ca49a970c5409682c89a1f004400c81509a03003c00b815097c708741118c9e97a72f4c6808d0f04da2f8a680c26f050a2ec25e9cd4b1a0209c45e94fcf806e3f362d481f69e0b13cc7824fcb8d462f327e4c6a319f93f1e0e181ba9ee313cc7b84fc586ee1faa7e1c5ad03e93dd67ba87209f8335e40d14f038e2a3c0a7dfc60504a93ef60ae877389fe1dca444c88906920cfc443488991120d444ae4fbb89ee0cba7dcc5a903e91be62a380c30349146e2e186f888df11bc28d85629f6f1b3c36886951c513ed62f68dfc9f67029c0694fb18156034a2abc041008a12da28fc7250f2a1c8c2ab80e107ee1ea428f846c9df31c8405f85471df13ebe282817e9f5b19e42d584b69f5710d400d4fa988fa11ec2758537037d36ae2848daa9f4f00ec01f84b69f4b16741254fa39c8e1b4203dc08300f6006a7c0c03d1f013e8605380f29c6738cc6b14f9f8c6e10b432484770bb2178c2748f4c9b6f124c6db4f9d8c6e19227cdc5cf0f661cd27ccc5ed0c913e5e31d83d69f2b13cc2a087211b321c542e987b7033e3a0422185629afb188c325475b9cd204f41bb82bb0eb51dce09b85411afa397a3b0c7730ec23bfa0b7c5350d9d05ae0b7816a9ad304e427c8d689c9b0aec1cb8e4d0ee522be27b8501115d3bae775856709b2136c7044f938546364414d4eeb8a5a14ac1d18eeb07461b327c8c4d90d993e3e2a58e529d9314140338ec88ee705847c744d18ee613423b0c7270ec13d8e7b181ae9f1f0e5c3424d6982c235a475b475b8eb60bd27c6c72f0df53e1e7c38f8f1f1a33ac13f8ba89f1f097c13a8273175d3e36133826917813e1e7c38c9f172e09b46494f879f0e2e5413c8c949f17097c13b82731a113e26133826b1a453e1e1318261173133e66938bcb04da33e27c2c15b1ad23a227c1c04307e536de0338db69ddb019c77645bb8b7a16ec27748b189e613e427a88b09f0316a414b81fa9eff157c2ae83b09efb05740bf4f7b87aa3a027bcc65f10691e8e43186d510b91d6e3d1875a8ebf197c462432182ba0aec1cc86871d061d7c1904dbf9b7e1d327bbcf5f08393d8609b8f609eeb1c540d14f7382b63bc4391869f1c62358a7b8c71f1ead3dbe1ac815780ca05ea0a9c1570026054a3edc491017e1f6a754c68b0d9a3aa436843df87be187c22c4f6d8b7e084a7b5c01101213da62888e3c9be706ac6f984a89ecf1c540d04f65807a03427b1cee308e13d8619e817e8ebb1d743864f5f80720fca7aec5ad0ced3d6e1c483ca9eb3) (q (ReplayFast.packedGroup 6 0x15642af8afd0e6e2b041db8a4501fa012c0368177152a047c0eb43bd877a29c22c3d001016216c412343bd95762aa41d9809d0e1203fc3a7874b0e9a1cec37986ff08a21cdc55183b71482007c0258071018a03942408ab4876f090c32443b59aca1b021d7c9610e6d0dae00286eb06d619141db8aef076a2baa1b5c00501e202ec1b5829b054624e41d7855d0abe0ef414783ad15350ef62ff85590abe0ef40ec8087048e093c2ce85bf0b0a0afc488825a8a4b18fc3f243af875e24e41d7855913fe0ebc2ae8a05075e1b5450084e509aa3c5a1d7c0050a4a0ebc37885868cc3193c33046f1871e15742af838b071a23b2322c0050b0f2624578452589ca139c3758330877b15642af81da875f15742af83ae86d707a449c800506ea2c141e28aee851b1b644a640058aba157c1bf8005051a07a4181893906d60e341c788d686d7156c2ae855909ce157c26a83ad01ea2a6c0ec8119031d0a36146837f0aba157c49f837f051a2aa43eb828f8aba157c08ec8db073625f2002c0f1051a0a3c538809d06fe0974165855d0abe2aa408e8645000200140138a7f0fae0c1c17c82ad157a2aac3a7874b0c9e1d5c37f82bd01c60c5c1cb8d8a851f0dfc0f48305202e24e426a84e50db61ab44a7411d823a0a341bf80f104ba15642af8a711552290404e86450fae0ab43a68451151a07640ed8089010e2ad44998937091a031208ec28d01e20974031828f013a03f408e86f10dea11443a980c506d62aa43eb82ac86d710e41bf80f10ab2139c2af852509aa07bc0f88295060a0c0c0c78e2103b20fcc550844715390a3e146837f0ab2139c2af84d514e20c0c0c781d914dd0476031828d06fe03c405d855d0ab2157c02580fd00da05dc0ec811d151a07a440c881f0db22092146c3bd051e0dfc14680630ab2139c2af84d5159a1f4c1b5902115290ef614782cb04ba03c480187330dea1cac6fa802903be0dfc14683bd15fa138c5608587200229d22c3c5590abe012c07e806d02ee076454a44e3809a20ba1dec55d0abe0ef41d68af0877b018c46790271b9e092a147c2cb04ba03c4801872d0e9a0dfc2ad855f09c60ef4147809b056203ec8058644877b0ef42ac855f01f6076c51f428f81e202ec0ef828f0c1a0dfc01482cb04ba400c39986fd053e138c396874d0aba157c2c380b1075a1d44222864514ce2c62322c5590abe19123a8c5590abe0314322c0fb01fe076c53745878596400c39986fd0052156c2ac855f0b0e031407d80ff03b6402c5374587887211142238b1f1faa00e4591858708060fbc2bd825a8b0f3fc46b58b2489c703c41bf80290596097480187330dfa0a3c52284e30b0e111457b45878ab2157c2c380c489c7026c04e85b114e90a3e1468afb01e20a34147809f0596097480187330dfa00a41bf84e309ca1564273855f09aa291432280c508722a540ec81db0102022457b84431e7e2bca1b5c2f906d62ba2322c5590abe161e07d81db15290a3e57d828f15990ef6396874d04ba0ac2146c2cb04ba03c4801872d0e9a0dfc1468b4904ba400c396874d14d10a361bf86ea81e30974165855d0abe19142c3837f077a1d4414c828d0fce1f4c07883ad16391f4e3758af081e3097414c893d0e5a1d3439a87d30e5636cc146897f0bee0944051809b0b2a0ac430880fb0872034c007803301e228f24bfc5590abe29323f3c2cb127a1cb43a685590abe1f9c4bf8a4d856203ec0ed8a9292ff0b2c49e872d0e9a1cac6d98a4d12fe370c5234a4d949a370c53b493d8fa207840f1802d0b1e166449e4a4d85962d342b885f703c61cb43a68dc316151f9e5228afb159a25fc2ca85f7149a29d23a8c25d14c21d44396874d14b503c62ad855f0136000c07881e101f61f9a1dec3bd14c20ef4322825d0b0e0dfc14c828d15f62b343758af10bee1654165802303c21cd43e987330dea1cac6d98251000e18441b58ae905f22a14575817900e601b42018a5515ed0ef6165864504ba008c0f0872d0e9a161c1bf855d0abe296c1de83ad14d315642af82b101f6076c54d43bd8596008c0f0872d0e9a1cac6fa83bd0ab615642af80fb0206076c53780a701e2012402d8a8f03fe0c6c54b4a6784ba0ef61de82ac94b7097415885590abe03ec0ed8a5a94bb01341024a3b8db628da4c4c3c3161d25fe2ad855f131116c62ad855f00a203e22c3c25d0c8a16c44bf82cb0b0e28ec52e493d8b2a24f252ec25d0c8a16c44bf82cb0b0e0abc2d885590abe0ecc52e83bf03b62a5a52ec5590abe076c54c43b7876e0ee45824a598bf2094252ac55b0ab228262488485091e282251dc0fb056126462c785b31f36078a2c3c25d0e9e1d2c3978db30fa207840f18003004600b42c385710b1e16642ca893d0522094456d8a8315ce11542598f82927b24f4593497f8b62191412e897e8ea307843a881e292ff299c16589910ea225fc0f047518b3229b42c78a6b0b3629a4011802d14761d4452c499194ce0b2c0f1897f8e5a1d346e54737809e20ba375c55d0abe0eb22d8c64520320974165855b0abe2984577897f053a2b34375872b0e6a37d46d987b30b622bf45b68a75014e03e402d8049105e2b022d8c55b0aba157c31f85fb1b1e18f457c8ac10b62163c2e78af70e6e102c53a8a451313045407a497f94c2191480c825d05220b2c57d859503c6) (ReplayFast.packedGroup 6 0x2bfe123890f049d035605380ef001e035257ec0a715f7014407740898112049257cc0451e192bde1f683eb1b7a00e42d0824e95e70d441a489aa95e301040fc4aeb9a960c32574c0a701dd2b9e09682c680ff2a8c03f824e95b736f45254a518a0e29443598824959b02dc12d4ac99a2a0b5c6884ac383d20a8a560c5a903f12af626c84db066119e62bd85830cf12aee028808e95730e8475e46778af6160c33b416d865a0cd40b682c6956f16ac01f83f2956b1a5c3684ab38a123ed2558c5a903f52ab62d681f8886718dc2194aab8ab60fe4239443394b63e7429a84330bc23b3a551caa3049d2aa67788a148ebf1d7c44f4aa787420f2a551cefd0121044e031811288ff1dec06e847e95430fe40744a9f80aa024a54ec5ad0cf12a6e32f84a89533003c00880ee952f143c6fe446d885603843bd8ee308d9112e28e844a952b17642f18e289527329c5368cf4951f26d432f89fc951b031c066801a95172f2c2518b7c951313647904a8789be126c1638332950b347469384a318491e2668e8d1f0882348a1c5c38d071510360288033012501de3c4840c80eb01d40008076950705a47874a7f862a0c2c32a82c891db159c26b84db08f214dc0dc438f8a863dea1c5c38b071e23b24c8c22f132129f61118fe894f7151c73f4a7782ba3d8253ac37f079529c629e8f0494df0bac7fe4a6d84be3e22535c541034112ce2d584b294d305947e34a6781563f4a457c505115d298e2888e7294c305c47794a5b8aba38b21edc02b07b5295e279853d1e0d209628388248f8b072c7754695861237921ffc47d08f60ffc7d546918d2a1a447148e0f0d9d11ce24c87c4882b14ec0598472811b05a404687bc80af015c20a840094ab0c5418586550ced294e0e081650322065c7284a4d9a862f342238d3c9497141c2a48e1e94930dfc1e84a478d163ffa522c5eb049929067a4879a947f3f5c14e49118a8a24424bfc69712fd28f65df8bd104ca2eb24c4c53d1f823d5a4bfc16909dd25860b28e0a927f0ddc0d0493d9c6a35e472f49379ee206aa488c13d1be520be1bd882e91c305c419a48db8742376a46bc1e9049d233e28a8f44905f04f42a28dd4886b146473940e981d210d423c48258a9212da259c4b307e1179e2ee85e68fc313e43f046018b7218042c2481f8a221a2c7a847d781623682383c03f0b4e1c1a078c0f112a11f4e30585848eaf00f47e647538b4600f40fb4747848e244a37fc5bf04191bae18386ac8b63168c1228525806e07da108c2430421135639986f500d90d961318fec851f0d1c6b442118b7e015410842078bee0942002c55f0aba081c1bf83ad000a25ec3ab84e509ce19142d882f70661081e1038f7f000a081c1b285b0840f081c002828f0a4a13543e986ff0dd60f2c2ad85590abe0e244ca89a111be2234233871f9d121c7c71a46ff842a156c272855d0ab2157c2e1820f00aa1d4c3eb89a7132a268446f888d1c0613fc77889850e4601ac243878b1cf11bae10a8b0d103e08dc3a344d58dfe1394273833305fe139426a86ea8a4b1bfc27284e709aa149419982ff0dd51e8e3d1885e903f2ca411c8b0c8a4b1bfc27284d50a4a0c24375c6ad0fad149600282070a4a1bfc10a84e709aa063c02a820f0b7e170c37582970c851bae375823914d6066c54446eb950e066c531428f8dd61bfc0f88207000a15742af83ad042a13942738331051e0afc5838239046e2c6c5258b710de11bae27284e70dd60cd2103c2070dd6081c578828f8eae0a3a3f3c5c304191f5e2ae85590f9b269c4d086618daa26921b2c55d0abe269c105c8df073a25ca103caef000a085412e82cb040e191457587d715fa1f9c57c823d148a01541058365159a40241458afb0f9a16243e787e303362a1417e830915d22bfc7fc86608fcf00143228207042a16fc106836520122bac002864509ca13540cd8a8506122bfc356869f13490d961b2836715e20c8c57447d7840e001410a8dcf0b862b3410683cb0646407a3a3c3bd14ad081e57580051582089c57c8225148a156c2ac820715fa409c31f83d105422bdc4ca89a10236122c41942078fae29d4560804f15d60014322825d0b6e081c5b690090e8e066c542474795822bac27284e705fa2ba4199831912e5081e3a3873b040e0c5c18d8f7f15e11f5e002855b0abe037407a87d315822bac11287d68fcb04641e847d3842a156c2af87d314ea03d46ec85bf15f22bac11e87d7948a046454a47d3842a1f4c3eb8a7d0b7e083c02a8a77046e28f23ebc23914ed1f4e10a855b0abe03d46ec85bf0fa6046454f8239152d1f4e3e9875314a51f4e11d823716111d5e2ae855f071a0e3c4704753847208ec52345b1842a2bc4583821f046e08e42d88ac88ea32ac45778217158d1bfe32280048de316fc2c246459ff61bfc378864515d51bfe7fd821515522ab410f823715460ef452046f1842a085c115822d15860ef45234645843208c410a8ffb15820ef452245b1841a082c2df805514a5161e02a820a8a4b2c145778525043e2b1a292c21515de2c1411b823914922c4c1dec05506d716fc10740f1929e1b544a6400592420dac1d9800501e202ec12e82cb03d20a8c14d85250b0e0ef4801872d0e9a16c453a82ad021a29ea2d8c3bd20061cb43a683b30e120ef480187330dea1cac6fa80290176)))) (q (q (ReplayFast.packedGroup 6 0x29b46754b07993e33041328c94922313e40ad813d1fda3e1417289108fb3304c3ec8b0685df0bbc65642d985b232e216ec2dd05a60ba465742dd99660b74695503b891e0f547694f6387ee12240708f62a0733ffc2cf84348da7131436987129cdb15147365037838a304281ac68f06613ab67038ead006a05520dec5790b7e19fc357412b8746070c0b28a69025606f2819c155031d40c6030820e9c8737a435c8f1082ff05741a4817e9b03187c2c24a518a9236045284d398b3a1aaa658c2af0e9e1cec39b47438e862d32616c68b0da11f4e24d852f0a621f4a1f8c5a107e130a6220840707ad3046289856c86d3128c4aa83690cc50ebe311845c85e7106472142f1934a268436d897a85db0ebc0f342df802a004404942db851616c216bcc69042e313a16ac2d705b60bb417782d518590b5e17982d7198a0b7c65742d785ae0bc465842f39822305416c8c1885db0b6c61482dd18710b6e17982ed05b634e27b0cf61119540be00a8011011d40b668e8cbb042e336a6c4c64f05791d262cc82f31b1103960518b6d01ca1c043a4502b8b1e079a52ec31914b940a610c81e6a04f080c0038250a04314e40df4f7d86863df2721c5a10be10fee2818e4280fb145c1fd801b00fa107a80fc53f09223ad280dc0511f4140660e88e549dbf3b7c1c7501785261d4a809c1cd079d02260e6901302c6059c5468088a02707346c150118a8e287a807c4fd0a82402e7818a6a9cd707347354c79849e092402a8212989331e46244a5d9bea0a1c52e857505793f8e2c6840900ea3f8c1eb41f395820a840f94e09838605943458e088257382426c8191031a014401a812aa01300dc800c5a303f13ff605882529ff7127424c81549fb31b544e34e5182ca065c0dc8123032a3942578c30915e13eb6025801f01fa01c27c9cf9300822b040fc82a10af63e0e058825a9cd339a409e87a50e3a06727b9c01101e513367ec8f828823131426684109a5f072477d44b98a1a12e2520c4f90a8a3dcc52084a8997332e46588d3905c234ba65cccb9198a0b3c6a34cb9859a0b5465c4e238a1a15347d68e229ff300541074fef845e3fba7f8c09d018932de02a823f0129327664e8cb70446322a624cc43188a08e46244fd99fe23f64139827517b53f667f88bc904fe3f627f8c281050609dc5e04f839fe23e0c5cb82851fb13e0e13d8f829fe3329c5cf8279198131e67f8822f045631e27f8cc6d0466319a303c60704a93fb609b87e891db154c29f8f24898f126424d867e88d3131c23487aa89d703ac47681c90a5214b423c84eb03713fae20483d69fd30c8c28d4fd385162ac2609cc2f186a0bbc60940e781ce06545294f558d163c627a1c1391f092a0e0e68a8286170c2c1874acd82e60cc2518c1390fd11fd61c681ac88ff0564275847e8bcb0ce41e345db8bca176c714479593fa1b6451844c18f2636647aa446f8e4a11bc3ca84c108e119be337850b0fe923b60e488ec871f13d41c7440d822a1032304c6091599104e28184128a3f122428f4ed389ea3b4a708c4f91c213cf627a8f3c9def1a5c7a14eb989f23ae2305cef70da110be217860a9f9b0bfc7e3c6550cfd385626b8e149f6b122c7ae901a9f5717a43554fa793d61b6450a4f9d869a0cf44e74f9b94021b6451c4f898c3e192a7c1c27d17313dfe24e849b0589060603281809ef7142c7114d9580d636520c0c34703013dde2ef86aa9ebb366407081ac953713f454d45d78bc2175c2c24e5b8c6e396a185cf5d061535766ae8d0d04ca349a7b8c2450c952a6e29e8a9a9cb710b423d455b8ab6396a1f4c3e9096d3d8636a88cc8eff1dfc3e14f5581c206a426684709e5710b47954f5180c63a42785c53f1e153d2634b83a10da13c0621580e11e0111be3928d990f2a1edc2374e3f885a3d5252dc42d14b5359627081671c7d06be6b281ae9c4f389c7074f0989b23c22254c139095139f60ad83511cf938861bc8dd4897b388425e85091b791a4634886cc92eb12344ba4f358b4e0fca799c0230b2a079a798c04102a93c8603184108967010c2594f1b850631ba73ac24d048e178c0fd4775849a39d412347418eea1d02359c4b70d66388278ac27313213c1e11084e28da736643ce46398c721b4a782c37d1ba93bf631182a29de7169c2d28e1e9dd700ec0a84ee3874e1b32767c3a1079d3af6043812493db18dc4f64e7f8c1a28f4138827d19d139ee028801a9c5b39ec0d14dfd82b605844504df3931a261405f83d50fb9379642d884907aa21426eecf1508b537562a380c30345373e4ca80e11065372e03c8a8d0241370e33a83e70979362e336865a9ad302f40d147a187aa1e846424d4b9f4e034a688cb1b0c6e14a42958477190f13a43654c8589023c6a5e8c0cf0249292e1f38a4a87230e444b94bcb9e661dda5b7c4b716de38825b8c0e108563cd40d147978e3a1e5a5adc4f70cbe04f41bd8df0969318dc4ca47a18f4213dc2a184a49657169c1f54b2982d2361221bc609086d2c9e6a6844717ad2c9626f86ca9647143c1fc841e952f0fe42878f77152d2c862d3859d08392c7e3cf84a4963b32146f08c86963718dc5ad856496331a5c36547a18f2a1e82235c42b0f261eb4263846a962718dc23d4b0f8af6188412d829e961b01ac0c04b0b807a2ab2584c5791e612c1e6a382ed1971) (q (ReplayFast.packedGroup 6 0x387419d8964832f071c0b28f288287071c0b28197208e050c4cc41959346071c0b281971b0606540a183a3206e261c1cf896d090e25bc4c78c051326258a4b6c39f12da2604602895f1327412436a8992832b05940e380eb037214dc0ca847909ae294a4d1d0371341265e3118646930f261c4cb84871345264e4c184871325418e5a3822119193db61238f6d049d359e0b28d66a0c317ac3254d198432346282ec2b903253c5e347850098d70e8434b8c6b0d9912ee0a584ba9c77052c82945018a223c5a1fdc0670a02056c71d86a307f5103e2a28503081e3212821c1c91d7d10762888e450bd2380c2a486ab09d2107281dc68f1e2d38e62818e389da30e9455a43fb81c2056c76883fa98ab3154762818a9fd707446084fc38a8a39827afcc53078228c22d5c1b501e9107620e90430b563d7a7dec4e90d123b6a03bc4f507aa12041fb80769f1304f45384f5394d637440d54d179af229ea3b6c6870d6e3a0c3b686c0877b090c1de4cd782d22d4c1994ccd82d22d7c0c84cb58d1a17543584c8f991e345c66b82171969323e6668ca3043e323a666c219045633327a1c68d0d123cfe3258f470c9136de1a38db69e1f385c0be4f0d873e0f2a767c1c7079d053e01a814e9d330e6c7f64e4f839a0f423adc65f067e1d6a6d8ce0f0c913366345850b1d31332619e8fbc86870d0c0ae8e1b1c2e358a643c0251fd531ce0e68f0e98e30e8455a86331ded31be2f08f8898db142c3584c6b8d1614542ed86b098cb33641178cc898c71dec3db84c50ac531860e68ece86770aec19d8d2c98bb1a2c6168f530d99316e3458e431ffd3166277805d037d315602183ec839f073c75f4c5389f23d0a628c4ff14ed06060ae818088fb2c4c23e8535190d1c9e3938efe98830ddc1974c059d060ddc3b8871b1cd92e3e0348b8e979712447a04b8f8a8640ea5c6c0651d15255e09b8956970b2f2c1e34b81838e2982518c54514612dc62a38b7092af04e44ab4b219642192a5bcc4c31c9d2c6e3348e0e8e7f2c6c31b852b1e211c0629f856281c7013c6cd80e30e021cfa5a0c6a30ba12cfe2d08eee965b16d41138db080df012c0128593080e30a4082806e94bb004c1634955805e255242ac12914b91f7e6fa87de8f8702443e0c01501a11efe05480d08cf316d43e043db894600ac38583da8a1300e479f41ed8886042c4224045818602f44004027a0be07b42848663004e00dc0228263167e04242d9c0c310a1011682f81ed0cc614240138037008a007482e85a904ba2e2c59685b317260c147e18625042a160c33c867f0d3617ac24f9061171d16ce82f81ed0cc614240138037165a01145c5825d20ba16a43738b790cba128c2d987bf10b6043c5c647bf8cba00dc59685a90dce2de402284bb0a1a2e1c1758179110d198e3318b8104be2dfa331c27504c63102284c50904f2098c62b4509971209845c0402784ba41742d481f7042a2ac4165905f1bc60bdc0138b8717262e1432785b31b7a3c34201849f0bda2e3c2c586a10a1217422d9cb9305ee2e142d4825d0dce2de45c38b8b005e128c2cb870b0dda25543128b9317162de425185fb0bfa16cc41284bb09ae11dc5c6848f0902123442a45b390b6123c5c64027a0ba097455885a90dce378c0fb81ed04c6318c60285b30bf63184013849f094631ba2d9c25d0b521892013c1ed04c6315417b8c5320ba16a412e86e7180a318c165864f004e16cc6de8c590b2e1c2c376844318b516ce10a84030bda31742c585b30d4214242e741eda0be417412e8c51170609b41348c69188616a43738c07004e18942fd8c7120c631cc0f68dbd1b52011478684030bda0854558849f18da0b2c17b858b0b66319463385cf0c9e1a84284c7c30f7e198a0f6c25d04da31a41348c430b521b9c60380270c4a418c639857f18d6128c0f680bd10b507b66398c6b0b2e09a4621826d18d209742d486e7180e128c01384bb0a12142c0f68ab105ee3194633870b01861bb20f6c5970b521b9c60384a3006e2d041c282f703da319463385f10e1631b42048954a0c7160c1828fc31bc619e433f8215008a00dc34d85eb093e31ac5a08c6d20c3163420483d90eff1dfc2e8505f84ba035a82ec25d18be035c82e4de3860a378a637cf0d18b1317e62f827d04e2314262fcc5f04c631ba82ecb83172209945c04d67810e359a82dc139185d3d1628a868f1e8918ee2cd83d90c761f42305c60b071d416653085391b3d415e2a28139071a0dd43f4416b82d613ba82ac6970669321609c8e808c171e6c3c98c8489531514254416f82de182a829c6731ef5414600a80d2833f151409c819e8bdf17bc821504f8a2241360e5856ca09736640d550498a32039a823c1cf18213c062428f00a08b19cc25c4b71817e12145b850438a2a1092578c5ad15e13fae2c68fea8017002c0038319057a15d410250278b6e17e481350419bea36cc6cd857316991f063e08202a07f390c3204fc78d1e146475886ad0b3e3f1a81ec353027201ac76f478791ce1bde485865f120d18e6714863880df1e1c37b806e92ff15744bf4d7582ce35d27a8cf5118853de61388c929ea331441348b829acb217c7bc885a951f2a3c5004cc182d205941d34caf82c63592088c0bf1cba04440998f50995b1a3c78c4c138d1e371a583c6071f7e1b2a536cb071f16) (ReplayFast.packedGroup 6 0x290c540820598322a42000c4df09c207f419a82c515ae0c6c10c8499057a0a1c3958001084e081456f856f205200c40118ad906c73f7c521400184321264000804d205240ac521859b15be3f7c56c42c585960b3c7bf8ace857b2b5c18d821904020d8c5698ad7063608642ba82c5159e0af400481fe858b16d456f8ad7149e2b8c18d84df09c207f419a82190936127416282f905f62a04572863f0e922b84399878503fe1264027804d14e6290c7ef8c8f15b2297c22386ec86c72b5c26f84e103fa0cd424d849d05920d8c5674c8f806612740538e7a9833126424e8b9f830e05423ccc499093a3baa26ac21b00460b9c0bc84d5205112561eb8799092921162a6845e903b101c221881d0bda2112142c26117b509c65cf8271175209bc5e04271850a09c46754b9f979233d41368d22947b39fc51e826319fd2e565ca827504fa098c64d4b95972a2e7c12f8bb8972b099413b8b9497cb19ec60c8d5d04f209ec5f24c199aca0aa45474c159b7a2bc470f4a6f891a23ea3d3c5a5098d0b8634d87a705c21b544ff49c189ea39223ecc2e114010bbe27486c908ed07b620381ec85c31e9c36c86d714650b763ec82e114de30541748c3885b30b6416e8cb885b30b6417742e593820f544db42e18fb229bc17082e51831138e2238c4c84a317e404f84e31b8209425e2c10b00e12a2e096815092232a2c5e246638cc63d42265c545122111a62658468991700947f14c4d806231320bfc50502fd01de2a180768edb140c776439987321db25e5c53f179518ee018863a991305a482a4c8589f23212528c50714a12c1e34b8b069853164c6144c5d8d1640e2602c2751fdd257624e895c95fb09946024a87822a2bf2254c4f9095125562cb895492cf00dc65b47578a82404221bc2970ead02de05b84368cdf1534337446b8aa611aa03fc00f00fd11b6242846c92bb13845434915819e3bf246cc68b122a0e8446c895c92c7374453d49158d1640e462e8a4691b3382452388d9122a0f440e881cd1dfe259c4138d990a821edc3ea85e912bd24565238e430792382446c8161071240e452383170c4e1b1c2f58e031e4e1f9c48a895f1822258c4b384871ec6323c41381f5052625840924c7b84862d7a636c68d0b7e3ffa2eec5790b021a342ee8c6d0cfd31ce2a08fda86fb0df46b44c6780663cb2340c5910d3e1a02632c4cd0546254a631c17900e531362cd8f970fa131161d480e7076130160518206978709dc13e8b7e87d315341f4421d9786087464e821f044e32925e1cbc318ca08ac1198cce9787322c64482391921087610b821d1a312de618c89aa8a3b0ddc15d839702c20cf47f68f850a3a2de25d8c1e91b2512de70f8309096d2e6e0e98efa876b0e7434383b501592d0e2f58e9296030e240d544c182723df2237c5410916038423784c118c52bee0e98d9c958715047304a53874629a251dcd0519e209cc64c4a3586ae019c74543af819e0eba4d1c3a51b3e05c4810499f8a8238d405e83791f81266e6bc8e3493330e8c7674993838e263e07383ce923b24746508c9704c62e6a177ccb9131e0bbc16e498f99720b9416e49878a321a3c7038ccd19ae38f24c0c1c50a9639524b8c7151e091c06241870092df14446b744bb8ce612ea4b6c37f158512ee28684ba92c30914804493d9df206aa491c541079e0f441c483711eea3a2248ec91d04ea09a4676491d9786097c5d849198bfe3fd248bc3791ad118b61bf89528c5718ac2b9862c8fbb150449e47a78f4e3e6c51a47a7947628123bec0c3017a214a1b6c6210ef90cee2d68fcc863f0f2c1e88119036a2bea0cacd5f053503ae0078f7281cf03ac81b80e7106603ac0e58d9d1f1e3bec0ca888d063e260c4c5899b0643140c1ea80bf02721f7218fc505133a04e46f94195a09e03ae4d080eb0746050c0e1888d073e25cc07383a3063e20cc4d38541064225ac3398194863f039c41983a30a82057427f89a7064225ac4ce8139032a19746f88dfb1d720de4490806312a617ac46b419582ba3ba435589210bd20cea075c0eb032a2682075c9a107a2039c1cf83a301d625841c4831f0a820dc41bf8953106625cc4d380bd0d0e1adc0d187130e2a1fcc3dc86c10faa189c6ff8984867736dc4c2431f92e60cec44640eb8746269c1c4839f026615041b886b701d61ee418f81a10faa1c4c3b5836d0f4e0c1c7d589848f4f25ac268c2bb12e50c7e073883281d715047b340e78746269c07589a10aaa039c0e3839f09d6367477d8f8f12e626544ce8985131a0574343849709f2150c1fb83d50f4e174c64240e781ce2232075c0e7111a03ac18f83a3067725ac19089a6863f03ac07381c7073e0e8c0cb837106fe22340a1833b0cba1aac77485e912421bfc18f898486771f844ce867318f63ba41a38920863f0d1c626806b18ce085c5a185b11889065e0e383d081d70e7c4b940e781ce03ac0cac6610746269a075d0471341039e82480e702ca071c1cf83a3032e359c28c8e0b1b0606540c88e1d0102161c72880eb063e0cec48b431f863e245419dcc8f20022ab4355431f892e0aec19d8cd3160234b448c891b12460c7c18e84f507ee13447414197873e25cc4d2896b0eb6039a0a1c661134d039e0a183a3032e267c07385190daa266a073c197073e25c40ca8165038e31cc0c680e7123a))) (q (q (ReplayFast.packedGroup 6 0x312016c00b14862b2c0048ad304e62b7c0ef8ad9005a0a6c4a9402d80022afc02a8acb045600740048ad304e6163c0f187310ece00cc08d8c19150200b4201809102ee0b12016cacb045600740048ad304e6163c0f187330f0a000455f849b1e2a25545718ae50b863d1a005cadf159608ac0048ad304e6077c24c8063049e244c021829b08121c1c56c400995222b2c115801d00022afc24c8009001601541f6803302362a04016803b04ba09dc06b8ae108721c1c56e8ad90b36079c399878507ae100c202809304862b7a01dc3ed150200b40008abf0456007424c81e10e6a1ecc01d807115be090c7ef891315b20a646268ae108822b72038c22b168100ee1f68a81005a007411581e10e621d9c0008abf00aa00cc08d84030126024412181770965002e0048acb045600740ef8a430076002c56f824f0086012e2058adc8087008c00e822b03c21ccc37a8001157e26440068ae3200a29ca01dc0230932097413b8ae10e0e2b6456e859b080e079c39987850dea0f5c006843914e6045c06b400b9486008c115801d00022afc24e81e10e661bd4005800d14e6016c053801b00762a040bc82e6801b012c08180708017290c24c8403001a2a0401d83f1001500365218023003a08ac0f087330dea05e4180800b827e2b62004cacb0456002c00e8001157e126452f802904ea07843958733050e1bf437a800d0172290c0848009080604fc56c85a107e20fac0218439150203140bc800700d900260848fad00ea01c4539817900122a0418382f915ca2b3c6c48317121d02e62df8acb14be09d40ef849b0486244c039c36d053d003652f8029003a2b2c115827503c21cc43b38adf058a2b7c565822b0016077c24c849d09ba137c2698177001a290c127817915020c1c0a88ae50d5e010c3508ad9084610244a0400d94be000455f85330a5e126424e805500e6084456c8039003602e408c800d10b5084652f822b04ea18ec09ac40515b901ce1f68139150100360868adc801700740008abf0932137c26980731502002c521800d159608ac1088adf026a2b9435786a1027226fa09ac073150200b40068a91159608ac00e81df00022afc0058a4304222b7c81587330f0a163c09a817700aa126424e87a715c209dc15e80330236006c55189570806032c09c8ab707b22b6215ec7a70579084624c8243027224a2006c00b148601cc540802d003a000455f849b09322b2c11584d504863f7c108892915b20c5c2cd84a303ce2b94398859f0ece003433e44d580e62b2c1158a81005a007456f902b0e621d9c56584b395be0b1635183c506c104d60398a81005a2b2c115801d15be40ac3958001157e002c521805503be14bc24c849d1252107c3d38ae104ee244c14f8a8d0066323c40a801b012629cc04d8ecb026a0b14493441f95be137c2698ae50d5e1a8449542c581be1b72005c073150200740008abf0936126427084d300c608c40bc818f10ee226c0058ae50e92128c3998ad90dea0b142df85a115960c042c2841f14be042413a80751106100c30e8af6883f2b2c0ef8ae104ee0a7c4414301893200fc1f8840305cf2b740878074858b2b9426f84d315be1abc350889c801700740398a8102f208c40168001157e1e9c5708f330e661e1437a82c514be0b9c539804b001601b2173cae1093a016c053801b007e2b646148adc858b1e9c57081df01760a0c15ec29f12a501ce00e849902a605dc24e8155006a290c118804315b2166c0fe8a5f0052079c39986f51596042409f8074803b0b2c17382e9059e2a045728acf003a2b7c11981fd14be12743c1830115b201cc52141fd80763fea039c7a715c2007456f84090506138a00ec59f098d00060fe80010596257416240018432126400e87330dea00042cd85950b32163c56c8ae115ca2b7c3838fdf14be290c014804d057a01c4036840302f212cc540400180020c64567849b062e1274164400b82062b2a000c00114be00740398ad900621ccc37a872b1bea08640fe81df0016290c0268a4315b21354565824714862b6426e84d315ba107c203810f1035135607d8071027f101c56e400b83fe013c6478a7280030864000801d0e5637d4143873300e62b64018813f09aa002a0cdc19b15010c0624c849d006a0c040aa44d5893212740cd8a81006a0d7e0a88129830e2a42005cad300162a42006c69b06bd002e3c283c907da2a0400584d5084e2b92005c1fd09be13841998acf001604a4006804f167229ca26ac49b093a0bec16344278dda110c56e43ed8932127401a8b9e827f00740398ad900621ccc37a8731027e08640fe84991486013415e84d500da2a040bb83ed02a60c1c17c8ae5159e193c30a43ed8176077c569827f05361d1a15ec109159501ce0398a5f0052086456e82bd0072010c5218a81009a042c26a42bd95ba297c39a87b30e661bd429784990a4e0af456f85b50b9e100c6ee83ec857b12647ef83f11486100c0268bc480e71cd43d987330dea086424c803f057a2b7c7ef83f11486100c011804d00e6318c0bb831b8f322a0215ec499007e16d42e785cd08061a8478e8ae4803b007410c84990635000610c81fd0932137c2708335058a000439c872d057a0c6e2cd859515b22b843838a5f200609d456542bd80021ce439684df09c207f419a82c5003b40a400e8023005a) (ReplayFast.packedGroup 6 0x2b945688a81159e165c1ed401f80022a9400d803b15ca007c56c802114be00ac56f858d15a2010c016830305ee2a0456784a30e16109a021c001154a006c01d8ae515be2b443508acb0472134c26f86af0042297c00f8ad90a5e149c2d48ae108c209f4223894703d6256a016c001154a006c00e803b15ca2b7c56886a109a6137c357802114be007c56c80370a5e149c0fd829515c211840168447159e0b4c4dc403b8936126426f84d30b5a0c14358867c804300840008aa5003a00dc00d82931bc62b9400f8ad915be126426f84d303fa2a0456886af09460bac35089be80430004552801d006e006c1498de315ca2b7c00f8ad90b1a0b2c18182f715a22a0456786a1005e193c09a8368803f2b7c0008aa5003a00dc00d8acb0932137c27084d31b7616bc56e80210526323c7a581f71bc629cc17b823f01162b943578107003d008624c8001154a36ec00e8add0b5e2be456f803700362b2c29784df09c2149c2698a5f08be043414a8e9b03ee378c17b823f01162b94357801f95a22b3c1998abf0d420c6441d401d95a2290c00d8001154a138426980211502063c0bc801d15be00ec00f8a5f007a0a4c038804b1bc622541758ae4803f00740008aa509a6126426e801f1596290c084803b003a2b7c0008aa500360084540817909a613840c7823709ba2b642118c8b0812111c44a8ae105d61e9c572403b803a2b7c5218001154a006c0108a8102f2134c270818f0932137426f830515ca1abc35088c309462b6400fc4251b7500765218001154a006c0108a8102f2134c270818f159608dc297849b0932149c2d1801d14be007c12085bf10fe161401d830515ca128c56c8af91b52187422f403b94be006c0008aa50a5e149c71b8def052a2b642308ae1088e21f2010c499093a01041818154803f2afc026801f1596042411b817900da1bbc010802d159e0b4442a402d893612741634021959608dc00d8001154a0b2c17b8855159d00760008aa50b46290c56582370036137c27084d3007a0a4c80b81fb0dce090416582f71502063c55f8333159e00840bc8855009a0c643778763110a01b4154835a80372b2c0008aa515a6006c165801d00760c2417e8ae5159e2b4432783bf00ea0a5c0f481f115c200b40218a43017208dc56f85bf0fa61f9c18b8680808700740008aa5007600f4102403b8086007400d8ad315960004552809b15c209ec56883bf12b207a4565849d1272087c11b8abf148601546478a8d14e600ec42140b994862b2c2e5823b009601c44a1409b803a000455284370086006c5698acb09be138456883bf01360bfc56780b9047e2afc1998319139d02e6540804315a62b2c56883bf09c2134c521818f02f222b204dcad315962b441df801d09321c1c56c8001154a10dc14b8043150213842698ae50136128c2cb88a9031e085400e801b059600045528c8f0b6208fc5398adf157e1a8400587df0ccd010e5408001154a006c02182ff15ca0ecc568809b01722b642518499133902e60008aa500360bfc572801d05962b4c565849b0932127457c870708722b8413d85910c2e1f3c3b282c9062e0d6c11c823706c62b7a04dcae515a20074565849909be134c0bc8a431522323c08d8a7301362b647ef8adf0d5e2b74350810710bd026e5728acb003a05e45218c8f14e62a4408d8499094600ec42d404380860004552801b03d201d6569837912a5010e5408ad100362b2c24d849909be1384269830b0d6200b41de8a43031e08dc80e402d959e2b4456584df09c22afc199821f201900760008aa5003a00dc24c849d06be010a00ecacb15a6297c13c801b00022a9400e81e912a5007652f8a431596042400e83b315a609e400d8001154a126424e84df09a601d415081ef15a208dc021830915ca00b456f86af0d422a4441081cd02a100b65658237159618fc0168ae3157e1c0c783402d893600b203acacb122608dc568401d95962b4c52f827900360004552801d03de25641df8ad0803b126424e801d02a2010e569819b14bd00765698a5f003a066a016c5bf06d9007652f812900022a9400d8acb15a609e456883bf12b207a452182371271006e24d849d058e006c00e802d14bd00765678ad300022a9426f84e1007a010c5688333059a01d412090008037126c24e82c7159e2b4c00d849b093a0b1c567802d14be2b440218a4300022a9401e8acb046e026c800801c8137010c0008aa500ea09045bc8abe80eb290c56f804b136e01c626e84d30849010e5658ad300022a947c08ae104f600f44b08adf00362b441df8239008608fc55f85b5063237aa021cacb15be08e40008aa5155a107a016cad300022a940cd8499093a3cc200ecadf00c6000455284dd09a637bc56c84230812249200dc2cd15a1002e2da8d9a80130b843ec400195a2000455f801d00122b4c56583bf04e608ac005801b0e621cb43b3874d055a2b2c01d8a7300b62b4c1df802c8077041c56e402d8b7e083c1098243062e290c1ad810902ee05e418d8a5e80372b2c115800915a609cc00e81e103c6006c2ca8ae080172b2c0048ad304e6077c005829d12a5002e00d800b1521006e24c803100522b643838a5e8017000455f800b14860154565822b003a0024569827315be163c0f187330dfa126424e802d00723cd4383801b15ba10e452f809b021a)) (q (ReplayFast.packedGroup 6 0x13f429c85350ac61b4427684e9037611dc0e388c1091620120e0c16510e60e8c61688cb0eb623143e288c90a820ddc35c852b0e2a06840998b6f09b21b420dfc099115a05647a441658d6a3d244508155872e0554720415982ca056444641658d7214e4295855d02ca10d45238c5d0b721fbc33f416592d60a4c3638165079e26840e686c70a7229a431381c103b606fc09e890708de077a0dfc1db0c4e06fc0f0837714d5078638b879f03be2a6c31b8a2883bf18dc51241db90b613cc15241c18d861b1c35c86b50a56066c09981e103b6204442f81c11079076e31386b5037e18dc0e2ca2913ae24140e0c3771c9906fe2a0848b08de242c1bb84fd2015059614981590d861b1c313896b01321ae429c85310a5615744ff88ad06ee15040e288f702ca3acc0df81c101ba210c0ed8a0109fa0cbc4fe850d03360af4277813313f20fd40d0848b0f2e11c20edc6c30d721aec298852b0aba146427785c100ba11d42c285db07c627e435489fd091619747c441c592d602641bb8159115a0a4c4ff83810d8e1ae40d382c5038a076c0ef41c58d721b1c1bb82c50a56280427e832f13fa07140cd429382b21b0c363896b01321ae42958293070222b41bb85691caa23dc16281db03c2066c4fe813d05590b1616189cf05760e5c69842938a56056480c888c82b3056414989a0857b14e42988aab18b10a4e75282928533147441e429392d60ddc09b81770d8e02640a982990526074c16242938a560a640bb815312d60ddc09b86c7013235cc14982ac85330a644b586c30d8e1ae429582bc858b207c15642bd82ee054c09b856509e2143c28882a50cf630c461f8351067a0b4c1748a1313ba30ac60b806702da259c36f42ad8cf60ab215cc3511f5d0a6e27c8c40853318dc4ca896b06ee056409b8177013214ac14c85030912120414d8ec31d4a054c33d82a51d5e0ab61c08a8f18710a961bb885f065e216a14dc6b90a6a14ac50f8e0f0c3e192c2d08458853318cc0ac86c712d6026435c86bb054a0a6c50882991c1e175c242885d0c960db42d385a912a60e147df84211f0e046c1e6429b854a14ac3e28e451d863a9414d8a131cfa283a14cc6b90a6a14ac50f829914210a9629589eb1c8a27fa14dc52b121223dc7228eaf11f6122440841598d8e25ac04c86b90a7214d435a852b0a820a6c31b82a502b213240ad81bf120a383c72f87dd0e2623b4243890107be23ea152c96b0c6618dc35c877306a20d3c70782a51452252c77485df1e7d0a964b5877306a21f743618487130a380c4d2429b8c6e1f7414d86b90a6a14ac15288591c1e121c241884907be2142152c6b919920a944eb84870906383c4e88c6f13a90a9606e86b91c1e0a944fc8487090627ac63789f2854b150472f87130aa214e435a8b81054a13240ad87ad120a10ac243890118de23ea152c5411cbe1c4c6cc87730ef60d44482890b090e31ac47d429b8c6e1ae429a852b0fba124c2458491141a286c14cc3df1c1d0a5627486d08527074c1e74287839a05a46c142298a821f5204cc09912d5087602786788423096c10042098d161444531859f0d6108162d68e2883f738347d141f387122ad20f1c50716dd076e35c869703c205a4298855d0a32207c0b6818f03b6368c0438b5e83c305a4573833083bf1ae470381c595ce376a0cdc50d16dd064e5b889d6813302640cd837307660e0446f838d03be1b1c63e81c5032626920efc8df071a077c69d8339156a25ca0efc8df071a1ae435d86c5038a269462d85e7111a1ac41a6813709e23e120e2cb5b0db6267475289a083271b0c2f586b11ffe14440ec409983360dcc1d9838111be0ecc35a85310aba0e34490834b1a761b141d381c5078e1ddc3bc8d990ed61c5404c879d032639b4446815905722674199850d1b4640c44bf41c592420d2c1c68d3b0d8e351429a81c501ba2c4c4ca84671a7d071649082a512a607ec1a5838d1a761b1c63b83b30d721aec0d68bfd0e423e0c08b8f930e2a19241008e6d1bd237bc4ce882505e1066e1d983810d721aec29c819b03be1a5c0b883a5037e07142b08f8303c2077408b820103c607cc00982c7066e401455a41e38d2e1ae435d81e284030a6c7c3895283fb16a47d241e3866a0cc41048ae70b0a078c150895317a609c41dc8a3c83c31aec0ef83a50a7205c40df8f830d2e066c1b983b307021ae429581c103fa0cd419882091ada2b9c00c8013165216140f181e116e600840f341e183c2143471186b283c319ec16e81eb03c2254a0fec6970d7214c42ae83350662016c1078d6d15ce15e46d1801303f2146458482dc83f720cc155892083cf0a74536895283c716a42d282dc838b0ecc1c08373033607140ef41e184ba03447c385a917ca09c20e2c3a502e21ae44d081c5111a0d3409b8dd715ce30ba0efc37312e60ce435c82c307660e04094419b8d7214e453082c306e60ecc1c084d118e905563938770827f2d541148d20826b146471e4129857634aa05cc25d0dc901d624d807481372abc1158b0280eb17fc73840718446002a036c25d1f7d010e0218b10809700546b5404381fe29f201dc49b1e9d00b6124821d1225008611f8b5e803f06d40ec401d843e0c642db8200803714c4592400189320004552801b003a007c2d889611fbe0a4c14a830506060bdc56c8a5f15c2) (ReplayFast.packedGroup 6 0x1c9c4644735890e23ea386c70d10e51cce09e860a8e633f5c0f341c59cda07143f5472d906a20bc41e472b87660dec29946d38a8a06843698df08e4f0d0c4ed44158a9e1052388c37b13851c361a188ea8e170dec44f47038c42178c32546fd817e0b1237bc37503451bd610b8cbc8ddf073460846ed8bd607a463c431b83d225b47d8829c828f051c18d46e7839a29222a1c5110a851b7631085e10c951b1600790508d870ddc74c446b890a11aa35dc09915711ace38b8e311edd1abe35b839b035d038607083f709123cda348caf515323774796862306b51a1609b8e3888bf0374760435b8c9611641ad845e83b7076c34845a18b42005c107467f8c460ebc7ef864a8cfb3ac42f58519196a261a32dc1d707a118ee1d281db1b3d18760eb8a488bcf0e0460545db850a0a7a2e7c5eb0a2a0ab22e0ce430c9116be04c8f108b5b18646c045a18a3232d478c820f16be003c819459f87463aa22ccc0bd033915a6245899e8acf02f41538bc08aaf3aa419745438bd60ab21fdc48907f514e6342875d057112f62888e8e896f12f46de84b6897b155c60a8aad097914ce1ba89b48a5f00f4800451d912626bc4d989ad136204e41af428d92720a344a84475891a1f72238c47108ea09cc13a8bde88eb3f446934471998a32ac13c8ba084cf28ec23a826708e111d623a8cbc89e30734789400b8dc6002a276c00f002a0362271c11b07a113862c5869d0439137e5aa8c2502f2345226ecb7d166205e45df44d596a2342c269cf07198d13465998bdd1e0e2e9a259d0410e9511d651d8261194511c6682825f1a3d11be6238c570503097c634427b92a609be536828104de098413d8c9a84df329c1378c92850329b47c58281152509c6138895288cb056c254879b079636645804461913a17a444a44278a862702212c6470b72192a211c65d1f8910862468c72883f123438f42e399f20b445ef82631a190b4613c826117750b3616882cd18450b4656482cd859a0b8c1688d12859b30941668c20850b047c811864684e309c420f842104c60a12210c41f1a1209e45dc441f84f609f41328bae87db006400980d887c7198c4a943df826e14721edc32b0646196c37843d991b2221a1e3c3c71786312c13a8b90878f310c78d8b8285c3259409c888684d72e541354283873628c2135c2e104d60a0c7bc426b972e09ac5d443bf8a32197471e43b98b7617c21b9c019002603421b4cdd51af21c021b1c16920690d7e1ea848d14ad0d6e01f83f0869b15e476a434b87423222147c88d12e6237c147899c831b06340b18a7e865b0cb42e1820d041e1a5c566433780822b9c2be81f8865f1a2c04c86cc86370734040818a8603258c05642f5948e3a5c21a42eb8c460ebc0678915054236ec3048844835f11dc23c862701ba06bc36042e982721c446b142e782c231ca170cb95194e33d41348bc885bb1c6c53d42c59c5a0f1a161c15315160c3215ec5150d163a8215dc4df1b0e38ba156cee91e861ac2152c37b027a39b414dcd7f071d0a662c9802b07ad03ce05880f28527142c27741fb8a9a3a8a0f9c26502062bf46df82b083c314d42958fe083bf22244b441db8d721aec0fd41c58e26131482541c1872e28c20ddc137069e2e320cdc13d026e22a20b7c0111dad056654e8ada82530d4409d865f1869026629c812902b2294c04c897a82b3056404c812912f614ac80c89a082b3056446f41658b42167c70f4159825205644b581651e9205bc61685410a6a1ad40cd87130e2a36643dc81bb0ac61b442748477038a121c38086b502aa1aec4e889d518de3e8a0ddc4c509fa06ac1cb89dc833730b435c86b50a56066a0b7c6b90d6a14ac1c483a102de316c0cdc37714d639b4099819b145e39344ec416f8e26366475b897282cb15042a8812902b225ac04c86b90a6a1ad4295837702ca0e2462d8a0109fa0cbc4fe819b026629ac8078f530e2613246cc87ad035a119406e847b13f1059604c86b512d605544e78159156904a60ac896b01320594094816f0a8206ec47b837719923fb40f989ce837705bc094816502b225ac0dd8f4902fd06ee0dd8c2d02b61dcc1a889a48377150409b8389074205fc1bb87e882ff3324475416f825225ac0b2813702b205fc0b789090a3a3d244ed416f92d60ddc0dd8159025225ac0b2816f03531a2c2888e430d6105be0e98f49026e1ad40e0850506a2076c36881df02b639bc3868d990ef603740b781c503520a620efc3510a0a04dc35d88eb1022391c15d8a770eb61c3c48387150eb229ec17a89010cba292a0edc3891f0a237a0e0c137121614744ee41bb82b23d24094816512d614ac6b98d9d0ace054c33d84d909e21b441c481bb06a20cf44ee41bb826e3e1437b8c3482ff04a44b5816502b202644ff88f70a5605fc7618a0082ff04dc28e89cf0a0a0d440f98f84825305940ac896b013205fc1c083771da21ae416189cf1f3a04a20bfc1650f8a02644b5815903760e8c6168a33053628b41bb81370d7614d42958f490da23e8c4ed84d91de605fc38787151cbe06743ab80bb07ce11820ddc54103761c5472f41bb8e1e1ee46288e3503763b444e741bb8a7214d41d18f490da213b427481bb08ee071c0dfc9d7091620f20b2c15912d60264456816510e61f144648541037e22840e087b90f8a23241d18c2d1196))))) (q (q (q (ReplayFast.packedGroup 6 0x315c623828112a50a9633780991e22142c58d8e72838b1514399403b807626920dbc62312a5055e2a98f248077055c224839300760aac4b781cf06820e540db837b038a39b432e8713026a36640d680dd06f639b438987931b3220bc39689d51e020a944eb8d7113a106de1a0849f05ca06dc4d542e5872a073c4b786871ac205844dd8835083a1c843c787230aaa125c4db84f5091e147c3d482e5137a0fd429081af885206ba1a0c34111cd06de78b8fc7036d0d061bd813d039e25bc4808811017e0a6c20e88fa85570e4c0ab844900761d8c36c83950e220aac1df89c285571c9c4e141b78a3232d40b4868f0b420cca01dc3930aaa11240ab803b098225bc0e7841d036e0e541a081691e2e04d4758865d0b960e2c1ba86b70da604cc5b980630556214421e8848855704d4347816907660aac1d6833105f6346a1c5c545104625244a180bf138235fc37b43418076055c224839309820ecc0db896f083a073c2a2849f07560e2c1ba877707d61aac32e8f2f06821bf21f5c395093e177c1f58341107a274415583d51a510d061ca8341060237946a4438b8076055c2248393098206dc0e7896f0716208c498894906ea0c021c5c519196a25bc20e81cf0a8a17ac2808ee90d12197433883750d6e0e2c26386fd907a274453d8d7f1381131e26383b512a6189c3ab438b93aa131c1da858512a6189c30d8642836f25bc20e81cf036e3c5c09a8eb10cba172c46a890110222e3c47d41b792de15141c581b7042a2404408873f06ea0aac37e41b792de10742a288d51202204447d83751dd229ec27a83d5036d1d6678b875906651dde4b7898c898f3584263872112e2214221ec545092e0f544e08ed30f361e943d6871d087a068a3aec0871d211d663a385271d851d2671790148b331a34344836c889315143ac8749072a415c1ba85990d1e1124288896f083a159465a86b10d5a14a42e5865d038a227c45a88bb1c26270403b879b11823664318847b0fe916660ab87590e92415c01d849f07660eac2cc896f083a150c3ae87659e5e3ddc1f5475d872a228445a88bb11020f541a08d488e931d6401d87488eb300ec0ab890d0eb21d8c4b7841d0eb91d8e36c89088eb3055c5a1875888f7037423d475d90e623ec46a903d12011d2682b88cc8e4f20bc4ed470b817e0a6a0abc157206e1302306c9a10db2269a260c393090b1b644d043c581763b321c9c03b134d0d4e51186d9143d06461d7895282af1124821896f0076055c447841d2086064478b896f0a221a3c35686b10cba172c40288bb116a2e3c440419192de10744b7819111760dd42a288051142220405f839306820aac162419186a606420abc51102ae1a3c74683c482af17941e2865d12de055a225c34313a9055e774837502ad06464b788bb0e16127c2f584c1100a228444f80bf0d0e0e4c09e8191033a1c4c38c864b0c921b743f987910c1a189c54b86c11182121422544c192de22ec3858805116a227c05f813d05370a6c0ce435392de14442f58ee90cba19c43588cb51176201445a80bf09ea0f5424787691f7a23020abc1390982275439380bf033a1c5c718879f071e24bc1a981568e4f20e481e88168bcb25bc20e44c18272151470c84c0889300ec22486d9007611241ba859911921a3c09c84f91be219746c68a111d0e3ba44a6444988920ecc4668a3713be0dd434787e11c0619747d38ee91d0e2542224c3170892166636c872688930d0c46642e1893e0b821dfc3bf03890aa63a3833283230dec4a9859905521c543bc83930bc9059e0b38079032110463c584108827172c20942e58a8a127c05f82e508911d1e2778da3206116661ba859912a51cfe46a834111d51cce6f6838e81ef1a1c2aa80ad02c203da260c4f909811cae6368b5e8bcf0ecc17844c79ac237441be4461892202fc4c4403b8076269220ac5ad06b50e9e0e49058870f15146b18df919090ce602880f285c304f4170427b8d2e0e9447041b78cba2c7c38b41a996ba350c69e8d3f00de2ff201dc03b035106ce0db841480771fb434583b301323c44319862f0c6e0cbc7aa855d19823ffc31f85df1c0639dc28c803b03660e0427781f5009610020b1c01702c63ce2104c3a718ed07d614e8b0b054106ce1c381f50366254c6d384cc83670a7413d41a9867206a425e85e70e160cbc1c4896f0e7e14445318e950cba172c0e28461113201dc44b41a9897a179c1d980991e2218cc3178627065e25bc39f85110d16157420e850114c6082474a81a91d7e131c395904303660e042778401001e00540fc80d304b628fc138472b90ce21ac437873310d9179e531865d078b12a43d2871d1c3506a631f81a8874f0f146344339874e0ce424f8153065e0e241d981a703b23d7c3858887027a179a19cc3a7065e0ce41d283b303b221cc24f8153027230241e28c0686730e9c19c45578f721c5449f43398e56155c39583b307021d1c44f833911411d1e24f8153185e04f444f455782721a2c70188b10e9219746f843a78aae0dd41d3875b0cba1f8444643a78766069c1d345578aae1d1c3ad865d0eb30dd43ac475b8d5617542ef8de91c523b723acc7e110e51d1e1d983a7874e3aa22abc747074a155a3abc36d0c851d1e3458e030e9219c433587470bd636c23a4c68b1c063ba43a3c88d068624c474389d08e4f) (q (ReplayFast.packedGroup 6 0x101c5b24231846232fc5a3823d196508c611a823104662d9211acd41046a2d722e4c8471aae213c5ed42058d163c443558e150b920812303c6070d95219e65a821290ab2d445b68b368c1b18344bd429389320a4a427c4431aa1213600483530bbe17a41f78847964e11142208bd4908b1e8c5038493143d041666e8b4b020a2fc241dca09140e124c2448a16896f141c25b48399086217c36b8862905f101c50341fb83f61172412cfa7142108765fb821d199519e65f186788f871f0c7a2879c8437086c5aa438d871a2f02410cd21103f089c68a46099a2a332c18c8d12816b18cc3178e2918e2096c3048fbf003202d40f482c10a76389c2a6867a903704145fb48179a3e17b431b8d271a2a1a7c5148a13090e28ca0c2c189030a13ba40ac7c704b60a143bdc015002202520fdcdbd03f636ea06dc6691b8902de05b80da82eb18cc31b855d0c0a26641e583d1154e1b2436381cd04b618247df8015003202d40f481eb02ea10041608e0f1c4e126c33d877b0a751e0e3d387828fef191c398c1e70c0a1cc2117c22f042e088c65f422f991a08bc66f47f5820e1fc65f8821717dd1fbe2ee86aa8fbf18147fc825a8fb3353c5ff8a7d19b50eae42183ab10b91f4e7098b0a82d7157c0b541f59c2607d23e3c2891b4d1f0e27b8eb10f391ece5788e268e671ccc4214463960e118a3d4cc810446313a132cb1704ca2b523d3c10f02122f5a3d2cb1504ca00022dcc5b90b4617c23d0c6d316c6041c59b479d8492170c63c44f789ee093a1b0c7c70ece085416582ff06c20d74689817906322d5411f8cca8f331fc41994797888a347a1a9c35313e51cb639689388f23242c36a890c811f38a458c405380a6023c0c283d08f1f213442786d510a51e1e6728cdb0946306a3c2cea515f11e0e599810d0149040e0818b3301fe2cda3bdc4ab09dd09c615082708207040c0848b768ef3024c04b85191ae91dde5a8826516cd08ee11d822119bd1d8e10f8b5c8eaf08dc66a472d8e5a253a3a0cb5116d22d2c157874f0e961cec6d99026803b2da45ae8b4b003a2d6239fcddf1e0d1cce42f86db10b91cb636d894c8e4f2d445b38afd166d1c965ae8bfd1a8607cc67e4711843e32ca386d063045a085c5a546fd823631a237bc73717fd1b4e087810318011ad608b8c4e8d33045c1e84277991a332c13b8ce0877734546928d1b0d7e0eec4be46658cca0f5a314c5b918f5079601783d68007296400181e48bcf00947f284e68b4f169c77740db81b6096a2edc8fb07aa241a2d9c84f07aa211a2d6c0bd0b65168601d854713e50dce1b98eea84eb09d4623452180661f0a27bc0331545130612e8384894b19143a344859ba63b0223dc0cf0241112624c844888d70d24471444b88962064035883e8897019c0328932879b04cc09c8f7b13390f0e09c870a8783072c1e643a78fe22aaa1d2cb5f023d0e46707864683df2d5468f84071a39011e0f78046871b2d5407e8bf686fb17e41bac04d06af16dc10187410c510d567e58bd8855714840538f65048d00ee01d82ab0bcd0d16216863c868715142a38a1c858b0f4c28f40e18272071201dc03b0dae03820eacdcb024503860ea904701c107561df81d5071a3d7c44641d583aa038416283a711bd0b1607081d5077e1c340e48f8f1a5e13ac1df8ea50ad615b429584d90d96189c01d82c50272112c1ba8343038a2742162c8c1116a22ec3d083d509021a7458e40e181c220ca0eac0e1077e218c48688cd039204e470d87170f3e34bc7c78a15071e288a0c9ce270c910446311867f019e176a070c357077e415c4d380e1078622346888513132a35bc5b8898c81c300ec1c6854503261a5c82b81a701f613dc26083b31a2203d46e781ad0e421c9438a85d30e0a0df44a982c5042a2fa40ea8513022235bc5fa89bb14361a8c34f81e917f212945f68a9501c23132162c0fb1a22373c1c681ad0e421c5444685131ade0dd401d82c514f60d544a44193834e03ec1d98d1101ea373c5f481d50a2635bc0c983c117e9064e1c881a700760b141a28192858b03ec1628b85017e03746e78e5b13190d5e1df835711be40dc1ba83a483e318840f88a3e874b00ec2a28d1108f625cc1d28ab51b3e189c319852b0d6a14d435c8e45111a04e470d8485146a1c4c1e98a0d08d61164503447b8686223222cc5ad08b10d5e486837506ae40dc466435780760efc2a2813906ae1fdc2428a3500c601941e98a151d762542214c42908f5130675284c11339053e0a78a50886303242184553822e3cb2242c54509090cde17e83368533111c14c4521822a319a28fc5451909139e0128c28898f163c60244c196b600ea0a4c50d02910aae34d82aa837b16040de431f81620c7a25dc68d1f79129e2738cae81c7028c071448589f2129a151c69b0f0d0a762a4850705460a740558d4a88571a6421544498152352a21ecdab060e12d2215c4e90d263b6a0c9c8eb032627521f4c133127d00ee01d82ab145e3a941f4441d8852148a1cac42b07290fae248899e87d3179c155c03b05560efe752899c87571b64431439589023b1a1bdc67306f505260a483e886f7399c1bd43939c263ba21c5c06500ce251478b89d286f719cc71d814b09762dcc7ea86aa8557121415543418f2a28b2155c2ab134d0b962468d948557336401d899c8503) (ReplayFast.packedGroup 6 0x1f34707866d102d01be4a9822b009a0b2c15a87250e9e1cec3f1820303fe15bc2ba8317063203646e686151ab901766918d1f1a3a07bc2f340078442001c02cc0ab05123d92003c227005e08841e583d1007a02a42f185d90bda10e401d821500de0974065800705560fc432381df09322bbc6918d1519d60bcc5fb805d036a16ac0eb86310a1a161402c864d0cae19446898d2706320b4c34042f38bee41043a187cb1fcd0aae12e822707960f44323820703bf077c2d586370f99081e6918d1f1a3a33ac2c984e70bee1e02037c02f07a20f2c01e85e30bda254c73a82ab0456039c0eb8177040e01bc1f8845309721ef43368601094d081e2f187cd152a081a037c06f03bf1e84419406f9a46347c68e806f17ed02a63258227007600bc10a85e30bda2cfc1108a6707a20f2c1c482fd01f6073408b81c70c8e0bcc39282b50e9e1d2c39d87e31b661c9c026820303fe15bc2ba8317063a02a40f481df067a0cfc45c88b310e2231c132c4fb0841077e18b81de81b32fec69a81f319f502a6533803d12a639d406c87a504ca0b2c30a8d5d0152383c62240a98ca619b42a780a885fb00bc1108a67007a17b459f82270076085406b80d30636097405382fd000d0ea654a86ca85fb0f441e580e703ae05dc17986d303521e8c5538831104e0cfc41442f38f1207bc50342998dc62ccc7838bdc84731d8c3c18732844f089c325422b8eee2d52103c6cb085e391a003cb5516ce2d44157874f0e961d3439d8db30f6a1c9c10380a7000e034c10184391fcd089e01785eb05e1088e40d8d1e8443091c017421988121dfc64340719bbe01c20f2c0371559061e0c383d0805f00bc4904189850a09c20a0ccdf0472335209fc223043e350204ec219193d012e09f822304422d92017c64b031200bc025822712c2168c01b8ce101f600ec1158271174e191c66e8605088a02742f481e502820f440e6881483cb117443b8748828327844f7884d090e27b204ecba719c23374222842504e216c412e85a302820bcc2f8831f19b6100c5f8802b053202740f2422b8236313a113cc65191a046c16b4189809601f666587571695012e388802f0076086403e8223043e35046598d430b62258401b822704e208ac2f481890dce02540258646831317a401b89610b62168c582803b03120bf443b83f11b7a1ab42a6886f0576191a17ec45d149a27ca0c4c66b0ce63f7c33f8a4d031108ae5e68d43084a34fc179844508ba2632113c25d01f60a2408a8cfd17fa1d1457e407d843203ec6918c9f1a2a089c69085a30b62258412e807d07a21b9c08c811b17ee09c45e084250c8e347c04e8605088a08ac2f4881484570bcc2f88d1d080600ac14c81e59b5e031203ec9610b46348c01d807d0dfa09c45e081e508ba21dc32386050e9107963cb89f2831337a41a9407d8dfa0502017c22b005e01f45a58037158e2b146658ce119aa08e466f85a30b62258412e82cb03121a6c2f480970ef20dec3528e2f1fbe33942f985910c1e1f3c3f186150cce193c3c382fd19a10626115802f00fa2d2c66a8ccb0472337c17883cb158a2b1c2d1803700a60f440c386470836105c27786c90f99061e04b8189077101f60178757199500be115807d005e1c440f28223043e00dc1e88b03160a35044b085e9012e1de41bd81870d4a26747ef8c2f1a8e128c69e41e595da2bbc388803707a234541138d2112c217a404b877906f6061c352899d1fbe2a12017c07d04561c4401781e50446087c6a08271006e014c2d185b112c20974002803b07960f445e68d4316060c7c5fe80ff01ce0acc0eb874f031236b41dc840308320a6469e41e59782208469185a30b6209742128d1f05e617c42228d1d0806164c2508298805f01f4388822b03ca088c10f8d41006e014c3a985a30a5e0974144800507960f446a18b0319fa17dc07381d70312061c2dd83b9185e0bcc2018d3d1a7e164c220802f0cca18420f2c8211a461d4c1448ceb0bee09742d1803707a2109468f82f30be234742018593088218443e587cf1b6636b45a683d717ee00bc55d8187184901f6115803b00fa1c440f283a90446087c6a080370bd2024c0288bcd17fa03fc42143a984e21c444108aed15de00dc2d185e90ef21a3c3458e2f0c0a0ea41dd41e580fa08ac38881e50446087c6a0852f0bd2025c43fc5191d1e18320f2c82115da2bbc01b85e90ef21a2c306407d8e2201f40a0c03b084a192c17985c908ba27ca03ec22b0e221094323864b05e616e43a9840304ba0a2403e821f1a7e33f46a18d3d0bee164c2208c770c2207740c387cf185e36b40f2407d8c961d4c144825d080614bc01b8d231a3e34746758593088217dc30887cb0f9e36cc6d68b4d07ae2fdc01780a7157630940a0807c8ec72d5468f8bc102161cca388c71104421d8a388cb55044a3452115c711199632341158cd48e2308643888c9e8433086410b8d1484371c3410d8c9e90fb2e9c5e68225166521de28585151b7521be2968f1e90db157401b8f590ef121ae66e8d3f044e35523efc5c30fbd05ae3588515012d01660b5805881e7016c07945ef9c2a17ba42ac73310aa124c2448a2690ab21544f1848b13cd215650986db1421213e3518b2c908f2db45f7440b90aa2da2119c2331a9e102c5b0423d8db6286211acd4f19b6089c69e4233880a))) (q (q (ReplayFast.packedGroup 6 0x61c00e8a450002079c727843701f607cc2cc8125038e07ec56080410baa0db412e83b300fa036c440899d0272306c61b8b3b0e7e30920fdca4507960e2403e8dc7110226740faca3111a907ce5228437076616a44a981f7008201f444081f509bd079e0008031003a291421b81ed00fa208a0c3c031003a1834026ce430409012e025804d1995041668e84431a3d0356126843681a701340fd80d2809b012c026409f84c62d42029c03d052e3cb200ec6490062007401b87cd000216a402980fb05e20ecc12285b112c210dc12e861b0dce391c36586b90bae0254024805102062484159874b1b660354082809f14b2338c10f8d44820b331c10f8cfc81ab2f745d78b6d16ed007600e8648809b08ec5a5401d80a603ec17887cd1e921af41d98001006216a406a821503e6028c0f382970d32160c30c83ed05920ad43a7874b0e761ec400e810519c6351469b804d063207fa082cf070c562fc42338cdc81ab01f44904053800200c417887cd01aa192401b801b0aba16a412285b100a6186c72386cb0d72175c0c340d581aa00c40f6883281ab0004018843701aa091432440d5800200c43e682f1086e0f2c1d18215052e1af42d4824d0146041430c80d483f70adc3a0874f0e7607ec67187c91ab507ee1b284d283eb0ad43a7873b09a2098c26a407d8e2201f20a0c0ff04c62fca09fc1f5027e05020facccb103e309a0f6c78303d907ce10a86bd0b52091405181e70be6186c4a981f304c6331c685837516a107ce5ee8ba7175e0df459941e783ce332a0f6cb551782042c68f40d397820a645d340c988ee0bbc1fe8f4c8063034c06480d305e20804018902507a1049e324800103da0a02027c9e7090227d2018c04f0002034c01886190c3e028c324403181a609240f9804f024e034c10082150bda3f541e583a310662a1c018847d107507ce027800101a6080412581fd01ae07b630d80a2820b20cc08287a103cf33ac692837d16a9049e06982f1019317ac32440a39c8e0ea2027c0d301921f32018ccdd197a34146ac8c011a9a34fc2db85f90e6e013c05180310b361ce417685770dc20b2c167864d024e0b1c69940d381a624820efc5a51a71034e100810901a6046c16b8c4681a70804084803303be029c206901b1e56034a0efc1a910661fd404ec09d199506a668f86f519b906261178ccb17c63482084c21b0e1a332a003c117000d000e157874f0e961cbc6d98002820734946758bf71a3e119c07240cb92760f42063c8cf09ed02d67ff81d6800f016c0da8ae88003001c32385c30206000463280211bee401408f40018c8e001c0008df70e61000600380cb0c8e040c398900501f6170c01d83d10796192c08d81cd038e1f9c19583290646168c3a9852f06d62a9c3e3825d018e033c002801700c202d40cc800102121bc431e8ff30a6a0f6c6c58af103ea267457c80f1031208dc82d81a883131e2410341098b06361c0848c130a9d000658a8b0314f22bb4000823703e504262dc84731a020c2a081c64b0fee001c120864701960f441e587e7077a0e841cf832b0652075c3e68b7315e239da04dc4a501362bb2065c0cb0c9503f67178ffe8197001c32380cb04821cc2065c6470076001c80280fd0c52047c06540fd800e191c2e1860d0c5e0dac37f87df001e079c80085a31c52383c76e87d305e103663d0822316a9032e0548842816b2d543a2872680df3ac40b5405d9d6231b41094059801e1f02017c7331c860eaa003c64b000e17ac0174007800e3384665803b005e085402e805904e231945d3827d00de337c2c480b519aa0c7c3518bf10e121d3c3a687550f6a17442e6840301963f9a05ac007005e0164126806f99c2332c5d3827d18ca00ec10a82451696042415b874d0f6a02d47318cdc80b301bc0038b4b00ba3384665802f042a091c1e88059022e191c5f881f30f8e331a02cc05d005e0f2c1e8803d000e3384665821500b2331c0f98bf1014e034c0038ccb005e337408787a31f3e16aa02ec02f00ba03647b88c6481b3192c02e8033000e3384665803b005e085412285e30bda323413b859512a6036407d80cf167a0fbc0188cda81b3001c017805d048a079c05585ed0066034c0048f9f10aa337202ec02f049a001c5a58ce1199600ec017821500ba31945d3810904fa17b415b874d0f6a02d4065c439088e36f466d405d805e001c5a58ccb048e017466e810f0d6a1cca02ec00719c2332c017821517e207cc66380ab0512094a003c00718ca00bc7b8805c816b184c2b8861680bb001c0c4802f000e31947b8802f148a017432540a982060e3202ec227000e319401783cb07a217b402e85ab03f6001c02e822718ca00bc1e883cb0b5617b41228dbd01521e0c32386370b921e3a054c5ed18ca36f41228b55178234740f68d1e80bb00bc113800718ca091402e80a9020620ca054cc650b460914138821515de2bb46918b5517822fdc02680fd0f461af405a8d250bea0d5a02ec02f0bda001c6328245042a36f402e8007005e319412281030bda36f42e4882c80bb2d545e08bf7009a03f402e4007805e02a47b8802f000e03262f58248815300bc5228007800e01be325802f048a1fda003c02f049a02a4113802f044200f41e8800701f6033c06481170c8e368473a89530bda178c01d821504560134037805d07e2) (ReplayFast.packedGroup 6 0x3a54774808109b60cec1998ee3034e00ec071404d842a006c000863f009a01d4125811b022a000400d863f00ea09641d980a9050101d627180d4809b000400d863f01de000400d863f0492000400d811f0106022c10a83b301f618fc02685fb006618cc07f8175020e254c03a8ab0820f097431185090212041c6658d211a2a2fdc68e858d109d041e3ec82b108861d2c5038405020d042668f8c011aaa29f466e40ff842a03ec7278a451d2a3ba41248aa701de020c28588771c260cec4ce8ab11fa6054c12e862301fe0b841588c1f17ce12cc60d4043958a29e4576804314c9041e66f8d072082300a082c115203504060ec8120805300a45e040ff81260b3430489a88153097405440fd825e0b02071c15303362f9c6128c1f1836401c2b980e2816b09243588fff006e1454773400b80160132020cd5516c610246a640338036000431f860d006601043e683d104920f2c35581e90bba02d40e3859906da0ab432a84db06660ec205ac0010c7e00041e583d10b32039c05a40ef87a2046412640d3997e1f446a7409d97321f445ea400b80520adc3ec874f0e5e1f446468cbf00162fba00ec01d013a03f2054cc8117d631a40388c4e80a31ea46344041800200cc020801b0f9a166414b86230c7e1ac443b8921131a21ac06984430469010600d80010c7e02c2019c60d0766000400d863f0bf6254c05480330b5200dc55881f7042a0f44020805101f6046412a807480fb348468f807d080a347203ac04d059601d46658bf71a4234542da8d9b0d461cf410e87670b160d7469382ff0c1101d60558263198e002c5f9404d97822e9c0268bd880a3000400d85fb006616a430680a9006e07dc55883cb07a201d402881b501de16ac059863501830e4c3e640758002006c2fd82550082254c419801d028203f2020c001003617ec01985a90c1a02a41e584e307a218fc07387cd1c5e02d2019c001003618fc12480010036254c0198f870fae18fc0c480a90c1a17ec07880411c9e01d430f8e2f04ae380c3bd40758312254c31289490b4a030c03a40418036000431f818901e2254c0198f870fae02a42fd88230182187c0208db8818306244a98625129216940608074806700cc068c001003618fc12440338002006c2fd863f0152062407f861f12a603c4019811b04b211ba019c0330082034207fc6250492169435580f08153000400d863f049a02a2055cd0704c62f62054c001003617ec05485a90c7e183406a81ed00963ee40fb80f110460f2c0a38e2f023e04940da81fa8153000400d863f0496012c490409587260bc2049c105178101d60c480751739020628586690d5100be12f8d02803b02045bb401b803a00046c88001003a17fc0178255051602ac000801d0bfe00bc00d82550c42096c00880151c8e1b2c35c828b04b202c42eb8093023e04840e680948127024c08480a880370074000801b051616a401785ff1c8e181a00dc01b0002007401785ff015709242ce80a28037000400e802f0bfe006c14886210c46364472386cb0a6a1ae458980ab1c8602c60c4892081571cb40c4810903ce175c7ea81a9205a110c50389f3143e121c11e401b8002007401785ff1b7202ac05880ff00361704396401b803615740c481090b3a391c09086cb0d7238a42eb85bd030a1dea07fc9530002007401782590b8203fa054c0a9104503fe3968733054e079c07ecbf70202347a040cbc1020e2f5a03ac07508e101e600a8f6a80eb2e9c2708b76805f00bc324404d80162dda020c0fd205d00be00e802f00020b6c14585ff04b200c402081870f450106145859d0bd607dc0088db8805f00bc1d98041003a0004026825d0522188c7ea8079042a17ac2f6831f00ea020407d802905661d3c397873b01fe1f446468cc30e6e2fba07fccdb0dee354a014cc9f020a2fdc68e80290fa23e347f840818f46020404ec10d01fe3002040c105108a347a03cc02f00f2393c00e80010bfe1674020802f009a097414886231faa01e404e85d50b0a38bc07d83b3003a0c7c1e883cb01b601d40e38389133a02040fa8880813b03ec00e80f103ce02060d4902d088600ac1d9831f013a0acc3a684511fe21fc203cc041000201343118fd5003a0a4412e802f07660c7c03a8079104602fc4a44079835240b4221809d021a214203acbc117ba2e9c0f38cb116ed013600086e5003900be0048041000200742ff85d500ea01343a881a9005e01e414886231faa0d4c816844303cd01e600087510bfe167471785d500ea17a42f5825903e6020403c8db9003202c41ff8121080206120f9c77b1b7100be2f488250b3a38bc2f58779006600bc3118353091e123442e402f92a6159c01741e797822e9c10b8b988337066c28e4041821201042f58920830f3fd408f404d8bd60a32020c247008100c6018804d1a3e1e9c5b1404d821604345aa4041821203c2018cbc10f4e2cca00ec031003a013402041519ffe0246467809080830104324407d842a348468a8c2506c21742020c031000201040c3807d0039034e5e08ba7043e2f3203ec96107960f442d88005048a00dc2d485e90baa186c1b68e130b321d2424d80db1cee3fdc3bc8017038e05441d882bf061d01060008031030e007452284370766079c07d8e4f03e6097402080d30096332c6758d2516aa09445e040418062)) (q (ReplayFast.packedGroup 6 0x1a6410040259e1a2bfa00fc029001600340008241003e0a5c0538f65014e016c08b864907a2146c0048023a0b218dc07c401f8052007c11c801f00160034120802907a20f2c2d586490c6e00c43d1401f8016090432480290082002400580010b52076c2ae80fb001a00cc120821500b617ec28d8fe90c6e383c3638e27024a18ec07c849b016602bc29d804312a618940128439089a008c00f80ab02ee322c5ea82631a05010e0f4867b095612c43ae801e8083002c006824100520f2c324851b07421f32011cd211a2a1a8c01140298016003402d85eb005208fc02e80410a2a010c08a84f680870004005800d005208fc01ecd91040100a62f58649005217ac127800d0002014c01e40298bd6093c7748001001600a47c086490cd6170c79f4041a076219a01ec0290bd6093c006800b0a3600c42f7903b109221dc1198040805317ac014864880670a2c48c40298bd6093c005800d00b6017477480290a36049481d850b0676007c55e4025804a2d52011cb551a42008c68e4029801a0f4400583cb000e3ba432e85eb049e016c02e800103be0ecc34d82150066267432485ef1b7622c42fd8d91005207a4184807d12a618940558439007900a63f58028807b00f41318b3304322f5201ecb510432340a01cc3cb063e0f44003820080671aac28586731d0a1fbc109402381260862006c03905e2002c011803316be171402a836b0b0e003403740398016008c0198b5f0b86161c0068f490f9a2d7c2e2805506d601740b540338046002c121864900660bc4019800b0046090c11f879d154e1f32019c0010016008c121823f0bf600343ce8eb11e8a1f0c03c8210805f15e401c4023801a0364419401b9e32031a006c0230c92008c006800b000216fc2ce86ff011e1f34306800d00161bfc34785e9000216fc5af836b00be018402480170046006c12c843701f60ecc72789210796191404d803306460a4c35389530e0e267477582d9061a2a14133802f12be101c021403384ba0a4408182b30e9636cc205822d0065008e000801b001a002c2e18b5f0c7e10dc11889208037006c006800b0046192201cc57f0c49009604f8b32804716fc1d2401b801a002c2e183a4801b006c00583b70036192401c801b00160004120859d0bd617b400680251b4a008a012c5eb0b3a186405180088047254c00082670b3a002c2df80090c4a076c71486cb0bfa0bbc01d89f3009e123424189e2801b00040058241007a00e44a9801b042a03ec1d9825904ce013421c8455005e00346928c9f17ee2d540f780230b36119c24a400d856a010c3a78025080e36b437983d7001a012a026c00b0bd616fc27682131e921f32025c59b17dd010e5a8825f168d00be65d802f1a3900f600d800b076e047a01cc01b00160edc000861b0c42006c08f8297049e028c2f587cc8067330c4238c9480531f8444f401b8002002c00d802905e2000431f8039049e021c045801b0f3a268c00580290b8617ec1c98ee91e7e19a401e895308c600ca01ec0010c46040408d81530412066c60540398002002c00d80290b8617ec04a80388053157431f85c313320f2c55386c718f2084c2d4823f0072003c00a80171c1e047c0f481990936113a00dc0010c7e002c2e185fb1b1e00a400483931dd2077c7178e150d623ffc01c8f3f0caa19a423c80e909b6093c29b801b00f500a6000863f042a03ec1d9803d04b23efc145811f04ba188c045850900520adc3a7872f013a034c2638cbd197610142218a06807b002c000863f0b8617ec01e80c1007100f60658200807308fc7c0811e80670764237401b82a604c2005c033003618dc01c800b020a000431f80d5007a02c2005c01b000218fc01e8189006600e412c800b0c6e010c409891f1236122c68f8c011aaa32f41338cdd01be163c03886db0cf1010e068803d8066006c0008039001618cc2ae85fb0b5200f414b8e0f1c52189424d84570f7d00e60058033003618dc021803904020ce402540398086002c0198001003618dc31f85fb0b52383c72381db0936012c07a85ab074601344368038809b000400d80330c6e002c2d481db0096010c2fd8e470c7e02d407a83a305e1012e00e800b1065010e000801b0c7e012c018800b01c6204a005c01b000218fc026800b086e02c201cc0510e59002e000801b001600e431f818900e900e6041804d0066000400d86330c7e17ec2d4803703f23a9c178400b81061f9404180fb0066000400d85fb0152080412a82010c7e06241d986330c6e15742fd825d0c42188c021800b1dee38a472380b70072015c28483f3095e11cc256831501fa389a054c00100360134019863f0b52248409f83370f65020e00d80010c7e012c03ac921009b006c000863f009a01d412c80d5022a022c08d8083050203ec12e8623021200ec07740838002006c0198075009a18cc2fd80951f0101d600d80750106408c100408380ea01340198001003618cc2fd80e3010602a4178801b000218fc2d486230066383c24d81db0c6638a42fd8e470aba3a54774808109b60cec19981b31dc503be4bb897512f1038e000801b01ab18fc12640758002006c31f82490066006c3198001023e022c0418087009a17ec03a80a9812a2ac203ac01b006618cc00085a91c5217ec7238585009a085407d863f04ba188c14581e905e2) (ReplayFast.packedGroup 6 0x149c294807510d222a445288a3202a109c03b879b114e3664318847f055101d660985110d1e0dc4356865d007601be3f089fc807b009434785110d5a0bec34781710a2215643ac40398bca009601c803d004a1bbc4658039007a1bbc57d807502a6074c2b684d71d5e14a4037899d00522e6c0128139142601041c7879b1b3228a4275847908be242a03ac039007a1bbc0378afb133a2e6c012837106fe254c465809b142501be0148025144100f6012803d10bd00e6012803b00723a944fd40398076009401e8841005227c482388ab06e203844f48025007600f442083711a5e00e447a404189020f5424f860b1876189c6f08b2b0c81009603a904700de00a4012807515f626745cd8a23142a233404e867b0082271a04ec37106fe026c4a9406f80ea411c012807515f626740e98b9b00520dc403e809d0cf6054c037889f0ebe029445a813d01760f540928ec5187901be012807500fa2bec4ce813917360274037838f0f361e4c6cc815303a63abc2b685290a5a135c26d80a9015602bc23c80dd1d82237a057c9bd1cfa2412055c481181d02a657d867b03a613ac0dc80dd02520e544de406f95f6054c33d806f1339027657d899d00520d0c5cd837106fe254c04e888c814f12040ab878d1aed027604d8139092e1adc52086f911f61c4c2758157141901f6014898c80eb00f403a8ea510b501d601e8025093e01d403e867b182220d424f8041100901f60148efb109221441b8837f12a6026c608880480eb009401e81d100ea2012012c03b140a00ec01e8839208e3a944ce80290b4227cc1b888ad0272009403e838f013a1e6a04fc1530cf604a204ec49700761adc520815711ee13ac4fc40259a5e009204dc3d50272147c6bf86f880c3232c4858a39144227142a38e98807b3a9404d8feb00c2267404d802906e2232c51c8a21007a072c1908efb1425018604d8feb013a02fc4ce837100c2054c04f80a5933a39a444f409f817e0dc409c819d1cd21c2c38b89b71c621e7c7b784a9125a1a7434f85ed18650186446809b06fe254c01480fb01ae027405f899d06e204e40ce87170f3e12a434f801f06e2267404e80bf0272067438b879f09521a7c006869d1c623dbc385809b0396018446a85ed179d02760148a23005228741b8809d050622ea04ec02901360dc445d890103963bec50380670139026e049803b140a3a9434185550076026c0148371068627cc4fe90370d6e125c47b811d16e20b7453d89f90ff21c4c3608d990f5a189c21481ac813700ec04d8a030d6e22ac01489f106e229ec38987170e321c743cf8705013e27a419083be813f1554455809f01473a744ce409f817e151c24b851f0a46055c1e9843b13ee35c40898b22813700ec04d88ac813b26741a181390fc21a7c745409b807600a41b88a050b4227cc35b8a7b0e261c5c718879f077e125c09c851f0642055c7b783d300fa023c49c850f0bda36d2014cf3b0051025601d88ac80e301c43f0409380762802014c0291f1e074c7528eab0105023e01d89f8811700ec47b408387060ebc6dd8110804b00ec012869f0fc101f64f58a150dae284a014c96f005101ee609865d00631f844ce40298a96015c0148e53039635bc26b8af51d4a152c729842d1d560d6c54c86230aa63772014c031119600a4018880480533a94014404f8cf6227c3af8889027a30d2014c05700f6267401880291d5622bc44f875f1f8900a602b899d0a8a00c41b8837f00f22334460895310e600a405e8f5d1cb100c67528f8f00ae013c018407b9f1e013e1e4804e80bf239c579800c809f152c7558d6f09b2017a018cea5009e00c442b8eab1416019c02b8371133a017403c890280bb056c02640319d4a013c02b805d006201e60e58f8e806326741b8803080bb015c4ce804f1f1e072c1b88fc30e26366477288dc809f017442c805d00ae3a947558f8f133a0dc40e5806100ce013c05e895306fe19ec0a981291379013e027815b12090176752805700ba3e3c03ac99d06e2072c43182831021017602e805680e31a7c00640618396018202eceab06e23e3c6b781cb0a0e267409c806100ba019c24483d300e21c5c0ce80bb017a06dc22e4071827214143c58e310f3e39e40bd86a1095101864ce80610cf6054c037c129136d018609c837106fe254c05e819d0e26366455488fa80bf1b3436885350d7218cc20a405d87ee019c244840e80af00ec4bd40558c763b444d1827b0e064012029c15d009d014635b836e809f13e409c8f0f0339013627c8fc302723c3a025c03b11e5012601d88ee808700ec41f404182a604a201ec8cb0506242a01cc283140500ce05286df062100c64308283101d00a61cd8872804b22b400688f680472a841d3401f82ee02f45c38373181100360ad8545027238646b1400b857e0cc2003c2f906610006005800d0002401402d836b0c91000e29f82e48003002c00680010052000c11f80391b22080408280091f3e3eca001c0290016003402d8001003e008c0128d9104022ba47d080090c6e10cc7cf8ed10b4e084c2bc857f1f6e1894003825d042a00ec6238c5718d2320c63f859b00050096011801f0016003402d8031004a2ba2018c01f001a00f40004023803e00a4006800b000200c46c88201014e045c00480230c921674093402380b6008c28d40319b22)))) (q (q (ReplayFast.packedGroup 6 0xce014800d146600cc00f4029803e00a401980391332404c46f8389039a15041bf8371008225cc77f81610e423d4c38a81330346062c05d81211ffa198c7e78c5e80830734278808706062bfc0914039825613f42a080391022245c38a87b90faa158c47d84910916240452d8904807315044b98eff0e421c5448b883280670dfc1b888db18c200cc55c8f49160e0bec17b82bf0a5614d43198e0f0972267401c841501ad00e6135861f106611844c640338a2e157446d8697069605a455c82f90a6236143a3401f86fe254c446801f005200cc01c83cf0746237a01cc37f124602ec09281211ffa317c331830505ee16a42d881928067007c01483710792071c02581db00b624040198041007223ec4ce89051f86121c4cd405b89fe150471083690e2a24143dc843314de3ad2025c37100520f24025899d00b601040ed405b80b61c8438a8dd51319016e27f804f131a3d241b48b48809f3bfc4b9404b80e22692020c54d0c3e0f9c33a81e11f22387a00fc37f12a601044658041003e151c00688c9100a13f42488f031c41010600f800d0082217c1f58a328083007c2a3800d06e21414020885d1c420da438a88590f723ad4246804988662122020c3eb0051007e1bf8953003e201400f88bb119601042a084fd122e1c543dc85630452122c45a8a5b1181010600688c8803f007c419402d8a9a370a00fc029005a010400f8049133e124c4c140498a8202f41b8843d14b6267409c819d0e2a1ee475a848b1451007e00f80491309007e05e837f06e210f44ce8139033a1c5c3cf84a90d3e007a020c3c9006600e402080498926267a020c569141900e631b82951c7d00ce63781da805b00a44cf848b1436124c2198a06805300344d04025916a07044e8400d801a3fac019400d80920094006809900662ae401c80290ab200b40258049004a003404c803315721f14688802906e226740a9804f1736016c04e88b9113a22fc459813d0081016e5cd88ff11ca240c438807711f1013e0068033133a012c024802501322ae43e28d1106e2013c46e809d10062dc445f4049806600340248024809f2674014804b004a0dc402e888a80970094006809900662ae401c80290ab20dc434d804b005b3674283854915f600b2025c09915721f144ce869b02a6012c0278e7d00bd012e34d867b02a60a8c432869b027201f42358c34805b3a74224814f0792076c2bc857d02ca078c0ac824f02de0834587802c80670e04006c0390c5a016c049803b007225640128371006600340bb80970095003601d8ea5133a22b401d8a31001a0e241ac81db0e0624e2019c033206e022a019c3bf007622b4025808b0272009468880330ad607242b68d2f0a56136436586270076023c30589ea806700ec01c8959006600ec4e780731085027600689dd067a25a203ec177093e027a01cc09d1d4a267403e80c304ba0094014837100720294053888d03a2411c06b80251a221f1407a8dcf16e9029e4ce80a50f8a030c12e887303a2411c62a80d70bb62e2a052c0e1130900e601c8efa813b09741c140979a2200ec04788ad16e2411c421407382ba0d24174405d8fc21974531898a80b712f4012404b807600a44f94049865e0f2475f403d865a3d2201cce450a56009428783c90d9a076c27485e1164100ce0128d1104f6367c76889a30b86016c0798dd90d723e840f48072804b012c01c803d00520dc40e9805d004a218c0e88a23017e02a404b83be804b0174201803d0792074c0e8803900920094014837106fe3a9406b8953133a1d943be809d07aa0a6c5f08139100e21d41cb8032813b017401e81d303a200e401488bd013a214a02ec03d03a6074401c8049004a0dc4752899d0bca23f445b884b146201741cb838a8073009475f803d03a600e4419409b8a8e21644a985ad0d6e029a04bcf3d113d00e60128ebf014a026c01c8025007a0dc40e880af060202ac1df803394f61c5c3cf848f017e03ec288870b1e7a109c099865d1c7a3ba4448809710f201a401940af807a074402488730157029404d837101530f0c1df40a5804a3afc01e81d1013602fc01c8049004a14441b88ea5133a22d427c8139033a1c5c718879f0952197471e8ee9050623a40c088d28137009475f809b077e00f40e8802911760276024802906e2019c02e8900813700e40148a0680ef3a944ce815302760102025cebf004901260128511209a00f2021c9171ba202b201ec03b140a0e04012803d008640dc0148371039e01d4045803b10860c044e74043807a0094021803b00520dc475285e5115a00ec024804b13ca27340ad80ad0a06150c39189351c620d1c5864049807604e404d809d02ba01dc0248e11068e150c468409d807607144e4409b8076272c4788077873a28c2029c939068e273a021c03d005200ec012851120863a9401c8043114622a43fe88a507aa13d405f848f00a617ac774865d0ce21ac43b484bb114d014e45188a50ffa123c45483d5012e21ec0348b351e462daa021cea5208600ec4fe80430cba0dc43f0404380520dc4774803b089604e403a80430e163b7c40c8347106d010e01d8043139202fc0294075807627ca01ec0250a221a3c35886ad05f60c1c01e81691d220ccc121872a807b009401e80290d1e144435682fb0cba1ac42e58c13007615642b28e051e2e) (q (ReplayFast.packedGroup 6 0x15042a881391de2056c38f87210e463e5438a85d30f5638c40cf851f014205f40158407018a1bec6d684a90b2e0f5a00cc519039a059c5418ead0d1e381c00c8013025a1e64021820e813f04f41af4053996a1bb2004c561013e002402940af9a2e3c2a004c0090d36158404f82f08013027c2b0800910fe024a04fc0090386263a033c007149202ba02fc581069a027a004c56100be0024029405f8012017c1d18099111a019c55c86cf12d618dc3ee8cc9037d02a64a98081811e00a2012c02513bd018e36a8a2880bf223403380811066018c02f80a58a821f746648377092606ec4e885cf1261018e09b85410ac2029436a83510fba0ddc7458fbb0926122c0dd8063133a28545158ab301e1029609b84ff0a8215843ee83770fb6124c00081bb1442284c03780f10bda35f202fc05f1c0a267404ac4ff0a821f741bb8fc5092606ec32e8ee912850206004896a80ff380c4db405f82e20e7c2af850b0d1e40ec02f833480eb15841bb8001027a13cc2a0880500de1f6c49f88bb0e2a188c3dc8e01045222d2033c99300121584029c06b00020ddc299401b9fb22712004c0a9003601fc2b081dd0012416402982f080cb188c05240538012014c6e480b480a7025400480b300ea188c02986710cd6383c81f4053812a04e401d8541057a02c402988428013158400485610076077445688430102019c1a9901f017e1ee42e980b709521e543398ee917260a343628e9f00ca2d1205bc5610cba3ba44e78bcb0519019e2b0803b115a210c040854100ce1e543398ee9096a0a3441284931e82273a033c623010215842a0803b0272014c700882480a7124c03387d514e21eec32e8e311dd2014c0bd40818a8215846098e050682209409c849300ce1f5453887bb0cba1e2c71884130d5501fe03f856101520bc203fc07f003602a42af80810d1600f403a80b31b8e02d601d89fc81671a2c09c835f1c0602c601d89ea807b001c31180cf075e00f432582a11fbe0a12040c07f003602a42af8561007602c43ca86730a16304c7328ee9051a00f41a9804d104a000c4e7404d8bd202041b6864a807b142c24c803d132e19bc2a6804d1b0e4052058c0070ac2127c09c80b106a60d7c41285150bd21b74325861b0e9102c631180cf0cfe0a1415040a7875e0f74175407f807602a4456401b807602a40538958802307a400381970bd61bb446b807f0afe1a340a8801b00220842057c02912a502b6003857b03e102ae3108a3e8153039c04140a7800e158401440a58ba61c540cf83c50a3d027e0038aea813b001c53f409b800e1ba204bc549096d023e00384c08117001c5534087801a0f42041c00707950206344808080fb1a2406d407b800e0c4a03bc007062901ce003830c80df001c1c2406b800e0e0202ecde70319016e085881c80b3001c5d84055893a058a026c4e50575010e34681bc8067001c52a4031800e3c32014c3790001001e00680071341007e01d8a04800f007c4d386d90066001c2a8801f001a00c447b811d075a150435b800906f600a44fe89cf092e13cc3438161015a03dc1da872107ea11a43d581af011d00c600f804d00aa0dfc4a9800700620dec4ce853d11be25cc021883280ab001c00f804d0097073433e83b1202500ce019801f009900ce019895306fe25ea019c00704ba0e0c0e189930065001e36c8006804b1b544ee4007800e25ec025888d0daa26941058371004a3ba435585e90a8225cc490898511be0b943f483cd1319012e00f804b009b00343e6404b911a0dfc4a983710a82009435585e91326012c0d181a1079a16b2025c7150f7238d441984931309001e330800712a60dfc456868f06e2012c4f9804d1b8e27f2026c1390fc20d7c32e8d8d13d5012e347801f0096304c4fe404b86e2127c3f08ac30cba1c546c687b91f4e38d404184931085005609c8872800f304c4ce800706e2237c141888c800f09743478171070638141cf90351826001c19a82fb05ee0afc767899d1dd21aac24b85d50bbe0dac3788dd9001e005402c83f104a6247413586bf0c3218fc7d4804b009a0a9c490404d9bca212404d885080972444654826919ed00f631180cf10dd00e63cf82c5075d00c6018867c8067097401980390bd617a42d882df030609743318db9078d002e349800a80733ffc3558307151100ce28c8f090dd6062a018c3c9005304d417d8362804b19743398030803f00ec012801f00510096025801f8fda016c01c801f004a1d6c1d082fb0079009601c801f0b3e016c0068033119200cc00f868b1c0637244ce800d06e2253401289088067223400f868b1c0637244ce837100660154012c15b004a01ac0264055838224c2019c37111d623540ae8347006500e602e805b00720dc41c18055140201ec3ad4055801a22ac43d875b1d1e015418286a703b2312202fc4990a161d1a02ec00d13fe22b4025805b06e2014c4e7815d1b9200cc4fe405b80b6007c2f58ee90cd619c46d8405b809622b46e48ee90cba0dc4037404b940200e601d80388083408c14f40398d3600a44bd40339ac6385c561402d829600b2014c37f12a6007c01480330256242a019c029006627740068a330a82007c1b88eff02c20e5c3908d991ea61c543db81331baa245c510885f039a39ac50984fb0ac6121c51483cf0c6e10b4064861f0c8d) (ReplayFast.packedGroup 6 0x1fcc47681ad00a20394360407593761b0c45d4065800a01f4609850b002a00242b0890111ce38141bb88fb000212343ee8873009f19f40e680418792025452e83628057056c342401580560054020804f01322ae44b589a50ec225ca027c1430083005400282a50ac2005405486231c020014285802b008203ec016814900fa25ac1bb8001012a25cc2a08eff02aa366435b87b70faa2852016c02d06ee158400480fb03ae15041e783891fda2232016c89f138e26dc27f815b0736019200ac02b00821584004800501f601d42a6808112a6188c4d284fd0daa005401684b9029629d43368dab0712013c1c8803d13be124c173404f802a00140208561001203ec03a89a50daa013c4d340758a9a01fc822861c808715741d0869712fe0d2c7488d7b0b8e18e42004041800a002403a80430082204441a809b01322ae417a883d0ec2217a04dc04100ea00142b08043106a0ddc00080091022052428684990f46218c35b807d02aa20f40b48eb10d1e40ec33e882320020f24252816c812b05a43478e3d207619f41e4836302da2d4c54f818e8083158402180a900ea07340678623075e265c23d8ebd1bde0102021c00500ea14342a685611c7600b425c814b008619b43d18e0f0102265c4a940758a8201d400a8095100a20d436183df10c61aec41e40958ac202a431180050a9a033c1d78997086210943258ea307ce0f7404a85f101360ebc1ee83e7019e188c325854d0862265c1758d6b053e09140ed83c917a1026e01e801b1ec2012c24387dc812b41846f78d6b053d00560048561002a00e203fc66f182619cc8298ee9013601f40a282c880eb00142a680090ac221cc408801511ce0ddc3ee800100de033c31183af1d460f7439a8904802b001400380a70029018e0e68c611cae0fa44e3404f8696143424c897f0b8e00b477b401989220b9a002c99d003200142798fc50cbe2692002c99d003204f4165854100c6001404c8ab9009d0016031899d003204f42a08005009f24fc3898d99009d00160028019133a13cc2118134800b006416581530ac2002400280fb03ae267409e80750762303410580a5119901d600c800501f62674702809500e9018e4ce8019027a001427980090a82158449f83770fb61c5400089010f7201bc31187d51c0223ea00cc01912d5012e0318a2a8033012c00c802b0ac202044a98a75071226740028fb509e625cc4ca843302c22614032c49318e5012e02a80198ac200641d08a750151006600c8142807b284c36a8a14803300ac00c8005133a15042b085191d62172c81d8e050102254c53a83891242261403487d509261eec20889368057002446f401992d600140038561001203ec32d40158ac202a2002c015000a267427989a5188225aa00ac015000e393c4194015802a00144ce8019133a1584045808112a600ac0458dfd000e26741e5838903561c8c718888d0272119434f8fae8057232c4ee81391dfe1c847ca8065144100662b080811ec200ac51c8139000e119434f8f5b1c5500560038005133a002400a80191c9e204200cc009102200242b0808b0102254c485887311d63bd41a4815d070e1c3c71983d30e2a0ebc0cf84431201005600280090f2100164ce84f3002a00f40bb8005086a19747e283d8800b00f400a8005133a13cc2a085610032012c09e83771f8a39b4000865d0e261c5c03786ab1b321e7c2f48eff1d0220f44e883d3013e0ebc4ea404b8012012c41a4019933a13cc09a80190cba3f1441a403d802a00144ce803d065e0e2404c8ab90b5e18dc345807f027a0ddc6fe8f5280ff0e2444f89bd0e3e121c03f403d802a00144ce803d106a20141bb828310c500f64ce8005002a158401e800106ee0de444f802b138d00f6279854106e201bc12e803d027a3f14736865d0e261c5c38a8ee91c621e7c3dc8e811eae0f4c1d780b1119a25440ad834f1ac502c624b85410aa21adc01587ad087622ea01ec89f0506271a00ac005133a00543f680090ac200f40408953076229d201ec519196a001c72784f30a821584702868f02d204d4758865d0cd6172c0408953202a0db453a8849071200f47ab8fdd14e21eec099878b1e422dca01ec4870c8e18c442c4015800e00144ce84f30012158400a855d0d16380c7548389074202044a983d11bfa075c0d58c73007a1c8439185d31c62020c09c851f1f2a20bc0be4083916a099445d406793a209944ea4015802a015600483b1010500560048561002a00e60eb8066802b38140038005133a158404183890102254c1758015119a285420f8a22802b00ac4464005933a002400280390a3232d4058855d0d1616bc21a8a471eaa380c31b863f00aa202c28c8e4f039a059c0378015151a01040ea40b18072002427980b1092e15042a8890d1022239c47586b71c9e04f41bb8e83073201bc3b787710c4e1e7c38d87af132e3a040d2843f120102c633e8135039a19747e2880c8073017470280090ac2239c47d881110e60ddc736809f00021c5c480803900dd005657881e5031500164ce80090ac200142ae868b1c0602044a988fb10221fb401e80150161001600380090ac202044a98a751022393c00a83b1000a381447d803d01630d7c48040a19142397c4d5405d8012239c0bf88728087001c0a381cd0dce13c40fb805c80570e6c35b84f3092e))) (q (q (ReplayFast.packedGroup 6 0x33a40bc8c1c804b2f1c1368cf280472cc41368b4e8043000c1f1401b807626d200bc00300dd00565c18b8904e62dfa009c4cd16ae09ba001c019000600460e980868017202423287fa801334543518d208007000c00a800b1e2e002c00a8003004a0022005c0150012000c0058011010e072c53a83b103d23724009809d1a02005a008c00b002a000c00880088017002c00ac0090006006400d802b14ea0e847528007002a07a40108005006619dc011401b80320024752801a805700240158018804b32b40124011949200440eb402b83a22922012ca490062075a005c009000614640294009800600640068009010e072c1e5800b1e2e0ec2005c0190016002600c80250056002401a889f138a239c35d802d138d00d600c802b001200e401a890a807300640068833007204dc0ad83cb0712132c744893d133a1c8c2838e311ade0ae4510403980320094465803586ee3eec1df402b804a0064015889f1356271401a88e70396021a01ac349072e314c1df402b805600341e583d10712072c43988eb121604dc0ae8538805700346fe803907960e240d587231c6200f409b802b127a0ae401a403d91421d844654039900a0f7c41e403594423aac50940259fd60062011cd0f04b60652010c07700e60b0c1938325064600d43ba40178d163db44678ed88027004c00b868b01223db200dc00303d2017c52481d118f201646808f6d0bda3b62005c0030d161402001c01b00460094411800303a2072c44088d500422544016894f12de1794005894912860c844ce402d94820efa012c0230036208c4988003001a07440e583cb110223541c4815d03561c8c7188025129e25bc0058949133a04e449e40259d923bd405189428007008c001400b8bca25bc00680250015008e00d8019001a07440e5802d079600841c48ea5133a001444680391022240405f8321004623ec2f2890a807304e40068e8908ca314c390865d0d3e1c547b4885f1cba2882016c019001a0f2c1c4801b03960744752828e804b144465a807d06d9008e09c86b3033d008604586ba8007000c4a6401b810e006600189a0802b15ec0f580aa8017025c14e4009801a0e7c1e040059d56188c2a5835b0c8e109430183448007002446f801b0016000c01189730ec225aa001c00b002a1aec00c84fd0daa271c5118377000602bc4314003802a002c35d854100321b5451184fd0036000c0028063050e1c5401e87b91c49006600586bb000600542b08a21138a28e41bb839b00321e8c53d87130e2a36643dc81ab098a3c2a00cc0030016271400a8a21003600142a08287039a284c72b84fb091a04cc2ab85628017006c00180150ac2001c00580811c9e254c53a8389004213f436a8019131a25cc0b0826518e6120c248804910b100660128a230032218a010c01b0ac202044a98a750712001c727800b000600542a085511442277442f8eff02c21244394826518e63f7450984bf098611b4514843307f228e435786b70839002e00d80050006158400587cc8037000c00a85410042006c35d8039008213f42b1802d12e61c042468761137a10cc4db402d805a2752020c8cb138a33244ee40398a821edc3dc8d990e2a3bfc050401b8012006c7b0837702b61dcc1a88060804300e40108dfd008213f4003800907960e241328c7309060ec44c28433132900e600a898c804300242b0803900821b5427e80070006005400285610116288c466815b01020f2c4a9838904ca31cc056803d09060084025404180062692010c42b0041008e0018015144227744e283971dfe05841bb82650e42284c38a8e2114f6254c044885e80432aac550802302e6053404283e5019a011a005c14b0a1a3a440b484990aba1a5c1d0834b1af6002c6d1820f0042023403b86750085000e00280031b92026455c804105ea0172020c00500060bd4001868b000a372404c8f27065e0e2455c80150a8237f402081ab0e421c54050802d090626f41ef88c08083000c0028dc9065e0e2438f888c805b26ec1ef88ba8007001428580150ac200b4001804106f602a465a804f1446277c1cb816104ca013450a404f800a142c65a825d00fa0e6c35b804f06ee055402689d50d6e0e6c2a0806713a2131426484cf02be12342b187b70f7236643b587f311da1c540d680510d8229ec072404f937626ac1b68161076a099431389b70bd2190a020c003005a0054020804f138e23341ef89de809f37f42a0839b0d6e01d40d582650e421c5472580a11d060ed44db86271bfd01060168054800700b4002850b002a00242b08901121a23ac001837b00fa32d405488e706da0e64313864680070024475800510e601743398ee90d5623542f4800311f500b6002850b002a1584609807d015201940168041138e0ddc0008e05009d010600a8561000a304c0548065005a142c34786b10b9601f41cd86b71c0a40ec33e81cd01060254034837700820002034c4910a8226dc49682650faa01a403f4095839a001460985410ac2212441a84fb091a0ddc2b180010f6e0f243b5905d06c5020e2a088511292281c27d84930faa01a4639807f88221eea016c25d000a304c702802d00fe288c4e388cd08ea285203fc541073601d403f815b0d8609944db407f8a8201d435b839b113e020c45a8377098a1324267815f091a158c3db8d990ed6) (ReplayFast.packedGroup 5 0xcc01c8007005e014400a800d0006002c007820f0042008c5d28261174d008e001800b124221f4112802280432cbc5d182251241007e2d4801b802a003402a8200802b02e400140138006023c00985ff000600c42d4800d0029004e1e88013001a0082009c007001a000c0218037024a009a006c0550006417c008802900050026004808680172eb45df82611799002600f800301720efc75281d3000a000c82f81cb03a200341008af900120104009800b008a009468f8d151a3a006c5aa402584c633f46818d0516a208dc02d400b8402000c004804103da2f345e08bd517ae2ccc34f8237080e002c2f6882a8027074c002800320be0034100800900823a9457c83bf039607440118025005a09845d68bb3176a1a7c11b810f05a2002c01a85ed0056004a016c00d04021a6c5d48bbf0d3e0b8c6cb83670059009613c826d008a33bc6788ce900370d6402d40098012006c13c826d004a1a8c674400980120d541318fc91a0d006e00d8bbf04c22eb200dc01b0d4609845e3401f83a60076002800320be0034138800300da191a00dc6a3176d004e42d880107aa1ffa002c00512de011c42f8047002600ec02c800510860efc03c8a411021004e002805d0a96218c757801e800b3e3c002805f1302004c755800d06f203ec00e805301b1004e00980059ade01742838004802703ec00d803d001a00fc00980491f0d00fe07d805f003600f44c0800d06f207b47558ee68037017c0d8801b01f603aa00dcea500be03b4216863500f203ec2a5800d00c20134025804f007e116424d855b0cb2194c03d82d500350136216854b001a3a8c22d804d07c236ec7c34061885a152c01e8eab1bb9017e755805f01f610b42a58ea50aca135c348405f92de3aac2a585650a26269446f8995130a0fec446405d80763a942a58e451a22267402c813900ba25ec3e28985132a1db446f405d808e0174001884280bb0164752899d008e210c09c85451a221f144088dcf06f2121202ccd6f0a262232023cea5001a152c722804706f2152c6b785131d5e15ac752803b133a0164456807111ed01664b7854b1d5e024a023c1911b76011a00ac059002a09e413a4059802a31a413f8c4280ab005c035401384ba004a002c00512a5000e0018952805f0974017405384ba1482028c25d0a49013e12e8ee0809b09746dc404b84ba3d92024c25d1231011e48a895280870974558404184ba16c201ec25d1e5900e612e8fb8806b097434a403384ba07da018c25d0c4900b60168bbd04c22eaa016c27904da339a015c02b0047008c13c8261165d00ae016827904da00aa016c4dd04c22eb40bc8b7a8057)) (q (ReplayFast.packedGroup 1 0xa000c003003e00042fd80308003005c0018379001a004c003801b0002074c00480030c923e641df85eb00821e140f685b317a9001e00f80030036) (ReplayFast.packedGroup 0 0x15c00c80110032007400080050031000600980010006074c00c40038b5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25667 : (runProg 6 (evenMask 217) (s25667,get4 s25667 0) p25667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u29 := (R (R (R (R (R Z5540 u23 23) u62 62) u87 87) u93 93) u126 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z958 u17 17) u23 23),(R (R Z5786 u62 62) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R Z1833 u97 97),(R Z7139 u104 104),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2718 113)⟩,⟨⟨Z178,(R (R Z4950 u62 62) u126 126),Z178,Z178⟩,⟨Z1113,Z6182,Z1113,Z1113⟩,⟨Z2050,(R Z7365 u16 16),Z2050,Z2050⟩,(R Z2998 u126 126)⟩,⟨⟨Z357,(R (R Z5290 u62 62) u126 126),Z357,Z357⟩,⟨Z1343,(R Z6511 u104 104),Z1343,Z1343⟩,⟨(R u43 Z2250 43),Z7597,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3388⟩,⟨⟨(R Z590 u16 16),(R (R Z5553 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z6919 u16 16),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,(R u113 Z2512 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4796,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R Z5835 u62 62) u126 126),Z995,Z995⟩,⟨(R Z1886 u104 104),(R Z7227 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z201 1),(R (R Z5000 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1145 u88 88),(R Z6280 u16 16),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2174,(R Z7426 u88 88),Z2174,Z2174⟩,Z3067⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R (R Z5338 u23 23) u62 62) u87 87) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1383,Z6640,Z1383,Z1383⟩,⟨(R u45 Z2309 45),(R Z7655 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1605,Z6944,Z1605,Z1605⟩,(R u113 Z2551 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4865,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z5972,Z1019,Z1019⟩,⟨Z1955,(R Z7294 u16 16),Z1955,Z1955⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z263,(R (R Z5040 u62 62) u126 126),Z263,Z263⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z6356 u88 88),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u43 Z2212 43),Z7457,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3237⟩,⟨⟨Z488,Z5387,Z488,Z488⟩,⟨Z1418,(R (R Z6767 u16 16) u88 88),Z1418,Z1418⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7736 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3506⟩,⟨⟨Z808,(R (R Z5641 u62 62) u126 126),Z808,Z808⟩,⟨(R u64 Z1638 64),(R Z6973 u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u113 Z2613 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4902,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,(R Z6056 u88 88),Z1097,Z1097⟩,⟨Z1994,(R Z7329 u16 16),Z1994,Z1994⟩,(R Z2968 u62 62)⟩,⟨⟨Z309,(R (R Z5234 u23 23) u87 87),Z309,Z309⟩,⟨Z1318,Z6434,Z1318,Z1318⟩,⟨(R u107 Z2234 107),Z7535,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3319⟩,⟨⟨(R u43 Z531 43),(R (R Z5513 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1439,Z6849,Z1439,Z1439⟩,Z2435,Z3578⟩,⟨⟨(R Z904 u17 17),Z5753,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1770,Z7009,Z1770,Z1770⟩,(R u120 Z2666 120),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4768,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z5797,Z971,Z971⟩,⟨Z1853,(R (R Z7178 u16 16) u92 92),Z1853,Z1853⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,(R (R Z4967 u23 23) u87 87),Z185,Z185⟩,⟨Z1127,Z6216,Z1127,Z1127⟩,⟨Z2056,(R Z7399 u88 88),Z2056,Z2056⟩,(R u107 Z3028 107)⟩,⟨⟨Z365,(R (R Z5305 u62 62) u126 126),Z365,Z365⟩,⟨Z1353,(R Z6552 u92 92),Z1353,Z1353⟩,⟨(R u107 Z2270 107),Z7601,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3415⟩,⟨⟨Z609,(R (R Z5559 u23 23) u87 87),Z609,Z609⟩,⟨Z1572,(R Z6923 u16 16),Z1572,Z1572⟩,(R u49 Z2523 49),Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4814 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R (R Z5850 u62 62) u126 126),Z999,Z999⟩,⟨Z1890,Z7239,Z1890,Z1890⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u65 Z225 65),Z5015,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,(R Z6304 u88 88),Z1215,Z1215⟩,⟨Z2178,(R Z7431 u88 88),Z2178,Z2178⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z414 1),Z5346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z6680,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z7660 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5590,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6959 u88 88),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2555 113),Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4874 u62 62) u126 126),Z88,Z88⟩,⟨(R (R Z1037 u88 88) u92 92),Z5996,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1965,(R Z7302 u16 16),Z1965,Z1965⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z277,(R (R Z5049 u62 62) u126 126),Z277,Z277⟩,⟨(R (R Z1306 u81 81) u93 93),Z6372,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u43 Z2218 43),(R (R Z7502 u88 88) u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3255⟩,⟨⟨Z500,(R (R Z5395 u62 62) u126 126),Z500,Z500⟩,⟨Z1423,(R Z6787 u104 104),Z1423,Z1423⟩,⟨(R u109 Z2356 109),(R Z7741 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3524⟩,⟨⟨Z812,Z5663,Z812,Z812⟩,⟨Z1654,(R Z6978 u88 88),Z1654,Z1654⟩,Z2626,Z3800⟩⟩,⟨⟨⟨Z160,Z4927,Z160,Z160⟩,⟨Z1101,Z6076,Z1101,Z1101⟩,⟨Z2008,(R (R Z7334 u16 16) u88 88),Z2008,Z2008⟩,Z2975⟩,⟨⟨Z330,Z5249,Z330,Z330⟩,⟨Z1322,(R Z6452 u88 88),Z1322,Z1322⟩,⟨(R u107 Z2238 107),(R (R Z7568 u88 88) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3325⟩,⟨⟨(R u107 Z548 107),(R (R Z5518 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1475 29),Z6853,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2484 u128 128),Z3587⟩,⟨⟨Z920,Z5758,Z920,Z920⟩,⟨Z1775,(R (R Z7056 u16 16) u88 88),Z1775,Z1775⟩,(R u120 Z2671 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4782 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),(R (R Z5809 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1862,Z7191,Z1862,Z1862⟩,(R Z2757 u56 56)⟩,⟨⟨Z189,Z4979,Z189,Z189⟩,⟨Z1131,(R Z6242 u16 16),Z1131,Z1131⟩,⟨Z2064,Z7406,Z2064,Z2064⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z374 u16 16),Z5324,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1357 u92 92),Z6582,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2274 107),(R (R Z7633 u88 88) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3434⟩,⟨⟨(R Z616 u92 92),(R (R Z5567 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1578,(R Z6928 u16 16),Z1578,Z1578⟩,(R u49 Z2527 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4823 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z5862 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R (R Z7251 u92 92) u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2816 120)⟩,⟨⟨(R u65 Z232 65),Z5024,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1224 u23 23) u56 56),Z6316,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2200,Z7442,Z2200,Z2200⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z455,(R (R Z5361 u62 62) u126 126),Z455,Z455⟩,⟨(R Z1409 u92 92),(R Z6719 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z7697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨Z752,Z5611,Z752,Z752⟩,⟨(R (R Z1624 u87 87) u93 93),Z6963,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2575,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4881 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R Z6007 u104 104),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1986,(R (R Z7320 u16 16) u88 88),Z1986,Z1986⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z294 u78 78),Z5198,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1310,(R Z6410 u92 92),Z1310,Z1310⟩,⟨(R u43 Z2225 43),Z7513,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z507 u78 78),(R (R Z5417 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1429,Z6809,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7778,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3548⟩,⟨⟨Z822,(R (R Z5678 u62 62) u126 126),Z822,Z822⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6997 u92 92),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R Z2653 u56 56),Z3814⟩⟩,⟨⟨⟨Z164,Z4934,Z164,Z164⟩,⟨Z1105,Z6112,Z1105,Z1105⟩,⟨Z2021,(R (R Z7340 u16 16) u88 88),Z2021,Z2021⟩,Z2987⟩,⟨⟨Z348,Z5269,Z348,Z348⟩,⟨Z1326,(R Z6464 u88 88),Z1326,Z1326⟩,⟨Z2242,(R (R Z7572 u88 88) u104 104),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u107 Z557 107),(R (R Z5526 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,(R Z6871 u104 104),Z1519,Z1519⟩,(R u49 Z2491 49),Z3595⟩,⟨⟨Z927,Z5765,Z927,Z927⟩,⟨(R Z1781 u97 97),Z7086,(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2678,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z5820,Z991,Z991⟩,⟨Z1879,Z7200,Z1879,Z1879⟩,(R u120 Z2763 120)⟩,⟨⟨Z193,Z4984,Z193,Z193⟩,⟨Z1141,(R Z6260 u16 16),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7417 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z384,(R (R Z5331 u23 23) u87 87),Z384,Z384⟩,⟨Z1362,(R Z6608 u104 104),Z1362,Z1362⟩,⟨(R u107 Z2278 107),(R (R Z7647 u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3455⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5572 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1585 29),Z6937,(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u49 Z2531 49),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R (R Z5872 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1943,Z7263,Z1943,Z1943⟩,Z2827⟩,⟨⟨Z244,Z5033,Z244,Z244⟩,⟨Z1254,Z6336,Z1254,Z1254⟩,⟨Z2204,(R Z7451 u92 92),Z2204,Z2204⟩,(R u109 Z3143 109)⟩,⟨⟨(R u14 Z472 14),(R (R Z5380 u62 62) u126 126),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1414,(R Z6742 u104 104),Z1414,Z1414⟩,⟨(R u109 Z2327 109),Z7703,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3500⟩,⟨⟨Z772,Z5629,Z772,Z772⟩,⟨Z1630,Z6967,Z1630,Z1630⟩,(R u113 Z2602 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4887 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z6036,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R Z1990 u104 104),(R Z7325 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z5222 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1314,Z6422,Z1314,Z1314⟩,⟨(R u107 Z2229 107),(R Z7526 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z512,(R (R Z5471 u62 62) u126 126),Z512,Z512⟩,⟨Z1433,Z6830,Z1433,Z1433⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7784 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3564⟩,⟨⟨(R Z826 u78 78),(R (R Z5696 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1755 u33 33),Z7004,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u120 Z2661 120),Z3823⟩⟩,⟨⟨⟨Z172,Z4940,Z172,Z172⟩,⟨Z1109,Z6134,Z1109,Z1109⟩,⟨(R Z2044 u104 104),(R (R Z7357 u16 16) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2994 u126 126)⟩,⟨⟨(R Z352 u87 87),Z5282,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1339,(R Z6476 u88 88),Z1339,Z1339⟩,⟨(R u43 Z2246 43),(R Z7576 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3373⟩,⟨⟨Z579,(R (R Z5546 u23 23) u87 87),Z579,Z579⟩,⟨(R u29 (R u14 Z1527 14) 29),(R Z6901 u16 16),(R u29 (R u14 Z1527 14) 29),(R u29 (R u14 Z1527 14) 29)⟩,(R u113 Z2506 113),Z3615⟩,⟨⟨(R Z933 u81 81),(R (R Z5772 u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u107 Z1815 107),(R Z7113 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4748,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z959 u17 17) u23 23),Z5787,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1837,Z7140,Z1837,Z1837⟩,(R u113 Z2719 113)⟩,⟨⟨Z179,Z4953,Z179,Z179⟩,⟨Z1114,Z6184,Z1114,Z1114⟩,⟨Z2051,(R Z7367 u16 16),Z2051,Z2051⟩,(R u43 Z3005 43)⟩,⟨⟨Z359,Z5295,Z359,Z359⟩,⟨Z1350,(R Z6534 u92 92),Z1350,Z1350⟩,⟨(R u43 Z2251 43),Z7598,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3392⟩,⟨⟨(R Z591 u16 16),(R (R Z5556 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R Z6920 u16 16) u88 88),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,(R u113 Z2515 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4797 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R (R Z5837 u62 62) u126 126),Z996,Z996⟩,⟨Z1887,(R (R Z7228 u88 88) u92 92),Z1887,Z1887⟩,(R u120 Z2776 120)⟩,⟨⟨(R u1 Z206 1),Z5012,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z6296,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,(R (R Z7428 u88 88) u104 104),Z2175,Z2175⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5339 u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1397,(R Z6656 u104 104),Z1397,Z1397⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7656 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3463⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5580 u23 23) u87 87),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1608,Z6946,Z1608,Z1608⟩,(R u113 Z2552 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5978,Z1025,Z1025⟩,⟨Z1956,(R (R Z7295 u16 16) u88 88),Z1956,Z1956⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u14 Z267 14),Z5044,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z6364 u92 92),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u43 Z2213 43),Z7458,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3248⟩,⟨⟨Z489,(R (R Z5388 u62 62) u126 126),Z489,Z489⟩,⟨Z1419,(R (R Z6769 u16 16) u92 92),Z1419,Z1419⟩,⟨(R u45 Z2334 45),(R Z7737 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3517⟩,⟨⟨Z809,(R (R Z5645 u62 62) u126 126),Z809,Z809⟩,⟨(R u64 Z1640 64),(R Z6974 u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2614 113),Z3794⟩⟩,⟨⟨⟨Z141,(R (R Z4903 u62 62) u126 126),Z141,Z141⟩,⟨Z1098,(R Z6064 u92 92),Z1098,Z1098⟩,⟨(R Z1995 u104 104),(R Z7330 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2970⟩,⟨⟨(R Z321 u23 23),Z5235,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1319,Z6438,Z1319,Z1319⟩,⟨(R u107 Z2235 107),Z7536,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3320⟩,⟨⟨(R u107 Z542 107),(R (R Z5514 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1467 29),(R Z6850 u104 104),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R Z2457 u16 16),Z3581⟩,⟨⟨(R Z905 u17 17),Z5754,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1771,Z7012,Z1771,Z1771⟩,(R u120 Z2667 120),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u23 23) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z983 u81 81) u87 87),Z5799,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1856,(R Z7179 u16 16),Z1856,Z1856⟩,Z2731⟩,⟨⟨Z186,(R (R Z4971 u23 23) u87 87),Z186,Z186⟩,⟨Z1128,Z6220,Z1128,Z1128⟩,⟨Z2058,(R Z7401 u92 92),Z2058,Z2058⟩,(R u107 Z3031 107)⟩,⟨⟨Z366,(R (R Z5310 u62 62) u126 126),Z366,Z366⟩,⟨(R Z1354 u92 92),(R Z6556 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2271 107),Z7602,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3417⟩,⟨⟨(R Z612 u92 92),(R (R Z5563 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 Z1573 29),(R Z6925 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2524 49),Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4817 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,(R (R Z5852 u62 62) u126 126),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R Z7242 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨(R u65 Z226 65),Z5018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,Z6308,Z1218,Z1218⟩,⟨Z2193,(R Z7432 u88 88),Z2193,Z2193⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z437 65),Z5349,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z6696,Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z7688 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5596 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1621 u93 93),Z6960,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2556 113),Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z6000,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R Z7303 u16 16),Z1967,Z1967⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z283,(R (R Z5054 u62 62) u126 126),Z283,Z283⟩,⟨Z1307,(R Z6402 u88 88),Z1307,Z1307⟩,⟨(R u43 Z2219 43),(R Z7503 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z501,(R (R Z5401 u62 62) u126 126),Z501,Z501⟩,⟨Z1424,Z6797,Z1424,Z1424⟩,⟨(R u109 Z2357 109),Z7772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3545⟩,⟨⟨Z813,Z5664,Z813,Z813⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6980 u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,Z2628,Z3810⟩⟩,⟨⟨⟨Z161,Z4928,Z161,Z161⟩,⟨Z1102,Z6084,Z1102,Z1102⟩,⟨Z2017,(R (R Z7336 u16 16) u88 88),Z2017,Z2017⟩,Z2976⟩,⟨⟨Z335,(R (R Z5256 u62 62) u126 126),Z335,Z335⟩,⟨Z1323,(R (R Z6456 u88 88) u92 92),Z1323,Z1323⟩,⟨(R u107 Z2239 107),(R Z7569 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3328⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1477 29),(R Z6863 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2485 u104 104) u128 128),Z3589⟩,⟨⟨Z922,(R (R Z5759 u62 62) u126 126),Z922,Z922⟩,⟨(R Z1778 u97 97),(R Z7059 u16 16),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u120 Z2672 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5814 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1863,(R Z7192 u92 92),Z1863,Z1863⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z190,Z4981,Z190,Z190⟩,⟨Z1138,(R Z6244 u16 16),Z1138,Z1138⟩,⟨Z2067,(R Z7411 u88 88),Z2067,Z2067⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z375 u16 16),(R (R Z5325 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1358,Z6584,Z1358,Z1358⟩,⟨(R u107 Z2275 107),(R Z7634 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3451⟩,⟨⟨(R Z617 u92 92),(R (R Z5569 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1579,(R Z6930 u16 16),Z1579,Z1579⟩,(R u49 Z2528 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z5866 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R Z7252 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z233 65),Z5026,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1225 u23 23) u56 56),Z6320,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2201,(R Z7444 u92 92),Z2201,Z2201⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z459,Z5373,Z459,Z459⟩,⟨(R Z1410 u92 92),Z6722,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7699 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩,⟨⟨Z756,Z5612,Z756,Z756⟩,⟨Z1625,Z6964,Z1625,Z1625⟩,(R u49 Z2576 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z6012,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1987,(R Z7321 u16 16),Z1987,Z1987⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z295 u78 78),Z5199,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1311,Z6414,Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R Z7516 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3263⟩,⟨⟨(R Z508 u78 78),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,(R Z6812 u104 104),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7779,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3550⟩,⟨⟨Z823,Z5679,Z823,Z823⟩,⟨Z1731,Z7001,Z1731,Z1731⟩,(R Z2654 u56 56),Z3817⟩⟩,⟨⟨⟨Z165,(R (R Z4935 u62 62) u126 126),Z165,Z165⟩,⟨Z1106,Z6118,Z1106,Z1106⟩,⟨Z2038,(R (R Z7341 u16 16) u88 88),Z2038,Z2038⟩,Z2988⟩,⟨⟨(R Z349 u87 87),Z5271,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1327,(R Z6466 u88 88),Z1327,Z1327⟩,⟨(R u43 Z2243 43),(R Z7573 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3353⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1520 29),(R Z6872 u104 104),(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u49 Z2495 49),Z3596⟩,⟨⟨(R Z930 u81 81),(R (R Z5766 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1782 u97 97),Z7098,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2681,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4790,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R Z5821 u62 62) u126 126),Z992,Z992⟩,⟨Z1883,Z7206,Z1883,Z1883⟩,(R u120 Z2764 120)⟩,⟨⟨Z194,Z4985,Z194,Z194⟩,⟨(R Z1142 u88 88),(R Z6264 u16 16),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7419,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3052⟩,⟨⟨Z390,(R (R Z5333 u23 23) u87 87),Z390,Z390⟩,⟨Z1365,Z6612,Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R Z7652 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3456⟩,⟨⟨(R u14 Z688 14),(R (R Z5574 u23 23) u87 87),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1588 29),Z6938,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2532 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4846,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,Z5956,Z1008,Z1008⟩,⟨Z1944,(R Z7272 u104 104),Z1944,Z1944⟩,Z2830⟩,⟨⟨Z247,(R (R Z5034 u62 62) u126 126),Z247,Z247⟩,⟨(R u29 Z1255 29),Z6340,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z7454,Z2205,Z2205⟩,(R u109 Z3145 109)⟩,⟨⟨Z475,Z5382,Z475,Z475⟩,⟨Z1415,Z6755,Z1415,Z1415⟩,⟨(R u109 Z2328 109),(R Z7733 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3501⟩,⟨⟨Z773,(R (R Z5630 u62 62) u126 126),Z773,Z773⟩,⟨(R u64 Z1632 64),Z6969,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2603 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4892 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z6040 u16 16),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R Z1991 u104 104),(R (R Z7326 u16 16) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2942⟩,⟨⟨(R Z299 u78 78),(R (R Z5225 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1315,Z6424,Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z7532,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u43 Z519 43),Z5485,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1434,(R Z6833 u104 104),Z1434,Z1434⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3569⟩,⟨⟨(R Z827 u78 78),(R (R Z5700 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1756 u33 33),Z7005,(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2662,Z3825⟩⟩,⟨⟨⟨Z173,Z4942,Z173,Z173⟩,⟨Z1110,(R Z6148 u104 104),Z1110,Z1110⟩,⟨(R Z2046 u104 104),(R (R Z7360 u16 16) u92 92),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2995 u126 126)⟩,⟨⟨Z353,(R (R Z5283 u62 62) u126 126),Z353,Z353⟩,⟨Z1340,(R Z6480 u88 88),Z1340,Z1340⟩,⟨(R u43 Z2247 43),Z7579,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3375⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u14 Z1531 14),Z6904,(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u113 Z2507 113),Z3620⟩,⟨⟨(R Z934 u81 81),Z5776,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u107 Z1819 107),Z7119,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2708 113),Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z960 u17 17),(R (R Z5788 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1849,(R Z7175 u16 16),Z1849,Z1849⟩,(R u113 Z2720 113)⟩,⟨⟨Z180,Z4954,Z180,Z180⟩,⟨Z1115,(R Z6188 u88 88),Z1115,Z1115⟩,⟨Z2053,(R (R Z7377 u16 16) u104 104),Z2053,Z2053⟩,(R u43 Z3009 43)⟩,⟨⟨Z360,(R (R Z5296 u62 62) u126 126),Z360,Z360⟩,⟨Z1351,(R Z6536 u92 92),Z1351,Z1351⟩,⟨(R u43 Z2252 43),(R Z7599 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3395⟩,⟨⟨Z596,(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126),Z596,Z596⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z6921 u16 16),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4798,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R (R Z5841 u62 62) u126 126),Z997,Z997⟩,⟨(R Z1888 u104 104),(R Z7229 u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z213 1),Z5013,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1212,Z6298,Z1212,Z1212⟩,⟨Z2176,(R Z7429 u88 88),Z2176,Z2176⟩,Z3080⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5343,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1398,(R Z6664 u104 104),Z1398,Z1398⟩,⟨(R u109 Z2313 109),(R Z7657 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3464⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1617,(R Z6947 u88 88),Z1617,Z1617⟩,(R u113 Z2553 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5984 u88 88),Z1031,Z1031⟩,⟨Z1959,(R (R Z7297 u16 16) u92 92),Z1959,Z1959⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z270,(R (R Z5045 u62 62) u126 126),Z270,Z270⟩,⟨(R Z1304 u81 81),Z6366,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u43 Z2214 43),Z7459,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3250⟩,⟨⟨Z495,Z5389,Z495,Z495⟩,⟨Z1420,(R Z6777 u16 16),Z1420,Z1420⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7738 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3519⟩,⟨⟨Z810,(R (R Z5650 u62 62) u126 126),Z810,Z810⟩,⟨(R u64 Z1643 64),(R Z6975 u88 88),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u113 Z2616 113),Z3795⟩⟩,⟨⟨⟨Z158,(R (R Z4923 u23 23) u87 87),Z158,Z158⟩,⟨Z1099,Z6066,Z1099,Z1099⟩,⟨Z2000,(R (R Z7332 u16 16) u88 88),Z2000,Z2000⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z323 u23 23),Z5244,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1320,Z6442,Z1320,Z1320⟩,⟨(R u107 Z2236 107),Z7537,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R u107 Z545 107),(R (R Z5515 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1468 29),Z6851,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2482 u104 104) u128 128),Z3583⟩,⟨⟨(R Z906 u17 17),Z5755,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1772,Z7032,Z1772,Z1772⟩,Z2668,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4771,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5800 u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1858,(R Z7180 u16 16),Z1858,Z1858⟩,Z2734⟩,⟨⟨Z187,(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126),Z187,Z187⟩,⟨Z1129,(R Z6236 u16 16),Z1129,Z1129⟩,⟨Z2060,Z7402,Z2060,Z2060⟩,(R u107 Z3033 107)⟩,⟨⟨Z369,(R (R Z5312 u62 62) u126 126),Z369,Z369⟩,⟨(R Z1355 u92 92),(R Z6560 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2272 107),Z7603,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3432⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 Z1575 29),(R (R Z6926 u16 16) u104 104),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u49 Z2525 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z5855 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u109 Z1918 109),Z7246,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨(R u65 Z227 65),(R (R Z5019 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1222 u23 23),(R Z6312 u92 92),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2198,(R Z7434 u92 92),Z2198,Z2198⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5350 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R Z6715 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z7691 u92 92) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5608,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6961 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u113 Z2557 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z6005 u104 104),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1975,(R (R Z7310 u16 16) u92 92),Z1975,Z1975⟩,Z2893⟩,⟨⟨Z285,(R (R Z5056 u62 62) u126 126),Z285,Z285⟩,⟨Z1308,(R Z6404 u88 88),Z1308,Z1308⟩,⟨(R u43 Z2223 43),(R (R Z7506 u88 88) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z505,(R (R Z5410 u62 62) u126 126),Z505,Z505⟩,⟨Z1425,(R Z6800 u104 104),Z1425,Z1425⟩,⟨(R u109 Z2360 109),(R Z7776 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3546⟩,⟨⟨Z820,Z5666,Z820,Z820⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6992 u92 92),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R Z2650 u56 56),Z3811⟩⟩,⟨⟨⟨Z162,Z4929,Z162,Z162⟩,⟨Z1103,Z6096,Z1103,Z1103⟩,⟨Z2018,(R (R Z7338 u16 16) u88 88),Z2018,Z2018⟩,Z2982⟩,⟨⟨Z341,Z5257,Z341,Z341⟩,⟨Z1324,(R Z6458 u88 88),Z1324,Z1324⟩,⟨(R u107 Z2240 107),(R Z7570 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3341⟩,⟨⟨(R u107 Z554 107),(R (R Z5523 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 (R Z1489 u13 13) 29),(R Z6869 u104 104),(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,(R (R Z2486 u104 104) u128 128),Z3591⟩,⟨⟨Z923,Z5761,Z923,Z923⟩,⟨(R Z1779 u97 97),(R Z7070 u88 88),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u120 Z2673 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5816 u62 62) u126 126),Z989,Z989⟩,⟨Z1867,Z7193,Z1867,Z1867⟩,(R Z2759 u62 62)⟩,⟨⟨Z191,Z4982,Z191,Z191⟩,⟨Z1139,(R (R Z6248 u16 16) u88 88),Z1139,Z1139⟩,⟨(R Z2072 u56 56),Z7414,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z380,(R (R Z5327 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1359 u92 92),Z6586,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2276 107),(R (R Z7643 u88 88) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3452⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z6933,Z1582,Z1582⟩,(R u49 Z2529 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5867,Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z7255 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2819 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z5027 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6328 u104 104),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2202,(R (R Z7447 u92 92) u104 104),Z2202,Z2202⟩,Z3105⟩,⟨⟨(R u14 Z466 14),Z5376,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1411 u92 92),(R Z6725 u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z7701,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩,⟨⟨Z758,(R (R Z5615 u62 62) u126 126),Z758,Z758⟩,⟨Z1626,(R Z6965 u104 104),Z1626,Z1626⟩,(R u49 Z2579 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z6016,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1988,(R (R Z7322 u16 16) u92 92),Z1988,Z1988⟩,(R u113 Z2928 113)⟩,⟨⟨Z296,(R (R Z5206 u62 62) u126 126),Z296,Z296⟩,⟨Z1312,Z6416,Z1312,Z1312⟩,⟨(R u107 Z2227 107),(R Z7522 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z510 u78 78),Z5435,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,(R Z6820 u88 88),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7782 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3553⟩,⟨⟨(R Z824 u78 78),(R (R Z5685 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,Z7002,Z1742,Z1742⟩,(R u120 Z2659 120),Z3818⟩⟩,⟨⟨⟨Z166,Z4936,Z166,Z166⟩,⟨Z1107,(R Z6124 u88 88),Z1107,Z1107⟩,⟨Z2041,(R Z7344 u16 16),Z2041,Z2041⟩,Z2992⟩,⟨⟨(R Z350 u87 87),Z5274,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1330,(R Z6468 u88 88),Z1330,Z1330⟩,⟨(R u43 Z2244 43),(R Z7574 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3357⟩,⟨⟨Z559,(R (R Z5542 u23 23) u87 87),Z559,Z559⟩,⟨(R u29 (R u14 Z1522 14) 29),(R Z6885 u16 16),(R u29 (R u14 Z1522 14) 29),(R u29 (R u14 Z1522 14) 29)⟩,(R u49 Z2496 49),Z3613⟩,⟨⟨(R Z931 u81 81),Z5769,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1784,(R (R Z7108 u88 88) u92 92),Z1784,Z1784⟩,(R u49 Z2682 49),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z4791,Z35,Z35⟩,⟨Z993,(R (R Z5826 u62 62) u126 126),Z993,Z993⟩,⟨(R Z1884 u104 104),(R Z7215 u88 88),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2770⟩,⟨⟨(R u1 Z195 1),Z4988,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z6268 u16 16),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7424 u88 88) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z400 u88 88),(R (R Z5334 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1368,Z6616,Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R Z7653 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3458⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1591,Z6941,Z1591,Z1591⟩,(R u113 Z2549 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4847 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5960,Z1009,Z1009⟩,⟨Z1947,Z7276,Z1947,Z1947⟩,(R Z2839 u87 87)⟩,⟨⟨(R u14 Z261 14),Z5035,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1278 u17 17),Z6344,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2206,(R Z7455 u104 104),Z2206,Z2206⟩,Z3211⟩,⟨⟨(R u14 Z478 14),Z5383,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1416,(R Z6758 u104 104),Z1416,Z1416⟩,⟨(R u45 Z2330 45),(R Z7734 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3503⟩,⟨⟨Z775,(R (R Z5636 u62 62) u126 126),Z775,Z775⟩,⟨(R u64 Z1634 64),(R Z6971 u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2604 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4896 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6044,Z1095,Z1095⟩,⟨(R Z1992 u104 104),(R Z7327 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2946⟩,⟨⟨Z300,(R (R Z5232 u23 23) u87 87),Z300,Z300⟩,⟨Z1316,(R Z6426 u104 104),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R Z7533 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3317⟩,⟨⟨(R u43 Z522 43),(R (R Z5509 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1435,(R Z6839 u92 92),Z1435,Z1435⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7792,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3572⟩,⟨⟨(R Z829 u78 78),(R (R Z5705 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1768,Z7006,Z1768,Z1768⟩,Z2663,Z3830⟩⟩,⟨⟨⟨Z176,Z4944,Z176,Z176⟩,⟨Z1111,Z6152,Z1111,Z1111⟩,⟨(R Z2047 u104 104),(R Z7362 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2996⟩,⟨⟨Z354,Z5284,Z354,Z354⟩,⟨Z1341,(R Z6484 u88 88),Z1341,Z1341⟩,⟨(R u43 Z2248 43),(R Z7588 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3378⟩,⟨⟨(R Z587 u16 16),(R (R Z5550 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u14 Z1533 14),(R Z6905 u88 88),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u113 Z2508 113),Z3632⟩,⟨⟨Z936,(R (R Z5777 u62 62) u126 126),Z936,Z936⟩,⟨(R u107 Z1827 107),(R Z7128 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113),Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R Z5794 u62 62) u126 126),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1850,(R (R Z7176 u16 16) u88 88),Z1850,Z1850⟩,(R u113 Z2725 113)⟩,⟨⟨Z184,(R (R Z4966 u23 23) u87 87),Z184,Z184⟩,⟨Z1126,(R Z6196 u92 92),Z1126,Z1126⟩,⟨Z2054,(R (R Z7383 u16 16) u104 104),Z2054,Z2054⟩,(R u43 Z3018 43)⟩,⟨⟨Z363,(R (R Z5301 u62 62) u126 126),Z363,Z363⟩,⟨Z1352,(R Z6540 u92 92),Z1352,Z1352⟩,⟨(R u107 Z2269 107),Z7600,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3412⟩,⟨⟨Z602,(R (R Z5558 u23 23) u87 87),Z602,Z602⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z6922 u16 16) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,Z2522,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4813 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R (R Z5845 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1889 u104 104),(R Z7233 u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2787⟩,⟨⟨(R u65 Z221 65),Z5014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,Z6300,Z1213,Z1213⟩,⟨Z2177,(R Z7430 u88 88),Z2177,Z2177⟩,Z3092⟩,⟨⟨Z406,Z5345,Z406,Z406⟩,⟨Z1399,Z6676,Z1399,Z1399⟩,⟨(R u109 Z2314 109),(R Z7658 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨Z724,(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),Z724,Z724⟩,⟨(R (R Z1619 u87 87) u93 93),Z6950,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u113 Z2554 113),Z3718⟩⟩,⟨⟨⟨Z87,Z4873,Z87,Z87⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5992 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R Z7298 u16 16),Z1962,Z1962⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z276,Z5048,Z276,Z276⟩,⟨(R (R Z1305 u81 81) u93 93),Z6368,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u43 Z2216 43),Z7492,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3252⟩,⟨⟨Z499,Z5394,Z499,Z499⟩,⟨Z1421,Z6784,Z1421,Z1421⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7739 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3521⟩,⟨⟨Z811,(R (R Z5652 u62 62) u126 126),Z811,Z811⟩,⟨(R Z1646 u16 16),(R Z6977 u88 88),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2617 113),Z3797⟩⟩,⟨⟨⟨Z159,Z4924,Z159,Z159⟩,⟨Z1100,Z6068,Z1100,Z1100⟩,⟨Z2006,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2006,Z2006⟩,(R Z2972 u62 62)⟩,⟨⟨Z328,(R (R Z5245 u62 62) u126 126),Z328,Z328⟩,⟨Z1321,Z6444,Z1321,Z1321⟩,⟨(R u107 Z2237 107),(R Z7567 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3324⟩,⟨⟨(R u107 Z547 107),(R (R Z5516 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1471 29),Z6852,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R Z2483 u104 104),Z3585⟩,⟨⟨(R Z907 u17 17),Z5756,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1774,Z7044,Z1774,Z1774⟩,Z2669,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4781,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5805 u62 62) u126 126),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1859,(R (R Z7182 u16 16) u104 104),Z1859,Z1859⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z188,(R (R Z4978 u23 23) u87 87),Z188,Z188⟩,⟨Z1130,(R Z6240 u16 16),Z1130,Z1130⟩,⟨Z2062,(R Z7405 u104 104),Z2062,Z2062⟩,(R u107 Z3035 107)⟩,⟨⟨Z372,Z5321,Z372,Z372⟩,⟨(R Z1356 u92 92),Z6572,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2273 107),Z7608,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3433⟩,⟨⟨(R Z615 u92 92),(R (R Z5566 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1576 29),(R Z6927 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u49 Z2526 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4821 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R (R Z5860 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R Z7248 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u65 Z231 65),Z5023,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1223 u23 23) u56 56),Z6314,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2199,Z7435,Z2199,Z2199⟩,(R Z3102 u92 92)⟩,⟨⟨(R u65 Z446 65),Z5354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1408 u92 92),Z6718,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7695 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R Z749 u16 16),Z5609,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),Z6962,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2558 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z6006 u104 104),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1979,(R Z7311 u16 16),Z1979,Z1979⟩,(R u49 Z2902 49)⟩,⟨⟨Z289,(R (R Z5194 u23 23) u87 87),Z289,Z289⟩,⟨Z1309,Z6406,Z1309,Z1309⟩,⟨(R u43 Z2224 43),(R Z7507 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z506 u78 78),(R (R Z5415 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,(R Z6806 u88 88),Z1427,Z1427⟩,⟨(R (R Z2381 u78 78) u126 126),Z7777,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3547⟩,⟨⟨Z821,(R (R Z5670 u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6996 u92 92),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R Z2651 u56 56),Z3813⟩⟩,⟨⟨⟨Z163,Z4930,Z163,Z163⟩,⟨Z1104,(R Z6108 u16 16),Z1104,Z1104⟩,⟨Z2020,(R (R Z7339 u16 16) u88 88),Z2020,Z2020⟩,Z2986⟩,⟨⟨(R Z347 u87 87),Z5268,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1325,(R Z6460 u88 88),Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R Z7571 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3351⟩,⟨⟨(R u107 Z556 107),(R (R Z5525 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 (R Z1490 u13 13) 29),(R Z6870 u104 104),(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,(R u49 Z2490 49),Z3593⟩,⟨⟨Z926,Z5763,Z926,Z926⟩,⟨(R Z1780 u97 97),Z7073,(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2674,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5818,Z990,Z990⟩,⟨Z1873,(R Z7196 u104 104),Z1873,Z1873⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z192,Z4983,Z192,Z192⟩,⟨Z1140,(R (R Z6256 u16 16) u92 92),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7415,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z381,(R (R Z5328 u23 23) u87 87),Z381,Z381⟩,⟨Z1360,Z6588,Z1360,Z1360⟩,⟨(R u107 Z2277 107),(R (R (R Z7646 u88 88) u92 92) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3454⟩,⟨⟨(R u109 Z659 109),(R (R Z5571 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1584 29),(R Z6934 u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u49 Z2530 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R (R Z5868 u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1939 u97 97),Z7262,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u120 Z2821 120)⟩,⟨⟨(R u65 Z239 65),Z5028,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1227 u56 56),Z6332,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2203,(R Z7448 u92 92),Z2203,Z2203⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z471 14),Z5377,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1412,Z6739,Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z7702,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩,⟨⟨Z764,(R (R Z5623 u62 62) u126 126),Z764,Z764⟩,⟨Z1627,Z6966,Z1627,Z1627⟩,(R u49 Z2588 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6020,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1989,(R Z7323 u16 16),Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z297 u78 78),Z5207,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1313,Z6418,Z1313,Z1313⟩,⟨(R u107 Z2228 107),(R (R Z7525 u92 92) u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z511 u78 78),Z5437,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1432,(R (R Z6823 u88 88) u104 104),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7783 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3557⟩,⟨⟨(R Z825 u78 78),(R (R Z5691 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1754 u33 33),(R Z7003 u104 104),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u120 Z2660 120),Z3821⟩⟩,⟨⟨⟨Z167,Z4939,Z167,Z167⟩,⟨Z1108,(R Z6132 u92 92),Z1108,Z1108⟩,⟨(R Z2043 u104 104),(R (R Z7353 u16 16) u92 92),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z351 u87 87),(R (R Z5275 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1338,(R (R Z6472 u88 88) u104 104),Z1338,Z1338⟩,⟨(R u43 Z2245 43),(R Z7575 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3359⟩,⟨⟨Z565,(R (R Z5543 u23 23) u87 87),Z565,Z565⟩,⟨(R u29 (R u14 Z1525 14) 29),Z6892,(R u29 (R u14 Z1525 14) 29),(R u29 (R u14 Z1525 14) 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3614⟩,⟨⟨(R Z932 u81 81),Z5771,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u43 Z1789 43),(R Z7109 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R Z5830 u62 62) u126 126),Z994,Z994⟩,⟨(R Z1885 u104 104),Z7218,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u1 Z200 1),(R (R Z4989 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),(R Z6276 u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2155,(R Z7425 u88 88),Z2155,Z2155⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5335 u23 23) u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R Z6632 u104 104),Z1369,Z1369⟩,⟨(R u45 Z2306 45),(R (R Z7654 u88 88) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5576 u23 23) u87 87),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1604,Z6942,Z1604,Z1604⟩,(R u113 Z2550 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R Z5968 u16 16),Z1018,Z1018⟩,⟨Z1950,(R Z7281 u104 104),Z1950,Z1950⟩,(R u120 Z2867 120)⟩,⟨⟨(R u14 Z262 14),Z5039,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1284,Z6350,Z1284,Z1284⟩,⟨(R u43 Z2210 43),Z7456,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z483,Z5385,Z483,Z483⟩,⟨Z1417,(R Z6766 u16 16),Z1417,Z1417⟩,⟨(R u45 Z2331 45),(R (R Z7735 u92 92) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩,⟨⟨Z776,Z5640,Z776,Z776⟩,⟨Z1636,(R (R Z6972 u88 88) u92 92),Z1636,Z1636⟩,(R u113 Z2605 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4901 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z6050,Z1096,Z1096⟩,⟨(R Z1993 u104 104),(R Z7328 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2962⟩,⟨⟨Z307,(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126),Z307,Z307⟩,⟨Z1317,Z6430,Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z7534,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩,⟨⟨(R u43 Z530 43),(R (R Z5512 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1437,(R (R Z6842 u92 92) u104 104),Z1437,Z1437⟩,(R u109 (R u107 Z2421 107) 109),Z3574⟩,⟨⟨Z883,(R (R Z5707 u62 62) u126 126),Z883,Z883⟩,⟨Z1769,Z7007,Z1769,Z1769⟩,(R u120 Z2665 120),Z3842⟩⟩,⟨⟨⟨Z177,Z4946,Z177,Z177⟩,⟨Z1112,Z6176,Z1112,Z1112⟩,⟨Z2048,(R Z7363 u16 16),Z2048,Z2048⟩,(R Z2997 u126 126)⟩,⟨⟨Z356,Z5289,Z356,Z356⟩,⟨Z1342,(R Z6488 u88 88),Z1342,Z1342⟩,⟨(R u43 Z2249 43),(R Z7593 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3382⟩,⟨⟨(R Z588 u16 16),(R (R Z5552 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1556,(R Z6917 u16 16),Z1556,Z1556⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5781 u62 62) u126 126),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u107 Z1828 107),Z7138,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113),Z4742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25667 ok25667)
