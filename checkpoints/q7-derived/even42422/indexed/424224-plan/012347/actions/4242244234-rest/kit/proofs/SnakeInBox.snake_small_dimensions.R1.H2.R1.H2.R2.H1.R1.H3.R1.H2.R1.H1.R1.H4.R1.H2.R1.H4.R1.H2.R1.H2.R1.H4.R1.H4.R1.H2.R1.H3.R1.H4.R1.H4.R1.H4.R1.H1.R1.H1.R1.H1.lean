import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31336 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209221) (lf 3589) (lf 3589)) (node (lf 60119717) (lf 8881875362824216) (lf 60119717) (lf 60119717)) (node (lf 50691759) (lf 8316174478635016) (lf 50691759) (lf 50691759)) (node (lf 29151847) (lf 8601230118017086) (lf 29151847) (lf 29151847))) (node (node (lf 9293625259201028) (lf 213919) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 14641550885) (lf 7895478670761004) (lf 14641550885) (lf 14641550885)) (node (lf 31329723081) (lf 8385170444404756) (lf 31329723081) (lf 31329723081)) (lf 62758575)) (node (node (lf 6132957785691270) (lf 47793718) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 40815057964) (lf 17072545394784) (lf 40815057964) (lf 40815057964)) (node (lf 15725791765) (lf 8389845516341284) (lf 15725791765) (lf 15725791765)) (lf 65918651)) (node (node (lf 48049799) (lf 15418970390544) (lf 48049799) (lf 48049799)) (node (lf 16255315481) (lf 16246164740152) (lf 16255315481) (lf 16255315481)) (node (lf 59095765) (lf 16241447172144) (lf 59095765) (lf 59095765)) (lf 204047))) (node (node (node (lf 75399) (lf 210263) (lf 75399) (lf 75399)) (node (lf 31052357287) (lf 23395327006) (lf 31052357287) (lf 31052357287)) (node (lf 17618139967664) (lf 8316999112361992) (lf 17618139967664) (lf 17618139967664)) (lf 24755145329736)) (node (node (lf 7047339141565572) (lf 17343518406672) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16241464267940) (lf 50420782) (lf 16241464267940) (lf 16241464267940)) (node (lf 11687544482993220) (lf 14313536387092) (lf 11687544482993220) (lf 11687544482993220)) (lf 34022484709)) (node (node (lf 21258769) (lf 28505319500) (lf 21258769) (lf 21258769)) (node (lf 15450533427) (lf 33876932686) (lf 15450533427) (lf 15450533427)) (node (lf 126681) (lf 15965226039334) (lf 126681) (lf 126681)) (lf 34021432029)) (node (node (lf 14868143221908) (lf 6062590089247768) (lf 14868143221908) (lf 14868143221908)) (node (lf 94873) (lf 16248990390376) (lf 94873) (lf 94873)) (node (lf 34418833624) (lf 8601228238968880) (lf 34418833624) (lf 34418833624)) (lf 204069))) (node (node (node (lf 39129733) (lf 209251) (lf 39129733) (lf 39129733)) (node (lf 48581257) (lf 17343119423518) (lf 48581257) (lf 48581257)) (node (lf 15696547384002) (lf 7329638468569102) (lf 15696547384002) (lf 15696547384002)) (lf 65919723)) (node (node (lf 45425285) (lf 12528863702046) (lf 45425285) (lf 45425285)) (node (lf 14914706987) (lf 26891292726) (lf 14914706987) (lf 14914706987)) (node (lf 107089) (lf 8174478674646052) (lf 107089) (lf 107089)) (lf 126647)) (node (node (lf 47001235) (lf 6062176698642448) (lf 47001235) (lf 47001235)) (node (lf 47008405) (lf 14522665423892) (lf 47008405) (lf 47008405)) (node (lf 31765065) (lf 9019866489057322) (lf 31765065) (lf 31765065)) (lf 34424347838)) (node (node (lf 113301) (lf 23125317656) (lf 113301) (lf 113301)) (node (lf 33738815155) (lf 11288263542792) (lf 33738815155) (lf 33738815155)) (node (lf 124647) (lf 9020693001832504) (lf 124647) (lf 124647)) (lf 198961))) (node (node (node (lf 18632199) (lf 218023) (lf 18632199) (lf 18632199)) (node (lf 5372024291182269986) (lf 12530050165804) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14112034373) (lf 13488094214158) (lf 14112034373) (lf 14112034373)) (lf 17349179197612)) (node (node (lf 21378702987) (lf 13770112929836) (lf 21378702987) (lf 21378702987)) (node (lf 25681548967) (lf 48797754) (lf 25681548967) (lf 25681548967)) (node (lf 30253883025) (lf 13078728570916) (lf 30253883025) (lf 30253883025)) (lf 34559349433)) (node (node (lf 55913093) (lf 7048713514014736) (lf 55913093) (lf 55913093)) (node (lf 7664848407) (lf 14526160865322) (lf 7664848407) (lf 7664848407)) (node (lf 113363) (lf 8317828309491754) (lf 113363) (lf 113363)) (lf 199555)) (node (node (lf 38662582288) (lf 14594338760728) (lf 38662582288) (lf 38662582288)) (node (lf 97855) (lf 8174474916549640) (lf 97855) (lf 97855)) (node (lf 28625477) (lf 15970863194172) (lf 28625477) (lf 28625477)) (lf 220475)))) (node (node (node (node (lf 5639) (lf 212301) (lf 5639) (lf 5639)) (node (lf 7394315783) (lf 6415396690745374) (lf 7394315783) (lf 7394315783)) (node (lf 50165431) (lf 13487288907784) (lf 50165431) (lf 50165431)) (node (lf 29150759) (lf 9023993147353156) (lf 29150759) (lf 29150759))) (node (node (lf 40178311) (lf 13420736819216) (lf 40178311) (lf 40178311)) (node (lf 14645748269) (lf 8740315924047916) (lf 14645748269) (lf 14645748269)) (node (lf 8177095005538440) (lf 11702191019028) (lf 8177095005538440) (lf 8177095005538440)) (lf 65923827)) (node (node (lf 7259959083474566) (lf 17068651507770) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 46489261) (lf 52467784) (lf 46489261) (lf 46489261)) (node (lf 6128982939130169364) (lf 11704606938150) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 17346910781)) (node (node (lf 14955031) (lf 13763242659856) (lf 14955031) (lf 14955031)) (node (lf 41907417624) (lf 31703737916) (lf 41907417624) (lf 41907417624)) (node (lf 113365) (lf 8316592164207664) (lf 113365) (lf 113365)) (lf 205077))) (node (node (node (lf 83595) (lf 212315) (lf 83595) (lf 83595)) (node (lf 48582309) (lf 24469072926) (lf 48582309) (lf 48582309)) (node (lf 34410426544) (lf 8388192490790920) (lf 34410426544) (lf 34410426544)) (lf 61198025)) (node (node (lf 73355) (lf 13423691717656) (lf 73355) (lf 73355)) (node (lf 6589011471) (lf 45652014) (lf 6589011471) (lf 6589011471)) (node (lf 14919441935) (lf 17612083853332) (lf 14919441935) (lf 14919441935)) (lf 65399509)) (node (node (lf 28089589385) (lf 54085198) (lf 28089589385) (lf 28089589385)) (node (lf 10774259677545490) (lf 33881651296) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108183) (lf 8390120662685734) (lf 108183) (lf 108183)) (lf 17419646130396)) (node (node (lf 15482395) (lf 10878098357272) (lf 15482395) (lf 15482395)) (node (lf 65372857) (lf 9776435043336) (lf 65372857) (lf 65372857)) (node (lf 54885) (lf 9020279879662642) (lf 54885) (lf 54885)) (lf 200999))) (node (node (node (lf 84613) (lf 204137) (lf 84613) (lf 84613)) (node (lf 61174449) (lf 27690310686) (lf 61174449) (lf 61174449)) (node (lf 15696546595972) (lf 7329775907523598) (lf 15696546595972) (lf 15696546595972)) (lf 62772939)) (node (node (lf 73231) (lf 13770109259806) (lf 73231) (lf 73231)) (node (lf 14910508559) (lf 28501911606) (lf 14910508559) (lf 14910508559)) (node (lf 13040393801) (lf 6274934884556836) (lf 13040393801) (lf 13040393801)) (lf 17345866345)) (node (node (lf 18969802318852) (lf 8736188997316624) (lf 18969802318852) (lf 18969802318852)) (node (lf 64320165) (lf 14523474927652) (lf 64320165) (lf 64320165)) (node (lf 56994505) (lf 15965762910250) (lf 56994505) (lf 56994505)) (lf 67500793)) (node (node (lf 5155429569463331854) (lf 23393754136) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33737762475) (lf 8314800089090056) (lf 33737762475) (lf 33737762475)) (node (lf 120515) (lf 13494536666172) (lf 120515) (lf 120515)) (lf 208177))) (node (node (node (lf 43851399) (lf 207221) (lf 43851399) (lf 43851399)) (node (lf 25144679083) (lf 12804928074796) (lf 25144679083) (lf 25144679083)) (node (lf 14114132549) (lf 16374323247118) (lf 14114132549) (lf 14114132549)) (lf 33885112492)) (node (node (lf 23526186631) (lf 15416291016748) (lf 23526186631) (lf 23526186631)) (node (lf 32128196267) (lf 8883529193680954) (lf 32128196267) (lf 32128196267)) (node (lf 28105609360) (lf 16239836559396) (lf 28105609360) (lf 28105609360)) (lf 8777846451450040)) (node (node (lf 8139287) (lf 8737563386861584) (lf 8139287) (lf 8139287)) (node (lf 25684176563) (lf 16383600024618) (lf 25684176563) (lf 25684176563)) (node (lf 108235) (lf 8319477576945706) (lf 108235) (lf 108235)) (lf 205711)) (node (node (lf 26147) (lf 17343117850648) (lf 26147) (lf 26147)) (node (lf 8470158879) (lf 6274931126460424) (lf 8470158879) (lf 8470158879)) (node (lf 26511909) (lf 17620136927292) (lf 26511909) (lf 26511909)) (lf 205117)))) (node (node (node (node (lf 34323) (lf 216399) (lf 34323) (lf 34323)) (node (lf 10351220965000198) (lf 11840976345118) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 50163359) (lf 16373517940744) (lf 50163359) (lf 50163359)) (node (lf 61197991) (lf 9023582441102416) (lf 61197991) (lf 61197991))) (node (node (lf 38081157) (lf 26222862352) (lf 38081157) (lf 38081157)) (node (lf 31856089771) (lf 33331146796) (lf 31856089771) (lf 31856089771)) (node (lf 20748875) (lf 6486038971179028) (lf 20748875) (lf 20748875)) (lf 16808995413)) (node (node (lf 6581132809) (lf 33337213048) (lf 6581132809) (lf 6581132809)) (node (lf 46489233) (lf 54041676) (lf 46489233) (lf 46489233)) (node (lf 7755433910044820) (lf 6908253855309862) (lf 7755433910044820) (lf 7755433910044820)) (lf 6849983639568037948)) (node (node (lf 14955017) (lf 27686640656) (lf 14955017) (lf 14955017)) (node (lf 65368759) (lf 32804497468) (lf 65368759) (lf 65368759)) (node (lf 48671) (lf 8387373225773104) (lf 48671) (lf 48671)) (lf 210207))) (node (node (node (lf 68101) (lf 215393) (lf 68101) (lf 68101)) (node (lf 46485129) (lf 8738527338591262) (lf 46485129) (lf 46485129)) (node (lf 104131) (lf 8390116636153864) (lf 104131) (lf 104131)) (lf 65393353)) (node (node (lf 40705675) (lf 26212341784) (lf 40705675) (lf 40705675)) (node (lf 14911036967) (lf 33331671086) (lf 14911036967) (lf 14911036967)) (node (lf 28105873039) (lf 6203878945082404) (lf 28105873039) (lf 28105873039)) (lf 126583)) (node (node (lf 54878865) (lf 17070935568468) (lf 54878865) (lf 54878865)) (node (lf 49112723) (lf 28355622920) (lf 49112723) (lf 49112723)) (node (lf 16934037458070) (lf 7330466860392490) (lf 16934037458070) (lf 16934037458070)) (lf 67497711)) (node (node (lf 79499) (lf 8736602387921944) (lf 79499) (lf 79499)) (node (lf 8471737907) (lf 8313288260590600) (lf 8471737907) (lf 8471737907)) (node (lf 58987) (lf 13493731358776) (lf 58987) (lf 58987)) (lf 208167))) (node (node (node (lf 51726981) (lf 200045) (lf 51726981) (lf 51726981)) (node (lf 15967660887204) (lf 8741138678726686) (lf 15967660887204) (lf 15967660887204)) (node (lf 54366919) (lf 11701385712654) (lf 54366919) (lf 54366919)) (lf 8812479994762410)) (node (node (lf 10611335695) (lf 41436702) (lf 10611335695) (lf 10611335695)) (node (lf 23802500751) (lf 13769713946682) (lf 23802500751) (lf 23802500751)) (node (lf 10891858449) (lf 6908253586874404) (lf 10891858449) (lf 10891858449)) (lf 6777925770117435480)) (node (node (lf 40184467) (lf 6555170228419600) (lf 40184467) (lf 40184467)) (node (lf 32797451428) (lf 14522670142502) (lf 32797451428) (lf 32797451428)) (node (lf 65389273) (lf 17615036643370) (lf 65389273) (lf 65389273)) (lf 67498689)) (node (node (lf 25543128214) (lf 24467500056) (lf 25543128214) (lf 25543128214)) (node (lf 17205419660442) (lf 7329775102217224) (lf 17205419660442) (lf 17205419660442)) (node (lf 100003) (lf 16380765699132) (lf 100003) (lf 100003)) (lf 205107))) (node (node (node (lf 6977933276680327) (lf 214393) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8245123388097674) (lf 50419756) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5911824443228325896) (lf 8177087061991438) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 12885122300288046)) (node (node (lf 27829019279) (lf 51206188) (lf 27829019279) (lf 27829019279)) (node (lf 32123997839) (lf 28504533068) (lf 32123997839) (lf 32123997839)) (node (lf 108115) (lf 8316590553594916) (lf 108115) (lf 108115)) (lf 129787)) (node (node (lf 40185491) (lf 23391656976) (lf 40185491) (lf 40185491)) (node (lf 24608853655) (lf 14524551819312) (lf 24608853655) (lf 24608853655)) (node (lf 104091) (lf 12255704933424) (lf 104091) (lf 104091)) (lf 198921)) (node (node (lf 91811) (lf 15413589088280) (lf 91811) (lf 91811)) (node (lf 25954186935) (lf 7330462296989704) (lf 25954186935) (lf 25954186935)) (node (lf 61196965) (lf 17623358165052) (lf 61196965) (lf 61196965)) (lf 205119)))) (node (node (node (node (lf 75397) (lf 212309) (lf 75397) (lf 75397)) (node (lf 45960839) (lf 8737565265909790) (lf 45960839) (lf 45960839)) (node (lf 34544647865) (lf 7331424369671176) (lf 34544647865) (lf 34544647865)) (lf 119401)) (node (node (lf 40182409) (lf 15419373043728) (lf 40182409) (lf 40182409)) (node (lf 46488229) (lf 13218612800558) (lf 46488229) (lf 46488229)) (node (lf 16108059722890) (lf 8315626333429780) (lf 16108059722890) (lf 16108059722890)) (lf 34022484723)) (node (node (lf 10884489743) (lf 52512328) (lf 10884489743) (lf 10884489743)) (node (lf 25950509713) (lf 17072526508108) (lf 25950509713) (lf 25950509713)) (node (lf 61011) (lf 8316178505166886) (lf 61011) (lf 61011)) (lf 34023009005)) (node (node (lf 24870464137) (lf 8741136799678480) (lf 24870464137) (lf 24870464137)) (node (lf 33468804761) (lf 14527776727102) (lf 33468804761) (lf 33468804761)) (node (lf 34553051857) (lf 9021516561817648) (lf 34553051857) (lf 34553051857)) (lf 205089))) (node (node (node (lf 9710085) (lf 200035) (lf 9710085) (lf 9710085)) (node (lf 61165193) (lf 14594340333598) (lf 61165193) (lf 61165193)) (node (lf 5840188786643076100) (lf 10189557213198) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 28628523)) (node (node (lf 53302923) (lf 17068642594840) (lf 53302923) (lf 53302923)) (node (lf 8468059687) (lf 8738530559816758) (lf 8468059687) (lf 8468059687)) (node (lf 14321487285390) (lf 11704338502692) (lf 14321487285390) (lf 14321487285390)) (lf 65400551)) (node (node (lf 6040083) (lf 65111672) (lf 6040083) (lf 6040083)) (node (lf 8527424342803602) (lf 16246152157192) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 31765077) (lf 9019316733239338) (lf 31765077) (lf 31765077)) (lf 64872127)) (node (node (lf 49102491) (lf 7048714587756568) (lf 49102491) (lf 49102491)) (node (lf 16524801579) (lf 7328538151626760) (lf 16524801579) (lf 16524801579)) (node (lf 124645) (lf 16379960391736) (lf 124645) (lf 124645)) (lf 204075))) (node (node (node (lf 10228231) (lf 201071) (lf 10228231) (lf 10228231)) (node (lf 15967660886152) (lf 6415536008748076) (lf 15967660886152) (lf 15967660886152)) (node (lf 54365831) (lf 8315625528123406) (lf 54365831) (lf 54365831)) (lf 12814616116631596)) (node (node (lf 4866635141830415366) (lf 17068644167710) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32124526247) (lf 50426938) (lf 32124526247) (lf 32124526247)) (node (lf 11828556983734288) (lf 9019315927932964) (lf 11828556983734288) (lf 11828556983734288)) (lf 33485083321)) (node (node (lf 78485) (lf 8736601314180112) (lf 78485) (lf 78485)) (node (lf 93751) (lf 14523744937002) (lf 93751) (lf 93751)) (node (lf 65385113) (lf 8176266186360874) (lf 65385113) (lf 65385113)) (lf 34560393921)) (node (node (lf 8139281) (lf 25004373016) (lf 8139281) (lf 8139281)) (node (lf 21732013667372) (lf 11700580406280) (lf 21732013667372) (lf 21732013667372)) (node (lf 30724709) (lf 16244131530812) (lf 30724709) (lf 30724709)) (lf 201017))) (node (node (node (lf 4758336132710927364) (lf 199555) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 6588487205) (lf 15416273442860) (lf 6588487205) (lf 6588487205)) (node (lf 31327621829) (lf 8390117441460238) (lf 31327621829) (lf 31327621829)) (lf 62772943)) (node (node (lf 23529856647) (lf 15419380908078) (lf 23529856647) (lf 23529856647)) (node (lf 8386960790473870) (lf 54100046) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 124627) (lf 8177090014781476) (lf 124627) (lf 124627)) (lf 128755)) (node (node (lf 41758355) (lf 7894100523119632) (lf 41758355) (lf 41758355)) (node (lf 8668436978558102) (lf 16383601597488) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 25475661) (lf 13080339183664) (lf 25475661) (lf 25475661)) (lf 206089)) (node (node (lf 10280714512909316) (lf 28494047256) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954184879) (lf 12250336224264) (lf 25954184879) (lf 25954184879)) (node (lf 64342725) (lf 16799526607932) (lf 64342725) (lf 64342725)) (lf 200005))))) (node (node (node (node (node (lf 5637) (lf 206151) (lf 5637) (lf 5637)) (node (lf 84613) (lf 33325903896) (lf 84613) (lf 84613)) (node (lf 50691743) (lf 8597649457442824) (lf 50691743) (lf 50691743)) (node (lf 31248999) (lf 8317831799152708) (lf 31248999) (lf 31248999))) (node (node (lf 20573393543) (lf 219517) (lf 20573393543) (lf 20573393543)) (node (lf 14645746219) (lf 27693980716) (lf 14645746219) (lf 14645746219)) (node (lf 31327621769) (lf 11427313110036) (lf 31327621769) (lf 31327621769)) (lf 16455422287022)) (node (node (lf 7258857692533894) (lf 51211318) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20897309677584) (lf 17347423303776) (lf 20897309677584) (lf 20897309677584)) (node (lf 6128983214411523140) (lf 8390120394250276) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 129661)) (node (node (lf 6414433838244998) (lf 50405392) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 41890901016) (lf 28371355708) (lf 41890901016) (lf 41890901016)) (node (lf 66437853) (lf 16378886649904) (lf 66437853) (lf 66437853)) (lf 206095))) (node (node (node (lf 83591) (lf 213335) (lf 83591) (lf 83591)) (node (lf 31050256007) (lf 8737702704864286) (lf 31050256007) (lf 31050256007)) (node (lf 34410429624) (lf 8387367857063944) (lf 34410429624) (lf 34410429624)) (lf 24755145328712)) (node (node (lf 71179) (lf 13421544225816) (lf 71179) (lf 71179)) (node (lf 89647) (lf 17343123617838) (lf 89647) (lf 89647)) (node (lf 11688645606021706) (lf 15962810120212) (lf 11688645606021706) (lf 11688645606021706)) (lf 34022484693)) (node (node (lf 38084233) (lf 30115938380) (lf 38084233) (lf 38084233)) (node (lf 10770410849977362) (lf 30120394836) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 111255) (lf 16240104994854) (lf 111255) (lf 111255)) (lf 17626208790764)) (node (node (lf 7612489329617032) (lf 6555171302161432) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 127673) (lf 16799283079276) (lf 127673) (lf 127673)) (node (lf 34418833616) (lf 9023440707180592) (lf 34418833616) (lf 34418833616)) (lf 207141))) (node (node (node (lf 43324037) (lf 199017) (lf 43324037) (lf 43324037)) (node (lf 61174437) (lf 26885001246) (lf 61174437) (lf 61174437)) (node (lf 14595424355460) (lf 8174063404992526) (lf 14595424355460) (lf 14595424355460)) (lf 62248651)) (node (node (lf 88721) (lf 13424767036446) (lf 88721) (lf 88721)) (node (lf 14910510607) (lf 15417615620150) (lf 14910510607) (lf 14910510607)) (node (lf 10892384841) (lf 8315216164049956) (lf 10892384841) (lf 10892384841)) (lf 64868023)) (node (node (lf 47003283) (lf 6554757911556112) (lf 47003283) (lf 47003283)) (node (lf 64317093) (lf 28358768660) (lf 64317093) (lf 64317093)) (node (lf 23368217) (lf 13079533877290) (lf 23368217) (lf 23368217)) (lf 33619041470)) (node (node (lf 57750676) (lf 8737564460603416) (lf 57750676) (lf 57750676)) (node (lf 25684694683) (lf 6907425195051016) (lf 25684694683) (lf 25684694683)) (node (lf 118467) (lf 8319479455993912) (lf 118467) (lf 118467)) (lf 201009))) (node (node (node (lf 37556871) (lf 199029) (lf 37556871) (lf 37556871)) (node (lf 5372023466279846922) (lf 7893829403307052) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 9816541705) (lf 14312731080718) (lf 9816541705) (lf 9816541705)) (lf 31871060140)) (node (node (lf 23526186635) (lf 26217584684) (lf 23526186635) (lf 23526186635)) (node (lf 23533014671) (lf 30113579066) (lf 23533014671) (lf 23533014671)) (node (lf 30253879953) (lf 13491047004196) (lf 30253879953) (lf 30253879953)) (lf 9024343486091480)) (node (node (lf 109205) (lf 11839097296912) (lf 109205) (lf 109205)) (node (lf 8470160935) (lf 14527771484202) (lf 8470160935) (lf 8470160935)) (node (lf 113355) (lf 8388197054193706) (lf 113355) (lf 113355)) (lf 201607)) (node (node (lf 18979) (lf 15418972487704) (lf 18979) (lf 18979)) (node (lf 8471211567) (lf 8315212405953544) (lf 8471211567) (lf 8471211567)) (node (lf 28625445) (lf 16245742149692) (lf 28625445) (lf 28625445)) (lf 198973)))) (node (node (node (node (lf 9735) (lf 215373) (lf 9735) (lf 9735)) (node (lf 13838868007) (lf 6556134180149278) (lf 13838868007) (lf 13838868007)) (node (lf 25684696735) (lf 14311925774344) (lf 25684696735) (lf 25684696735)) (node (lf 62771943) (lf 8319482677219408) (lf 62771943) (lf 62771943))) (node (node (lf 27017941639) (lf 13421542128656) (lf 27017941639) (lf 27017941639)) (node (lf 14645746213) (lf 30109909036) (lf 14645746213) (lf 14645746213)) (node (lf 8177644761352328) (lf 7330051590738964) (lf 8177644761352328) (lf 8177644761352328)) (lf 64349875)) (node (node (lf 7259959083209862) (lf 30115987552) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25950510765) (lf 27701320776) (lf 25950510765) (lf 25950510765)) (node (lf 32940337861) (lf 7330054006658086) (lf 32940337861) (lf 32940337861)) (lf 16807942717)) (node (node (lf 6564361) (lf 26881331216) (lf 6564361) (lf 6564361)) (node (lf 50688695) (lf 31730751548) (lf 50688695) (lf 50688695)) (node (lf 129757) (lf 7331842055243824) (lf 129757) (lf 129757)) (lf 206101))) (node (node (node (lf 99979) (lf 207763) (lf 99979) (lf 99979)) (node (lf 43862665) (lf 13219145479198) (lf 43862665) (lf 43862665)) (node (lf 35395) (lf 8599298724896776) (lf 35395) (lf 35395)) (lf 33481411273)) (node (node (lf 79499) (lf 13425302336536) (lf 79499) (lf 79499)) (node (lf 14911036971) (lf 27694505006) (lf 14911036971) (lf 14911036971)) (node (lf 6020685853485730830) (lf 8317000722974740) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 66448101)) (node (node (lf 28097979023) (lf 54101582) (lf 28097979023) (lf 28097979023)) (node (lf 5516420955310408722) (lf 33887942776) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 126663) (lf 6486041923969066) (lf 126663) (lf 126663)) (lf 17626207213788)) (node (node (lf 15480339) (lf 7469964983286808) (lf 15480339) (lf 15480339)) (node (lf 33470902937) (lf 6694807132445704) (lf 33470902937) (lf 33470902937)) (node (lf 58981) (lf 8317829383233586) (lf 58981) (lf 58981)) (lf 202023))) (node (node (node (lf 100997) (lf 207209) (lf 100997) (lf 100997)) (node (lf 61170313) (lf 8739901728136222) (lf 61170313) (lf 61170313)) (node (lf 101959) (lf 8314938333350926) (lf 101959) (lf 101959)) (lf 62772907)) (node (node (lf 4165213707) (lf 26213914654) (lf 4165213707) (lf 4165213707)) (node (lf 14914706959) (lf 30112530486) (lf 14914706959) (lf 14914706959)) (node (lf 10892382737) (lf 6486041118662692) (lf 10892382737) (lf 10892382737)) (lf 17345866297)) (node (node (lf 9716662359303172) (lf 8876926486720528) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 64320149) (lf 28362962980) (lf 64320149) (lf 64320149)) (node (lf 65385173) (lf 16240641865770) (lf 65385173) (lf 65385173)) (lf 67500769)) (node (node (lf 25677346447) (lf 8878439388961816) (lf 25677346447) (lf 25677346447)) (node (lf 13081846043802) (lf 5992768952880136) (lf 13081846043802) (lf 13081846043802)) (node (lf 120483) (lf 14319173532732) (lf 120483) (lf 120483)) (lf 197939))) (node (node (node (lf 52240007) (lf 203659) (lf 52240007) (lf 52240007)) (node (lf 31590276779) (lf 7894104281216044) (lf 31590276779) (lf 31590276779)) (node (lf 10890807817) (lf 16786641680398) (lf 10890807817) (lf 10890807817)) (lf 122479)) (node (node (lf 27821153927) (lf 15419380383788) (lf 27821153927) (lf 27821153927)) (node (lf 32123999887) (lf 15420056715336) (lf 32123999887) (lf 32123999887)) (node (lf 30119664784) (lf 16377276037156) (lf 30119664784) (lf 30119664784)) (lf 9024343482937528)) (node (node (lf 6565383) (lf 8878300876265488) (lf 6565383) (lf 6565383)) (node (lf 24878343847) (lf 16795916888106) (lf 24878343847) (lf 24878343847)) (node (lf 128723) (lf 8390121199556650) (lf 128723) (lf 128723)) (lf 207763)) (node (node (lf 84643) (lf 26883428376) (lf 84643) (lf 84643)) (node (lf 11192967450090526) (lf 6486037360566280) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 62247653) (lf 16248963387452) (lf 62247653) (lf 62247653)) (lf 197951)))) (node (node (node (node (lf 4650039322884967428) (lf 203089) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10351222038742022) (lf 7470927861274654) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50159263) (lf 16785836374024) (lf 50159263) (lf 50159263)) (node (lf 62770855) (lf 9023998516062316) (lf 62770855) (lf 62770855))) (node (node (lf 40178309) (lf 13770105589776) (lf 40178309) (lf 40178309)) (node (lf 45438629) (lf 33868019756) (lf 45438629) (lf 45438629)) (node (lf 20223499) (lf 12114507882516) (lf 20223499) (lf 20223499)) (lf 13097123769017444)) (node (node (lf 10876100105) (lf 33873282684) (lf 10876100105) (lf 10876100105)) (node (lf 25950510737) (lf 15421642156108) (lf 25950510737) (lf 25950510737)) (node (lf 8600134121530516) (lf 8315628749348902) (lf 8600134121530516) (lf 8600134121530516)) (lf 6849983638762731580)) (node (node (lf 23360025) (lf 8739899849088016) (lf 23360025) (lf 23360025)) (node (lf 25952611993) (lf 34393335356) (lf 25952611993) (lf 25952611993)) (node (lf 115297) (lf 8177091625394224) (lf 115297) (lf 115297)) (lf 213279))) (node (node (node (lf 5509637) (lf 218465) (lf 5509637) (lf 5509637)) (node (lf 61170343) (lf 13769706606622) (lf 61170343) (lf 61170343)) (node (lf 100933) (lf 8601222870259720) (lf 100933) (lf 100933)) (lf 17073763371208)) (node (node (lf 44899979) (lf 15419375140888) (lf 44899979) (lf 44899979)) (node (lf 8468585999) (lf 33868544046) (lf 8468585999) (lf 8468585999)) (node (lf 32132931215) (lf 11429460593700) (lf 32132931215) (lf 32132931215)) (lf 31780407)) (node (node (lf 28097979017) (lf 58803808) (lf 28097979017) (lf 28097979017)) (node (lf 63796915) (lf 14311926571016) (lf 63796915) (lf 63796915)) (node (lf 111193) (lf 8174891796815914) (lf 111193) (lf 111193)) (lf 67493567)) (node (node (lf 95899) (lf 8877339877325848) (lf 95899) (lf 95899)) (node (lf 8471737899) (lf 5991532002289672) (lf 8471737899) (lf 8471737899)) (node (lf 6381115388755739682) (lf 14318368225336) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197931))) (node (node (node (lf 69127) (lf 203117) (lf 69127) (lf 69127)) (node (lf 15966584522888) (lf 8881876168130590) (lf 15966584522888) (lf 15966584522888)) (node (lf 60658375) (lf 7330050785432590) (lf 60658375) (lf 60658375)) (lf 121453)) (node (node (lf 10615529999) (lf 42810398) (lf 10615529999) (lf 10615529999)) (node (lf 32124526251) (lf 25818601530) (lf 32124526251) (lf 32124526251)) (node (lf 13040392721) (lf 7330466055086116) (lf 13040392721) (lf 13040392721)) (lf 6777925770117427256)) (node (node (lf 76435) (lf 13215383698448) (lf 76435) (lf 76435)) (node (lf 32797451412) (lf 14523475451942) (lf 32797451412) (lf 32797451412)) (node (lf 59093657) (lf 8316591358901290) (lf 59093657) (lf 59093657)) (lf 67486401)) (node (node (lf 25543128206) (lf 13219143906328) (lf 25543128206) (lf 25543128206)) (node (lf 17205014647962) (lf 8314937528044552) (lf 17205014647962) (lf 17205014647962)) (node (lf 8530729332999330) (lf 16793084132412) (lf 8530729332999330) (lf 8530729332999330)) (lf 210231))) (node (node (node (lf 70153) (lf 215971) (lf 70153) (lf 70153)) (node (lf 8245948021818506) (lf 13767000756268) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31325523653) (lf 8317824551395342) (lf 31325523653) (lf 31325523653)) (lf 25166254480430)) (node (node (lf 23529856651) (lf 17068647837740) (lf 23529856651) (lf 23529856651)) (node (lf 32128196239) (lf 30115151948) (lf 32128196239) (lf 32128196239)) (node (lf 43603) (lf 7331840444631076) (lf 43603) (lf 43603)) (lf 66451187)) (node (node (lf 41759383) (lf 8737700825816080) (lf 41759383) (lf 41759383)) (node (lf 25683644055) (lf 28366108720) (lf 25683644055) (lf 25683644055)) (node (lf 128667) (lf 8175030041076784) (lf 128667) (lf 128667)) (lf 200969)) (node (node (lf 84517) (lf 39884824) (lf 84517) (lf 84517)) (node (lf 25954186927) (lf 8174887233413128) (lf 25954186927) (lf 25954186927)) (node (lf 64346853) (lf 16386939738172) (lf 64346853) (lf 64346853)) (lf 209815)))) (node (node (node (node (lf 83589) (lf 217429) (lf 83589) (lf 83589)) (node (lf 60645031) (lf 8878302755313694) (lf 60645031) (lf 60645031)) (node (lf 34544647857) (lf 8175849306094600) (lf 34544647857) (lf 34544647857)) (lf 24755145329764)) (node (node (lf 27017945737) (lf 42803216) (lf 27017945737) (lf 27017945737)) (node (lf 31856089765) (lf 13219149673518) (lf 31856089765) (lf 31856089765)) (node (lf 14649955909) (lf 12664263700500) (lf 14649955909) (lf 14649955909)) (lf 65399539)) (node (node (lf 12853769) (lf 52528712) (lf 12853769) (lf 12853769)) (node (lf 50684561) (lf 65073228) (lf 50684561) (lf 50684561)) (node (lf 6165082517612825622) (lf 13078997006374) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34560404205)) (node (node (lf 29173822089) (lf 8881874289082384) (lf 29173822089) (lf 29173822089)) (node (lf 99001) (lf 16246167885892) (lf 99001) (lf 99001)) (node (lf 34553049809) (lf 8319478382252080) (lf 34553049809) (lf 34553049809)) (lf 198949))) (node (node (node (lf 18098693) (lf 202083) (lf 18098693) (lf 18098693)) (node (lf 48587429) (lf 15418974060574) (lf 48587429) (lf 48587429)) (node (lf 5840189336398889988) (lf 5992632319232014) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 29152811)) (node (node (lf 74379) (lf 17343520503832) (lf 74379) (lf 74379)) (node (lf 6319525391) (lf 8879268049220662) (lf 6319525391) (lf 6319525391)) (node (lf 16383207117966) (lf 6696735035905060) (lf 16383207117966) (lf 16383207117966)) (lf 65400503)) (node (node (lf 13380115) (lf 66143868) (lf 13380115) (lf 13380115)) (node (lf 48588453) (lf 14522663851022) (lf 48588453) (lf 48588453)) (node (lf 25473609) (lf 12667216490538) (lf 25473609) (lf 25473609)) (lf 34425400558)) (node (node (lf 49100435) (lf 11840171038744) (lf 49100435) (lf 49100435)) (node (lf 8471209515) (lf 8313700577454088) (lf 8471209515) (lf 8471209515)) (node (lf 117443) (lf 17616915691576) (lf 117443) (lf 117443)) (lf 207147))) (node (node (node (lf 18616839) (lf 203119) (lf 18616839) (lf 18616839)) (node (lf 7931189803) (lf 13217538530348) (lf 7931189803) (lf 7931189803)) (node (lf 60657287) (lf 12663458394126) (lf 60657287) (lf 60657287)) (lf 34019333805)) (node (node (lf 4866635143709728266) (lf 17339227109406) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25682075279) (lf 17068248854586) (lf 25682075279) (lf 25682075279)) (node (lf 11828556983210000) (lf 7330603494040612) (lf 11828556983210000) (lf 11828556983210000)) (lf 34559355625)) (node (node (lf 55915157) (lf 8877338803584016) (lf 55915157) (lf 55915157)) (node (lf 8470687283) (lf 14524550246442) (lf 8470687283) (lf 8470687283)) (node (lf 48733) (lf 8317003675764778) (lf 48733) (lf 48733)) (lf 34559345345)) (node (node (lf 25443865) (lf 8738526533284888) (lf 25443865) (lf 25443865)) (node (lf 42445339194) (lf 6696731277808648) (lf 42445339194) (lf 42445339194)) (node (lf 27576901) (lf 16381571008572) (lf 27576901) (lf 27576901)) (lf 205113))) (node (node (node (lf 9293624183622660) (lf 201607) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8200149547) (lf 45127724) (lf 8200149547) (lf 8200149547)) (node (lf 28104297097) (lf 5992633124538388) (lf 28104297097) (lf 28104297097)) (lf 62772911)) (node (node (lf 27824823943) (lf 51207214) (lf 27824823943) (lf 27824823943)) (node (lf 90673) (lf 55672916) (lf 90673) (lf 90673)) (node (lf 108179) (lf 8317827504185380) (lf 108179) (lf 108179)) (lf 128747)) (node (node (lf 48049811) (lf 25002275856) (lf 48049811) (lf 48049811)) (node (lf 8668024526163094) (lf 28366633010) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 24422989) (lf 13492657616944) (lf 24422989) (lf 24422989)) (lf 208137)) (node (node (lf 20079518696452) (lf 8881050729097240) (lf 20079518696452) (lf 20079518696452)) (node (lf 25954184863) (lf 7330599735944200) (lf 25954184863) (lf 25954184863)) (node (lf 64342693) (lf 17624163474492) (lf 64342693) (lf 64342693)) (lf 202053))))) (node (node (node (node (node (lf 9733) (lf 214345) (lf 9733) (lf 9733)) (node (lf 117413) (lf 33862776856) (lf 117413) (lf 117413)) (node (lf 25684700847) (lf 9019861925654536) (lf 25684700847) (lf 25684700847)) (node (lf 27577927) (lf 8319481066606660) (lf 27577927) (lf 27577927))) (node (node (lf 38081159) (lf 221565) (lf 38081159) (lf 38081159)) (node (lf 8200149541) (lf 7895890987624492) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701663940) (lf 6204151675507732) (lf 8177645701663940) (lf 8177645701663940)) (lf 124531)) (node (node (lf 7259957204161670) (lf 25818646074) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 40815057936) (lf 65110136) (lf 40815057936) (lf 40815057936)) (node (lf 6128138514200037396) (lf 9023439096567844) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17346914925)) (node (node (lf 78361) (lf 17068237844496) (lf 78361) (lf 78361)) (node (lf 41907417654) (lf 28374507580) (lf 41907417654) (lf 41907417654)) (node (lf 115421) (lf 16791205083184) (lf 115421) (lf 115421)) (lf 198933))) (node (node (node (lf 99975) (lf 214359) (lf 99975) (lf 99975)) (node (lf 8104935922943110) (lf 13218608606238) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410429616) (lf 8177086256685064) (lf 34410429616) (lf 34410429616)) (lf 33481412297)) (node (node (lf 11279883) (lf 11841667356696) (lf 11279883) (lf 11279883)) (node (lf 6589011495) (lf 26889195566) (lf 6589011495) (lf 6589011495)) (node (lf 11688645606021700) (lf 16237689075732) (lf 11688645606021700) (lf 11688645606021700)) (lf 66450165)) (node (node (lf 46473871) (lf 99916) (lf 46473871) (lf 46473871)) (node (lf 10774259678340642) (lf 33878505556) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108231) (lf 16377544472614) (lf 108231) (lf 108231)) (lf 17626208790748)) (node (node (lf 14868143221896) (lf 13215385795608) (lf 14868143221896) (lf 14868143221896)) (node (lf 65368729) (lf 17623916806252) (lf 65368729) (lf 65368729)) (node (lf 34418831568) (lf 9019867562799154) (lf 34418831568) (lf 34418831568)) (lf 208165))) (node (node (node (lf 51712645) (lf 201065) (lf 51712645) (lf 51712645)) (node (lf 61164169) (lf 14589757528094) (lf 61164169) (lf 61164169)) (node (lf 15694935983236) (lf 8314800894396430) (lf 15694935983236) (lf 15694935983236)) (lf 62248619)) (node (node (lf 88709) (lf 13425303909406) (lf 88709) (lf 88709)) (node (lf 8468057615) (lf 47749174) (lf 8468057615) (lf 8468057615)) (node (lf 13040393805) (lf 8385584908751908) (lf 13040393805) (lf 13040393805)) (lf 127609)) (node (node (lf 7400970914441363) (lf 13214578389008) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64317077) (lf 16246155302932) (lf 64317077) (lf 64317077)) (node (lf 31765017) (lf 13491852310570) (lf 31765017) (lf 31765017)) (lf 131713)) (node (node (lf 81439) (lf 8878301950007320) (lf 81439) (lf 81439)) (node (lf 33738815147) (lf 7329637663262728) (lf 33738815147) (lf 33738815147)) (node (lf 118435) (lf 9023441780922424) (lf 118435) (lf 118435)) (lf 203057))) (node (node (node (lf 43848327) (lf 200053) (lf 43848327) (lf 43848327)) (node (lf 5372024290913567754) (lf 24472742956) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14114132551) (lf 15962004813838) (lf 14114132551) (lf 14114132551)) (lf 33885115564)) (node (node (lf 27821153931) (lf 14591657289772) (lf 27821153931) (lf 27821153931)) (node (lf 32123999911) (lf 33334816826) (lf 32123999911) (lf 32123999911)) (node (lf 30119664840) (lf 14315683870756) (lf 30119664840) (lf 30119664840)) (lf 9024343486091448)) (node (node (lf 55913093) (lf 7893138450438160) (lf 55913093) (lf 55913093)) (node (lf 5588619561984091158) (lf 15971283161130) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 128733) (lf 8599303288299562) (lf 128733) (lf 128733)) (lf 203659)) (node (node (lf 20003) (lf 50409496) (lf 20003) (lf 20003)) (node (lf 8471211551) (lf 8596687384761352) (lf 8471211551) (lf 8471211551)) (node (lf 30722629) (lf 16383181627452) (lf 30722629) (lf 30722629)) (lf 199997)))) (node (node (node (node (lf 34311) (lf 216397) (lf 34311) (lf 34311)) (node (lf 10347922430116870) (lf 13217266423838) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 50165423) (lf 15961199507464) (lf 50165423) (lf 50165423)) (node (lf 64869095) (lf 8601232533936208) (lf 64869095) (lf 64869095))) (node (node (lf 52761223) (lf 13423421184016) (lf 52761223) (lf 52761223)) (node (lf 10562741395806762) (lf 8741140557774892) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 8177645701663880) (lf 8315214016566292) (lf 8177645701663880) (lf 8177645701663880)) (lf 8813030826419378)) (node (node (lf 74257) (lf 98467) (lf 74257) (lf 74257)) (node (lf 23802501777) (lf 30117249096) (lf 23802501777) (lf 23802501777)) (node (lf 32939281045) (lf 8315216432485414) (lf 32939281045) (lf 32939281045)) (lf 6849983639570143324)) (node (node (lf 14955029) (lf 15412515346448) (lf 14955029) (lf 14955029)) (node (lf 94903) (lf 31703744060) (lf 94903) (lf 94903)) (node (lf 49759) (lf 8176266991667248) (lf 49759) (lf 49759)) (lf 211225))) (node (node (node (lf 99987) (lf 211297) (lf 99987) (lf 99987)) (node (lf 61165221) (lf 7894102402167838) (lf 61165221) (lf 61165221)) (node (lf 101059) (lf 9021511193108488) (lf 101059) (lf 101059)) (lf 65393381)) (node (node (lf 87691) (lf 26222866456) (lf 87691) (lf 87691)) (node (lf 8468586023) (lf 8739903875619886) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853350202382) (lf 8317825356701716) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 66448085)) (node (node (lf 46473865) (lf 55658068) (lf 46473865) (lf 46473865)) (node (lf 49114803) (lf 28364553770) (lf 49114803) (lf 49114803)) (node (lf 102039) (lf 12117460672554) (lf 102039) (lf 102039)) (lf 67499759)) (node (node (lf 81563) (lf 7892177451498520) (lf 81563) (lf 81563)) (node (lf 65368729) (lf 6905913366551560) (lf 65368729) (lf 65368729)) (node (lf 54887) (lf 9021516830253106) (lf 54887) (lf 54887)) (lf 204071))) (node (node (node (lf 43330181) (lf 209257) (lf 43330181) (lf 43330181)) (node (lf 61174409) (lf 28495620126) (lf 61174409) (lf 61174409)) (node (lf 20746823) (lf 6204150870201358) (lf 20746823) (lf 20746823)) (lf 65918635)) (node (node (lf 4165213703) (lf 15415081746462) (lf 4165213703) (lf 4165213703)) (node (lf 23802500775) (lf 33333768246) (lf 23802500775) (lf 23802500775)) (node (lf 13040393745) (lf 12116655366180) (lf 13040393745) (lf 13040393745)) (lf 16271069753)) (node (node (lf 18977855382532) (lf 6062589015505936) (lf 18977855382532) (lf 18977855382532)) (node (lf 64309909) (lf 14527769911332) (lf 64309909) (lf 64309909)) (node (lf 56994457) (lf 16378081343530) (lf 56994457) (lf 56994457)) (lf 67500737)) (node (node (lf 25677344399) (lf 13218607033368) (lf 25677344399) (lf 25677344399)) (node (lf 17205419664554) (lf 6203875186985992) (lf 17205419664554) (lf 17205419664554)) (node (lf 124611) (lf 15968447265852) (lf 124611) (lf 124611)) (lf 199987))) (node (node (node (lf 43855495) (lf 211321) (lf 43855495) (lf 43855495)) (node (lf 6556273527833738) (lf 25009615916) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 17611278546958) (lf 14112033289) (lf 14112033289)) (lf 25166254492750)) (node (node (lf 23529857679) (lf 45172268) (lf 23529857679) (lf 23529857679)) (node (lf 25681546895) (lf 52527176) (lf 25681546895) (lf 25681546895)) (node (lf 15421268398224) (lf 16789594470436) (lf 15421268398224) (lf 15421268398224)) (lf 9024343214502072)) (node (node (lf 14430743) (lf 13217531190288) (lf 14430743) (lf 14430743)) (node (lf 25684176551) (lf 17620550615082) (lf 25684176551) (lf 25684176551)) (node (lf 108187) (lf 8601227433662506) (lf 108187) (lf 108187)) (lf 209815)) (node (node (lf 85667) (lf 8739488605966360) (lf 85667) (lf 85667)) (node (lf 21861264546846) (lf 12112897269768) (lf 21861264546846) (lf 21861264546846)) (node (lf 64344805) (lf 16386402865212) (lf 64344805) (lf 64344805)) (lf 201023)))) (node (node (node (node (lf 69253) (lf 206161) (lf 69253) (lf 69253)) (node (lf 5299825684776764422) (lf 7893140329486366) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 6768549873409182) (lf 17610473240584) (lf 6768549873409182) (lf 6768549873409182)) (lf 64868007)) (node (node (lf 27017941637) (lf 26210244624) (lf 27017941637) (lf 27017941637)) (node (lf 31855040165) (lf 8883527314632748) (lf 31855040165) (lf 31855040165)) (node (lf 61710027) (lf 7330463907602452) (lf 61710027) (lf 61710027)) (lf 13097123365570644)) (node (node (lf 12853775) (lf 33874083964) (lf 12853775) (lf 12853775)) (node (lf 50684589) (lf 17070915889228) (lf 50684589) (lf 50684589)) (node (lf 8600133718083732) (lf 12254362756134) (lf 8600133718083732) (lf 8600133718083732)) (lf 34560407285)) (node (node (lf 5047131659050690568) (lf 28491950096) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33470902967) (lf 34415116348) (lf 33470902967) (lf 33470902967)) (node (lf 33866321) (lf 8317829114798128) (lf 33866321) (lf 33866321)) (lf 217375))) (node (node (node (lf 9703941) (lf 220075) (lf 9703941) (lf 9703941)) (node (lf 48582281) (lf 25811261470) (lf 48582281) (lf 48582281)) (node (lf 11428729413) (lf 9023435338471432) (lf 11428729413) (lf 11428729413)) (lf 120427)) (node (node (lf 53288587) (lf 42807320) (lf 53288587) (lf 53288587)) (node (lf 14914708015) (lf 13219151770678) (lf 14914708015) (lf 14914708015)) (node (lf 32132404879) (lf 6204153822991396) (lf 32132404879) (lf 32132404879)) (lf 65400563)) (node (node (lf 14317311564936) (lf 58820192) (lf 14317311564936) (lf 14317311564936)) (node (lf 63792787) (lf 14527762571272) (lf 63792787) (lf 63792787)) (node (lf 25473621) (lf 8315629286219818) (lf 25473621) (lf 25473621)) (lf 65924799)) (node (node (lf 41760403) (lf 6133920906631192) (lf 41760403) (lf 41760403)) (node (lf 8202774059) (lf 6202638236395528) (lf 8202774059) (lf 8202774059)) (node (lf 118501) (lf 15967641958456) (lf 118501) (lf 118501)) (lf 199979))) (node (node (node (lf 3936775) (lf 209261) (lf 3936775) (lf 3936775)) (node (lf 15967658264712) (lf 33327476766) (lf 15967658264712) (lf 15967658264712)) (node (lf 52792967) (lf 8315213211259918) (lf 52792967) (lf 52792967)) (lf 16805829165)) (node (node (lf 10615537167) (lf 41453086) (lf 10615537167) (lf 10615537167)) (node (lf 25682075303) (lf 14594347673658) (lf 25682075303) (lf 25682075303)) (node (lf 13040390673) (lf 8174890991509540) (lf 13040390673) (lf 13040390673)) (lf 6777679273082794040)) (node (node (lf 55913107) (lf 7892176377756688) (lf 55913107) (lf 55913107)) (node (lf 32795871380) (lf 28363487270) (lf 32795871380) (lf 32795871380)) (node (lf 65385161) (lf 9020278805920810) (lf 65385161) (lf 65385161)) (lf 34560406241)) (node (node (lf 25543126158) (lf 7049676660438040) (lf 25543126158) (lf 25543126158)) (node (lf 16793237037) (lf 6204150064894984) (lf 16793237037) (lf 16793237037)) (node (lf 117349) (lf 14319978842172) (lf 117349) (lf 117349)) (lf 213303))) (node (node (node (lf 9804456457) (lf 219513) (lf 9804456457) (lf 9804456457)) (node (lf 8245948290253962) (lf 26888671276) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31327621831) (lf 8388193296097294) (lf 31327621831) (lf 31327621831)) (lf 25166253431854)) (node (node (lf 27824823947) (lf 17340436379692) (lf 27824823947) (lf 27824823947)) (node (lf 6697148857535630) (lf 98380) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 109267) (lf 8176265381054500) (lf 109267) (lf 109267)) (lf 66451179)) (node (node (lf 40185479) (lf 8878438315219984) (lf 40185479) (lf 40185479)) (node (lf 6697699689188502) (lf 14527773057072) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 17209452237978) (lf 12668021796912) (lf 17209452237978) (lf 17209452237978)) (lf 201993)) (node (node (lf 20072002503684) (lf 27688737816) (lf 20072002503684) (lf 20072002503684)) (node (lf 25954186911) (lf 8315624722817032) (lf 25954186911) (lf 25954186911)) (node (lf 62245573) (lf 16799258171452) (lf 62245573) (lf 62245573)) (lf 222127)))) (node (node (node (node (lf 99973) (lf 218453) (lf 99973) (lf 99973)) (node (lf 48057991) (lf 13217534860318) (lf 48057991) (lf 48057991)) (node (lf 34544644785) (lf 8316586795498504) (lf 34544644785) (lf 34544644785)) (lf 24753131276360)) (node (node (lf 52765321) (lf 51191824) (lf 52765321) (lf 52765321)) (node (lf 62218925) (lf 25010140206) (lf 62218925) (lf 62218925)) (node (lf 14651005509) (lf 8316176089247764) (lf 14651005509) (lf 14651005509)) (lf 34021435093)) (node (node (lf 21242377) (lf 17069324955720) (lf 21242377) (lf 21242377)) (node (lf 13217941772432) (lf 28508203086) (lf 13217941772432) (lf 13217941772432)) (node (lf 111315) (lf 13491315439654) (lf 111315) (lf 111315)) (lf 34560404189)) (node (node (lf 12664958429320) (lf 33323806736) (lf 12664958429320) (lf 12664958429320)) (node (lf 50688665) (lf 16246171031632) (lf 50688665) (lf 50688665)) (node (lf 17622442815696) (lf 8600953361059888) (lf 17622442815696) (lf 17622442815696)) (lf 199973))) (node (node (node (lf 18106885) (lf 204131) (lf 18106885) (lf 18106885)) (node (lf 46484105) (lf 50412574) (lf 46484105) (lf 46484105)) (node (lf 5840189336935760900) (lf 6203738553337870) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 28087851)) (node (node (lf 88715) (lf 11841668929566) (lf 88715) (lf 88715)) (node (lf 14910510631) (lf 50424886) (lf 14910510631) (lf 14910510631)) (node (lf 16383207115918) (lf 6907841270010916) (lf 16383207115918) (lf 16383207115918)) (lf 126707)) (node (node (lf 39660179) (lf 66160252) (lf 39660179) (lf 39660179)) (node (lf 48588437) (lf 14523469160462) (lf 48588437) (lf 48588437)) (node (lf 31769177) (lf 6697697913892906) (lf 31769177) (lf 31769177)) (lf 34425400510)) (node (node (lf 49100427) (lf 7470927055968280) (lf 49100427) (lf 49100427)) (node (lf 5660817894048289818) (lf 5992631513925640) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 117411) (lf 8316593237949496) (lf 117411) (lf 117411)) (lf 208171))) (node (node (node (lf 10231303) (lf 205711) (lf 10231303) (lf 10231303)) (node (lf 14376787499) (lf 7893279647489068) (lf 14376787499) (lf 14376787499)) (node (lf 8106588688450694) (lf 8316175283941390) (lf 8106588688450694) (lf 8106588688450694)) (lf 34019330733)) (node (node (lf 4866635143709728262) (lf 17343522076702) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32128197295) (lf 17343126763578) (lf 32128197295) (lf 32128197295)) (node (lf 30253883081) (lf 12666411184164) (lf 30253883081) (lf 30253883081)) (lf 33484559065)) (node (node (lf 40184453) (lf 6133919832889360) (lf 40184453) (lf 40184453)) (node (lf 7664854567) (lf 28364535850) (lf 7664854567) (lf 7664854567)) (node (lf 63051) (lf 9020691122784298) (lf 63051) (lf 63051)) (lf 17694793515200)) (node (node (lf 25443857) (lf 25809688600) (lf 25443857) (lf 25443857)) (node (lf 21732013667372) (lf 6907837511914504) (lf 21732013667372) (lf 21732013667372)) (node (lf 27576869) (lf 16793889441852) (lf 27576869) (lf 27576869)) (lf 212283))) (node (node (node (lf 9293625257364484) (lf 211325) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14642600491) (lf 17065547175980) (lf 14642600491) (lf 14642600491)) (node (lf 31329718981) (lf 6203739358644244) (lf 31329718981) (lf 31329718981)) (lf 62770895)) (node (node (lf 27829018247) (lf 26222881846) (lf 27829018247) (lf 27829018247)) (node (lf 6589012497) (lf 17070934782036) (lf 6589012497) (lf 6589012497)) (node (lf 109141) (lf 9021514951204900) (lf 109141) (lf 109141)) (lf 128699)) (node (node (lf 41758343) (lf 25807591440) (lf 41758343) (lf 41758343)) (node (lf 8668436978551958) (lf 16246163167282) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32815701) (lf 14317294483504) (lf 32815701) (lf 32815701)) (lf 197903)) (node (node (lf 10280714512909316) (lf 30104666136) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 50691767) (lf 12662653087752) (lf 50691767) (lf 50691767)) (node (lf 60132005) (lf 17624968783932) (lf 60132005) (lf 60132005)) (lf 204101))))) (node (node (node (node (node (lf 17925) (lf 211277) (lf 17925) (lf 17925)) (node (lf 85543) (lf 6133921711937566) (lf 85543) (lf 85543)) (node (lf 25684700831) (lf 13074970474504) (lf 25684700831) (lf 25684700831)) (node (lf 27577895) (lf 8600956045414468) (lf 27577895) (lf 27577895))) (node (node (lf 27015844487) (lf 211867) (lf 27015844487) (lf 27015844487)) (node (lf 14642600485) (lf 28499290156) (lf 14642600485) (lf 14642600485)) (node (lf 7614145052117128) (lf 6485626654315540) (lf 7614145052117128) (lf 7614145052117128)) (lf 30729779)) (node (node (lf 7259959083474570) (lf 51213370) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 40815056912) (lf 66158716) (lf 40815056912) (lf 40815056912)) (node (lf 6128983214411523092) (lf 6485629070234662) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17346914877)) (node (node (lf 7656975893) (lf 17343115753488) (lf 7656975893) (lf 7656975893)) (node (lf 21456597838872) (lf 31193878588) (lf 21456597838872) (lf 21456597838872)) (node (lf 66435797) (lf 17615841949744) (lf 66435797) (lf 66435797)) (lf 199957))) (node (node (node (lf 75403) (lf 210267) (lf 75403) (lf 75403)) (node (lf 46485157) (lf 7893827524258846) (lf 46485157) (lf 46485157)) (node (lf 17618139967664) (lf 8317823746088968) (lf 17618139967664) (lf 17618139967664)) (lf 65393383)) (node (node (lf 11286027) (lf 13423423281176) (lf 11286027) (lf 11286027)) (node (lf 8468586027) (lf 15416541878318) (lf 8468586027) (lf 8468586027)) (node (lf 106063) (lf 16375128553492) (lf 106063) (lf 106063)) (lf 65399525)) (node (node (lf 54862479) (lf 33337176140) (lf 54862479) (lf 54862479)) (node (lf 10774259140674578) (lf 33344778336) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126675) (lf 17614499772454) (lf 126675) (lf 126675)) (lf 17626208786652)) (node (node (lf 14868143220872) (lf 7047752515075096) (lf 14868143220872) (lf 14868143220872)) (node (lf 50688665) (lf 5991119685426184) (lf 50688665) (lf 50688665)) (node (lf 52837) (lf 16241715607602) (lf 52837) (lf 52837)) (lf 197927))) (node (node (node (lf 76421) (lf 202089) (lf 76421) (lf 76421)) (node (lf 48587401) (lf 41457694) (lf 48587401) (lf 48587401)) (node (lf 8036632260609156) (lf 11426507803662) (lf 8036632260609156) (lf 8036632260609156)) (lf 65920747)) (node (node (lf 23123268740) (lf 26222869534) (lf 23123268740) (lf 23123268740)) (node (lf 14914706983) (lf 27696602166) (lf 14914706983) (lf 14914706983)) (node (lf 10892384785) (lf 9018903611069476) (lf 10892384785) (lf 10892384785)) (lf 16271594041)) (node (node (lf 76309) (lf 20438855696) (lf 76309) (lf 76309)) (node (lf 48581269) (lf 14522669618212) (lf 48581269) (lf 48581269)) (node (lf 59093717) (lf 14316489177130) (lf 59093717) (lf 59093717)) (lf 17346916961)) (node (node (lf 16530959) (lf 13217533287448) (lf 16530959) (lf 16530959)) (node (lf 25145726619) (lf 8174062599686152) (lf 25145726619) (lf 25145726619)) (node (lf 124651) (lf 9023991536740408) (lf 124651) (lf 124651)) (lf 207153))) (node (node (node (lf 39657095) (lf 205173) (lf 39657095) (lf 39657095)) (node (lf 5372024291182003210) (lf 13219149149228) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112034313) (lf 16236883769358) (lf 14112034313) (lf 14112034313)) (lf 17349179197612)) (node (node (lf 21378702983) (lf 14594746656812) (lf 21378702983) (lf 21378702983)) (node (lf 25681548943) (lf 33871689786) (lf 25681548943) (lf 25681548943)) (node (lf 15421268398224) (lf 15964957603876) (lf 15421268398224) (lf 15421268398224)) (lf 9024343486083256)) (node (node (lf 77335) (lf 23123220496) (lf 77335) (lf 77335)) (node (lf 5588619561984085014) (lf 16246161070122) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 113307) (lf 9021515756511274) (lf 113307) (lf 113307)) (lf 204035)) (node (node (lf 22051) (lf 17068239941656) (lf 22051) (lf 22051)) (node (lf 8471207455) (lf 9018899852973064) (lf 8471207455) (lf 8471207455)) (node (lf 30722597) (lf 16795500060732) (lf 30722597) (lf 30722597)) (lf 203069)))) (node (node (node (node (lf 9739) (lf 215375) (lf 9739) (lf 9739)) (node (lf 10351222040579618) (lf 7048715393062942) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 50165407) (lf 16236078462984) (lf 50165407) (lf 50165407)) (node (lf 61198023) (lf 9023445002147920) (lf 61198023) (lf 61198023))) (node (node (lf 20573393541) (lf 13424763366416) (lf 20573393541) (lf 20573393541)) (node (lf 46488235) (lf 8881878047178796) (lf 46488235) (lf 46488235)) (node (lf 8177645701662856) (lf 8385582761268244) (lf 8177645701662856) (lf 8177645701662856)) (lf 125557)) (node (node (lf 4464137) (lf 100032) (lf 4464137) (lf 4464137)) (node (lf 50684591) (lf 33875359816) (lf 50684591) (lf 50684591)) (node (lf 8600134121530564) (lf 12116923801638) (lf 8600134121530564) (lf 8600134121530564)) (lf 6849983639570135100)) (node (node (lf 7656974857) (lf 37787664) (lf 7656974857) (lf 7656974857)) (node (lf 48590489) (lf 31999188028) (lf 48590489) (lf 48590489)) (node (lf 48719) (lf 8317004481071152) (lf 48719) (lf 48719)) (lf 220441))) (node (node (node (lf 6836920372497540) (lf 213345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 48587431) (lf 25005945886) (lf 48587431) (lf 48587431)) (node (lf 102083) (lf 8319473013542920) (lf 102083) (lf 102083)) (lf 61197001)) (node (node (lf 104075) (lf 13770107686936) (lf 104075) (lf 104075)) (node (lf 6589009423) (lf 30110433326) (lf 6589009423) (lf 6589009423)) (node (lf 32132931275) (lf 8319474624155668) (lf 32132931275) (lf 32132931275)) (lf 8883537143515348)) (node (node (lf 54862473) (lf 55674452) (lf 54862473) (lf 54862473)) (node (lf 48064147) (lf 14522662278152) (lf 48064147) (lf 48064147)) (node (lf 126615) (lf 6697148158074922) (lf 126615) (lf 126615)) (lf 67499711)) (node (node (lf 79507) (lf 21246262296) (lf 79507) (lf 79507)) (node (lf 95803) (lf 7328125834763272) (lf 95803) (lf 95803)) (node (lf 58983) (lf 13081412925496) (lf 58983) (lf 58983)) (lf 207143))) (node (node (node (lf 51718789) (lf 199021) (lf 51718789) (lf 51718789)) (node (lf 12668049639560) (lf 30106239006) (lf 12668049639560) (lf 12668049639560)) (node (lf 5876288089845695494) (lf 6485625849009166) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 61707947)) (node (node (lf 6316368399) (lf 15419376713758) (lf 6316368399) (lf 6316368399)) (node (lf 25682075307) (lf 33870641206) (lf 25682075307) (lf 25682075307)) (node (lf 13040392777) (lf 6697147352768548) (lf 13040392777) (lf 13040392777)) (lf 17345860153)) (node (node (lf 18977856170500) (lf 6132957760207888) (lf 18977856170500) (lf 18977856170500)) (node (lf 24742807700) (lf 16246159497252) (lf 24742807700) (lf 24742807700)) (node (lf 59093705) (lf 16790399776810) (lf 59093705) (lf 59093705)) (lf 67498721)) (node (node (lf 21381065870) (lf 7049401782529048) (lf 21381065870) (lf 21381065870)) (node (lf 17205419664538) (lf 11425702497288) (lf 17205419664538) (lf 17205419664538)) (node (lf 124579) (lf 16243326221372) (lf 124579) (lf 124579)) (lf 202035))) (node (node (node (lf 52252295) (lf 213369) (lf 52252295) (lf 52252295)) (node (lf 8245948290520738) (lf 8738529217639468) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132489) (lf 7331837491841038) (lf 14114132489) (lf 14114132489)) (lf 25166254492718)) (node (node (lf 27824824975) (lf 45123116) (lf 27824824975) (lf 27824824975)) (node (lf 32128196263) (lf 17069324169288) (lf 32128196263) (lf 32128196263)) (node (lf 30119661712) (lf 17614231336996) (lf 30119661712) (lf 30119661712)) (lf 32831035)) (node (node (lf 14433815) (lf 7893275889392656) (lf 14433815) (lf 14433815)) (node (lf 25683650215) (lf 14523746509872) (lf 25683650215) (lf 25683650215)) (node (lf 128715) (lf 9023439901874218) (lf 128715) (lf 128715)) (lf 222127)) (node (node (lf 87715) (lf 14588952221720) (lf 87715) (lf 87715)) (node (lf 21861263498270) (lf 6908249828777992) (lf 21861263498270) (lf 21861263498270)) (node (lf 61196997) (lf 16798721298492) (lf 61196997) (lf 61196997)) (lf 203071)))) (node (node (node (node (lf 71301) (lf 211285) (lf 71301) (lf 71301)) (node (lf 48062119) (lf 23126890526) (lf 48062119) (lf 48062119)) (node (lf 25954185905) (lf 6909211901459464) (lf 25954185905) (lf 25954185905)) (lf 8671741968485542)) (node (node (lf 52761221) (lf 14594739316752) (lf 52761221) (lf 52761221)) (node (lf 62216875) (lf 6556823522405422) (lf 62216875) (lf 62216875)) (node (lf 54367883) (lf 8174888844025876) (lf 54367883) (lf 54367883)) (lf 13097123769010260)) (node (node (lf 21242383) (lf 15420057501768) (lf 21242383) (lf 21242383)) (node (lf 46488209) (lf 58769484) (lf 46488209) (lf 46488209)) (node (lf 48729) (lf 12666679619622) (lf 48729) (lf 48729)) (lf 34560407277)) (node (node (lf 24870465161) (lf 30102568976) (lf 24870465161) (lf 24870465161)) (node (lf 65368759) (lf 34393341500) (lf 65368759) (lf 65368759)) (node (lf 6345578553394901072) (lf 8599304093605936) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 218399))) (node (node (node (lf 18092549) (lf 197987) (lf 18092549) (lf 18092549)) (node (lf 61174439) (lf 14182023470110) (lf 61174439) (lf 61174439)) (node (lf 13578312261) (lf 9023985094289416) (lf 13578312261) (lf 13578312261)) (lf 29153899)) (node (node (lf 44906123) (lf 51195928) (lf 44906123) (lf 44906123)) (node (lf 14911036943) (lf 25012237366) (lf 14911036943) (lf 14911036943)) (node (lf 16383207118022) (lf 6485628801799204) (lf 16383207118022) (lf 16383207118022)) (lf 127735)) (node (node (lf 75283) (lf 17072546181216) (lf 75283) (lf 75283)) (node (lf 32664022707) (lf 14311929716744) (lf 32664022707) (lf 32664022707)) (node (lf 23374409) (lf 8597104265027626) (lf 23374409) (lf 23374409)) (lf 65920703)) (node (node (lf 41760395) (lf 13217264850968) (lf 41760395) (lf 41760395)) (node (lf 8202769947) (lf 10188751906824) (lf 8202769947) (lf 8202769947)) (node (lf 120549) (lf 16242520913976) (lf 120549) (lf 120549)) (lf 203051))) (node (node (node (lf 6033927) (lf 197999) (lf 6033927) (lf 6033927)) (node (lf 15967660887176) (lf 33864349726) (lf 15967660887176) (lf 15967660887176)) (node (lf 60661447) (lf 12113702576142) (lf 60661447) (lf 60661447)) (lf 12815647313020972)) (node (node (lf 4865508142411944966) (lf 51199006) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802498703) (lf 15418981400634) (lf 23802498703) (lf 23802498703)) (node (lf 11827525788405776) (lf 8315628480913444) (lf 11827525788405776) (lf 11827525788405776)) (lf 6777925770114281528)) (node (node (lf 40184453) (lf 21244165136) (lf 40184453) (lf 40184453)) (node (lf 32797444244) (lf 14523476500522) (lf 32797444244) (lf 32797444244)) (node (lf 56988313) (lf 7331841249937450) (lf 56988313) (lf 56988313)) (lf 34560406209)) (node (node (lf 13078081645710) (lf 7894101596861464) (lf 13078081645710) (lf 13078081645710)) (node (lf 42428822572) (lf 6485625043702792) (lf 42428822572) (lf 42428822572)) (node (lf 28627557) (lf 15969252575292) (lf 28627557) (lf 28627557)) (lf 198969))) (node (node (node (lf 9290325648739332) (lf 221561) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 88621) (lf 8739491290320940) (lf 88621) (lf 88621)) (node (lf 31325523593) (lf 9021511998414862) (lf 31325523593) (lf 31325523593)) (lf 12885122300288046)) (node (node (lf 27829018251) (lf 17343525746732) (lf 27829018251) (lf 27829018251)) (node (lf 8385998717799566) (lf 33336389708) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 108227) (lf 8317002870458404) (lf 108227) (lf 108227)) (lf 66451131)) (node (node (lf 48050839) (lf 24465402896) (lf 48050839) (lf 48050839)) (node (lf 8668436978558118) (lf 16246162642992) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25475669) (lf 8316179847344176) (lf 25475669) (lf 25475669)) (lf 204041)) (node (node (lf 20079520533026) (lf 7895888303269912) (lf 20079520533026) (lf 20079520533026)) (node (lf 50691771) (lf 8385993467518984) (lf 50691771) (lf 50691771)) (node (lf 62245541) (lf 17623895038012) (lf 62245541) (lf 62245541)) (lf 198981)))) (node (node (node (node (lf 71303) (lf 221525) (lf 71303) (lf 71303)) (node (lf 60649127) (lf 7893277768440862) (lf 60649127) (lf 60649127)) (node (lf 25953923248) (lf 7331836686534664) (lf 25953923248) (lf 25953923248)) (lf 12674634408839240)) (node (node (lf 52769417) (lf 17068640497680) (lf 52769417) (lf 52769417)) (node (lf 62216869) (lf 14182027664430) (lf 62216869) (lf 62216869)) (node (lf 5984586550283113540) (lf 13488899520532) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 66448115)) (node (node (lf 10884489737) (lf 28496930892) (lf 10884489737) (lf 10884489737)) (node (lf 91699) (lf 30118821966) (lf 91699) (lf 91699)) (node (lf 111303) (lf 14315952306214) (lf 111303) (lf 111303)) (lf 34560400093)) (node (node (lf 14863981684872) (lf 33860679696) (lf 14863981684872) (lf 14863981684872)) (node (lf 65372857) (lf 17620560576592) (lf 65372857) (lf 65372857)) (node (lf 30256771280) (lf 8390122004863024) (lf 30256771280) (lf 30256771280)) (lf 202021))) (node (node (node (lf 70277) (lf 207203) (lf 70277) (lf 70277)) (node (lf 61170341) (lf 17068241514526) (lf 61170341) (lf 61170341)) (node (lf 28641168005) (lf 11289068849166) (lf 28641168005) (lf 28641168005)) (lf 62773995)) (node (node (lf 74373) (lf 13423424854046) (lf 74373) (lf 74373)) (node (lf 8468059663) (lf 17343125714998) (lf 8468059663) (lf 8468059663)) (node (lf 16383071587470) (lf 7330053738222628) (lf 16383071587470) (lf 16383071587470)) (lf 126695)) (node (node (lf 47000211) (lf 17350645315704) (lf 47000211) (lf 47000211)) (node (lf 64320179) (lf 28357195790) (lf 64320179) (lf 64320179)) (node (lf 25473561) (lf 8316179042037802) (lf 25473561) (lf 25473561)) (lf 34425396414)) (node (node (lf 79509) (lf 7893139524179992) (lf 79509) (lf 79509)) (node (lf 25684698795) (lf 6203737748031496) (lf 25684698795) (lf 25684698795)) (node (lf 120551) (lf 8598480533620792) (lf 120551) (lf 120551)) (lf 212269))) (node (node (node (lf 10235399) (lf 209263) (lf 10235399) (lf 10235399)) (node (lf 5370334616419582986) (lf 23398997036) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 102985) (lf 13075775780878) (lf 102985) (lf 102985)) (lf 33885115620)) (node (node (lf 4866635143709463558) (lf 26222876716) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 32124526223) (lf 8739493169369146) (lf 32124526223) (lf 32124526223)) (node (lf 28105872017) (lf 8316178236731428) (lf 28105872017) (lf 28105872017)) (lf 33484559033)) (node (node (lf 76421) (lf 6415394811697168) (lf 76421) (lf 76421)) (node (lf 8470687271) (lf 14525355555882) (lf 8470687271) (lf 8470687271)) (node (lf 6237280849675981850) (lf 8177090820087850) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 197891)) (node (node (lf 25440785) (lf 14182021897240) (lf 25440785) (lf 25440785)) (node (lf 42445339180) (lf 7330049980126216) (lf 42445339180) (lf 42445339180)) (node (lf 30726757) (lf 17618526308412) (lf 30726757) (lf 30726757)) (lf 219451))) (node (node (node (lf 9293625259201030) (lf 212349) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 8199099941) (lf 17340426131500) (lf 8199099941) (lf 8199099941)) (node (lf 31325522569) (lf 11289874155540) (lf 31325522569) (lf 31325522569)) (lf 62770863)) (node (node (lf 27829026447) (lf 15419383005238) (lf 27829026447) (lf 27829026447)) (node (lf 20897309677584) (lf 58818656) (lf 20897309677584) (lf 20897309677584)) (node (lf 15727897109) (lf 8319476771639332) (lf 15727897109) (lf 15727897109)) (lf 65922747)) (node (node (lf 48053911) (lf 14182019800080) (lf 48053911) (lf 48053911)) (node (lf 94777) (lf 28368205880) (lf 94777) (lf 94777)) (node (lf 32815693) (lf 15966568216624) (lf 32815693) (lf 32815693)) (lf 203023)) (node (node (lf 88741) (lf 8741137873420312) (lf 88741) (lf 88741)) (node (lf 25954180767) (lf 7331012052807688) (lf 25954180767) (lf 25954180767)) (node (lf 118375) (lf 8176268870715454) (lf 118375) (lf 118375)) (lf 206149))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61597f65ff8bca34386523e58f9a3b08ec64318f527688d26366984a11697a21ae8419768ce063305d8b024885a2248cce0b18d5a7625d9f1ad86ba60c85c25e85d9b3268ae9765dd461825d9308a975d763c9fa2809d7e60f5d8b216889233380a22c38a922894f0b34382760a686523c29d8743c8f953c7c7661eb4edf3b78f1d760c6765fd50d334a829a3b5ced64344e5731b8c0232b8b6642790f241b4e473918aca3955d7f216889175ec0de2985d7737c8d1975cd0ba4335d6f32b86024289d6b43d8f85759c5463c597e20f5856215790ab614975e05987993b6ceda42a5d6343c8f4d757ceca3d550832d98eda4204f3342e8f31756cc721305d5732f9d533208c862ba5d4f5ef97e272b854e1b79831752c602751cf4e43c8f81750cf821815d373d49d0743d8f693c5c44e3c55cf31d99815735c59a1374f173c59815611c57274d97bd3c5dcd660c8f166159cf21d8984573cdcf274197bd74fced23e85d3b0d9879d74dc546163858a7345d075e8853211d97fe73598321af8f1661583ca74197720f5815a11f868661297f630382761918f9a3b18f5210785461639d2f1388c966145cf311d97fe73598325e886be3c598560f29d065dc85721d9847e1a1984a5fd8c0e09d841e7458645735cf166159cd6605984e74b97be1418c725e883ca741977211d97fe1a197f609d86ba1da86463e78eca3db9cf21325d2f3c598565e89d0614c84765ff83d6167809211f868661297f61ae815a5dc97f609d8c0e0f2966a13884da2e48c9e325875e1e198521918f9a3b18f52107891e16480a65d7805e0a28a5a0e6896e0855cd7735981574adc320a45cd73c598562fd85320f5966a74b97be3c5985614c86865fd876a5e883ca11d97fe1ae9d065dc82761918f9a3b18f5211f984a3039d36367985a20d9d2a7355d373c598565e883ca741977211d97fe1a197f609d86ba1da86461c29d333e590f23eb5d2f322859e33084de1388e4238c878661b58471a197f53c5d7a23c5984611f9849611c53211d97fe1af983260583ca30398463818e16383984e6168bee20d8cc231a8c7e32298525ef857a74a975e0529cca3d48ec63da84ce1ea84c574ac5b6749c24a18e584711d97fe3668bb2303984630d40a321680a22fe8889748ce666145d1f27e8a0260f9d0f21680a22fe888d611c4765ff8d9a2ec9d065dc908a3b190ca34b89fa280983e424c85a0288bfa2244f175e89d065dc84765ff847e6128bb23668c0e3c589fa280983e21680a22fe888e22f8c3e4248ed23ed9d0d3c5d7a211f984a30384765ff8d9a2ec9d065dc8f1660f885a0288bfa6118c3e22f8889611c3ca421908a3b08ec63d38f0e247800200582993c5dd065dc8076219885611f984a30384765ff8d9a2ec83ca3c58ec23d3841e7438fb23b18ff243288766118d2d743dd0e5ff584714c8e06611984e3859815611cbee3308c7e32298453c5cbb24218c353b5ced63c55d1b43c8f65743dc321c35d0714c84765ff9d0e6138bee113847e1a0869a5e8984a60597f661583ca30386ba2ec8d0e7418e063308c7e32298525ef857a1da841e1929d173d49d1343d8f99743c6821a698165fd98563858bbe7415d0b05684e5741cd0e0f484765ff844e11f97a261286ba3668d264318ec23d38f962479d03005864d73fca9273ecb122894ff74358ff573dc59e1365cf3052975e09285320519cef024818d73ac6926155ce73d38ec23eb8709738d0a6737d0d63cf5cdb32781721395cd7732975d41dceca41d8b65734d75e6148166733cc961384cd32c08a8e2cf4ccb3328b6e3345ccb0f380ba15d84213c8d10e3c842133058c65083c20e00f8211731dcca731931e2619321732d316584898e5855cc726889965885cbf3649cbd730c0b2303842172fce0a5955cbb12b849e2f88c6561bc1722ba580b3458bda357580761b980a364980561bcd9e366986d72dc7362145cb30598c8a13a5caf5e897e215297bd72aca9e2718b3d729c1ce7285847729857a61488d26115ca75ef88d25ee5ca30d6839d23ec5ca72748e723e88e62985c9f3258d05726c77e19c8b8e13a5c9732684e1724c7a6380ce0237f8ba5715dc560eb9c8f0db805d247cc0e10949132478a3e2445c8b2168a1a2fc8891721c85a2fe82c62245c833248c8e2ba5c7f0d783620175c7b2ab834940cd05e311d10240c4c433118b4e3105c77440905d250c9222505c7324b897d39aca6239a8ae971bc4d21e85c6b2288979719cdfa39f5c6337b8e511e6cc9613a434f13684e20d98c9a3278ae90cec34e29183391e5c79a2b98795717cc7232b5c5b3008c763385c570bc836a0eb5c5333c8cf60825c4f1788449712cbda3195c470618cc5710ccb632e8ba570fc3720e85c3b04f8915580ca8a1c08da551fd47e58083ba4c24ab751f96020ed93cd28bc9e628b8ab62835c370d683a170cd7720c697fd29fcaf22c689a629f8b2d055c1560578ae970bc3ce16087661305c2b0f183f1) (ReplayFast.packedGroup 6 0x17794bd19ac65200697be3c597e20f586693b0c01a5ef8f165f8854e73c8ec13e5cf165f8801a5ef97f61da8ec2153837a60c4ec33c597e200697be0f3800e13091de3d947b731f8cc10dec40a101865200697be0038f165f883d6151855615498525d78c26034844a53687e246f9c920ddc37a0dd805d19ac55615498525d78c260349c4d194c66a19d97f60068f1672b86523d98ec23e0800e18097e1194d7a219a84866128c0e0068f1672b97be0039d020f384c212f8b62004801e1089d16194466b0068f1672b97a25ef83ce00397fe19a87b65fd86ba1078f523b18f6a3e698161da8f0a2d884c11edc66a0068f1672b97a25ef800e605868661587b66138c723858fc62ef47b73c584ae2f887b631f8ecb0ff8cc51edd8523c597e20069cae0ff800e5ef97a219a8c762ef8ec23e085fe08687b673b4bbf0f38f4e3d9842200484c519ac3fe19a8f165e88c126148b5a5ff801a72b97be0f3800e5f88bbe13084c673c80120529832106975e1798f4e52d94b23b087f63e08fae50385fe0ec87052efcf165ff866a5e8801a72b97be0f38f663da8ec23b18fae3d4870610680123b297f61a09c3119ac3d63c584ae2f897a230498522ff8b5a2d397fe0069cae00397e21ae97f61a198166158bbe016866a2e98c7e3e5984d3f1cec23f187bd2efc01a3c59cae5ff8b5a5e88c1261486be60c97be0f3800e2ef8ec23d984c6052975e1798e6621494b52efcf165ff84ae2f897a21ae97f6605868661586b23f19d9d1edc7b642c9d811eddd0a42c97f60ff87b6013801a3c59cae5e897be0f384ae2f88686605985674b8f663b08fc62ef8c126149d8a5d780ba10686b2767c00e0f587ae1ef875e38586726138b8e7685d8b00697be00385e6759cf1e60c4bbf0069d0a5e88bbe5ef5d2f74287b6051801a3c59cae5e897be0f3800e12f84c673c8b5a31d98327329d1f61485e65d75d0b42c97f60ff814600b801a3c59cae5ef83ce0038f4e3d48ec23b190c63da84c62d48b6231a8c726138bee1a086865dc98567689d8e34a50b3051801a3c59cae5ef83ce00390b23d48ec63da84be740c76a60550b30518eca1ed801a3c59cae5e897be0f3800e1079cca1b1975e60c85e66148c761318f6a3b190b23374ecb0068f1672b97a25ef83ce0038b5a2d78c0e131984a3da8f6e1218ec63b297fe3d48f9e1ae9d021065cd344390d91edc3fe1ed4ebf31d9851395ce166134bbf73281525d747b73c5801a72b81525d7800e3c597e208a826a4ae40273af8025006c15a1ed983200697a217083fe0038f165f883d613684e2325985253894be1f8856e59a975d006c7b660c83fe00697fe0038f165f883d639586ba5fd877e1a19816759985605684e631a8c8a6138bbe3e5ce1675b4e5705683ca1ed983200697fe0038f165f88f9615185ce5d79d4a39551df3b08f821804f971ed98320ff800e3c597e20f584da1388c96614856252d87e252c47b70ff801a5ff8f165f883d63e58ec23d387b65e883ca15686be76a841e1068c1202e9cd11edc7b605683fe0038f165f883d65329cea10b91dd73ad4be10b94c91edc45a61287c210283fe00697fe0038f161ad97f61a198166158d9a1ed984e38594e254895263ab884159ac5c603484e22df8449477c56a74b4f970568f820038f165f88f9632598523f6c56a1804f973f183fe00383d6139875e1eb98153c2c3ca1ae8649395c54676a80ba60c8f0a1084d2f3d390f2750401b34b8c960064d2f11497a20f28486612800e61483fe1a4867660598565fd8bb2343801a322984e38591de395401b00683fe1d783d6742401b760801a34b4ed34358fcd3b3cb163944d2f11497a20f286921a398565dc8d0e09d8651006c4525e884866128c0e3e68ec63d481963c597e20f5801a15785625d798520598c960ff84e1006c01a73a439b0e68201006c4525e88f9a3b18f520f284866128c0e10880ba5d7816600681963e88ed241e8f963b08fc600383d62ec8d0e2d98c6a138852a605984e066ce161ee41970f2854610784221b180ba60c85ce5d7400f3c597e20038bee6138512605400f13b8f165f883d659a981613d85125ef984e0568c8a13984e21d78546762983e003885634b98561a686921a197725ff97f60f4827674797a217085c660c975e1ad86463e58f9a3e88ec23b18ed23e08fda3b3860a1f581960668025747c3d215186ba1918f9a3b18f5276a841e60c8f0b30485d26144d2f13b98163c597e2144984e13d97be32283d605684e61d784e2151966a762983e00387b65ff845212186761a397a224497f65dc83ca7478f091edd66a0568c8a762983e2f283d6139875e13880921ed8ec23d38f9676797f61a0877e5dc98327639daa5e8845a769984a4228d9a3b190ca7688d2d76ac5460f286be107841a30480ba61485d65d75da711685ca61298523668c0230d5d9f0f48d0e76786491edc15a32283d6139875e3f19da21ed400f000800a00380765dc869a1a0868e)) (q (ReplayFast.packedGroup 6 0xf18f4e3d490f243d8f363da83ee2d48fa91dbc00e5e284ee0f198321af981674290f23cd83eb0fb876e0fa8bc6615877261347bb1ee851e5ef88926148e6661684ee003978a0f1853a6138bc60fb8f3a43d8fb23f14893003978a13b83c631d857a3048bbe10790f23d48f3643d8f6a131800676c47bb16d862a1ee9d2214797be13b8c7615e8bbe43c8f364e380be003978a0f19c320fb868a73b47bb616862a1ac80be5ff800e5e284ee4f2870270c9dba1d79816224876e38387b93f4d0ba3f45dbb09f83e2003978a19c8d0a34598566058bce1db8e0e3d09d723495c533788e493f1c0be5ff870a1c18d9670c88931a298550a1c4ee14e984e60582861ac88913eac14a15d84c5224c00e5e283c62f180be5ff83ee3cf90d63f38f3a43d8fb21c19c321a28fc6615428713b851e5ef8c6a76e97a202f97fe003978a0f1853a6138bc660583ee3cd90f22ef98523d38f6622498323cf90d63f38b8e0f8862a18b86121eb875e19c882a01382860a0839e2e383e22078faa7144bbf15e8bbd770c26e09f9d292efcc122ef5dbf3048cdd74ac00e5e2977201c9d29224c6be2245dbb003978a14e984e2f1851e5ef84ee0f183ee6058c6a13b800e5e283c63cd90f23d99dba132875e76d5dbb3cd90f23d998162df84ee0f88146052975e034824a16b844a1b798323b19c526145db731a800e5e283c613284c61d9854660c86de3f25db313b800e5e29daf0f183e9769cb022895da32aa8c623745d9f0f1858e1075d8f166859e5e89daa60c5d8b2c28b4570bc16670b5d832f99d4f2c58e4974bd0f23cd83f5742cf4e3d988911f5c00e5e284fe0f18ec612f985205285be5d7467b2d68429066c24a5d7838e1f540bf003978a02f984e066829b1459815066c00e5e2867a02f984e003978a19f98562f3829a1d783c60fe8f3e4358fce0669815740dd1a3cd40bf0a6836602f5cf314e8cc93ffd0563ff5c2f16884e102fc0be14e9c2d376ce0632f8be66158e663765cef2f3985572bc15a1385c937588f35717c00e5e283c615185ba3af84c119ec07219e977170bccca2c5867a0e147bb3cf90d63f387b942ccb160e1429b02f83e2003978a605829a1b4c4fe14597be613815a3229c2d0a6c00e5e2867e6158bce19e977201c981602f83e20f183fa3cd90f23d38f6642c829a19c86b21b486d660c97a222497be147815a70b84da6118c9616898525d78c123e5c0ba10a489315c876613084be2d6801210a429b003978a0f18bce01c83fa3d090ba3c483e209b829a016803201389fa280983e2248f965ef489370b8b6e2244f97280983e003978a0f18bce01c83fa3cf90d64299c5e2fa8f95717ca0260f89fa016803222450b319f985619e977260580be2dc8b8e2e68d0a717984e42c8e06722c53a33050b319e977219f98562dc8d0a003978a0f18bce01c83fa3d090ba43390b1717c00e5e283c62f380720fe8f4242e90ce3858d2a27e8a0260f80962245c2f14784e559bc8aa01750b334a8a0242c4ddb383985927fc856280887502fd7e202f981627f8f3e4358fce003978a1428dd9599cf6e4358f3e0fb54bf341838a25381bd3f2c3e22df8b8e1128fab01086713b1cc7670b40bf5f880be1b58652003978a605850a27f8ec33ce9d6a18046530f885461948e5700f804e1128b8219c465315183e2395844a01080d219c975e2e385521944e571518b7e30984ea61485565ef40bf5f883e25e880be151855e72b8562156975e61498320598c961df84e902fd7e202f90f23cd981627fc00e5e2850a1db867e61547732f9800e5e2806201e807260f97722168a1a224476f0f18bce0fb40bf5e897e21bf863e0f8800e5e283c63d38f6619e867e5dc9816615807214283ea3cf90d64298ec639597be3b087721d9876e60c8fca02f8e0e6168e666148c1231d8bbd02fc00e5e283c601c83ea3d090ba4338bce59b966652f84c62d68b6231e841e1088d2634a80be35989fe1b28abe3ea910241454bf003978a2f383c600484222d78c0e34a984a2808bd642cd83e0259d8d3f2c00e5e28bce5f8850a3e5d84e3859c5d395c00e5e283c65f8981614280720fa8f3e43590a62f38fca3258c8a3958f953f2d816003978a0f197e214280720fa8f3e4358fce05684e614b984e3f1ce161ef4f9761398523c5cc6e32b4ec7003978a0f197e2142977201c83ea3cf90d63f38dd93b0cf663d384c212f8b5a0048421376c75e1eb466b3cf90d63f387ad194c4ea5ef44bb2a48a610dec3c62ee83f9006c09e722400f0ff8dda00697be3c597e200384ba153866a60c9d4e0de400f605800e3c597e2180801a5ef865260c87663768c726138bee31a800e3e18ec63f29da21ec4653194801a5ef8dda31d8fc66144ddb194845a61294be30098526058f963b090b260c4dcb3728a4237654bf6058652116984a11497fe0038f165f88f961a198562ec8d9a3b098321b7866a52cc60230d91df3e2908f435908d42cc6521b7866a3f1c00e) (ReplayFast.packedGroup 6 0x6f84fe5ef85a2166975e5e880ba1b18fc610a41bf00797f6003978a02f98321d885460f183fa3cd90f23d38f661308f1e5ef97a216886c63e5975d065c42a00484cd02fc00e5e283c602f97a216a85c217785da5f897be614975e13c84be0a140bf60581965ef800e5e284fe06580be5ef419700797f6003978a16785d25f8985230481963d390f23cd8dda0fa40bf0fa8f3643c800e5e2876e2249d1d007c00e00780be06f849d194c08e017454f1589dbd06fcbbe3ec83ea3d090ba4338f3643c8f6600797e202f97fe0f8800e5e283c615398321b786521ee8fca3848fce13a975e5ef814a0a184c66148b522d88c72309984e112804212c86723998bd6345985a6158cbe38181bd1eec54e60c8fb20fa8f3643c8f66003978a0f185c217785da1ee97bd3f3c4ca12c454f1538fb300797e2003978a376c50a605454f00797e22ef854e1ac86523f3454f00797e22ef800e5e283e20f1854e1518dda5ef8ec66138bc614386023cf83ed3b1cc8a056852e1394ddb153854600797e2003978a13c83ea3cd8f3a43c90f63d98f8617f8dda1789d91376d7e2003978a13c98523b19815153c01e5f88dda5ef854e02f97fe003978a13c83ea3ce90f63e185fe3ec87063cd90f23f583b21f74ddb376815a2ef801e5f883e213684ee3f3cec20fa4f3f75a8f39376cbbe00797e20f8856a15990a92efc00e5e2801e5f8875e605850a37646d31af8c1276744cb3088bbd12fcf6e4358f3e0fa419b05b8ae9007c3e212f801e1b49815007c3e2007819a12f87825ef84ca60547830569cf5132c3ea3cd90f23d9819a13285ba3af8781132c4ca054824a066801e18e8e562018201395c02a06344cb132984e12f83ea3cd90f23d9819a00783e2003978a0f1975e05288925e886de76d82866148c26112804219c8b723314e130f88e55132c3ea3cd90f23d9819a0f8800e5e283c631c8782132803e05181523f784c51e0c00e5e283c615185b6131814a5d744cb02f801e132975e092818e0239c320ce9381132cc7212f83ea3cd90f23d9819a0f8800e5e283c6052889213197a216186de11998526128c26112804252f44bf066801e02f800e5e283c61d7877e5ef981613f83ea3cd90f23d99c5e12f984e31c8e1213244bf066877e5ef800e5e2981613f875e02f83ea3cd90f23d99c5e00783c61e084be384c1460528fce5d7478306687821df97be00780be0f88546384803e0548fdf5d7858615d98525e88c261b78449384c546003978a60584fe3f3975e1618e1231f98513f3c24a063802a02382021fa9c320ce936d384c5866148cca3318e6676045972f98e49066c01e0f8800e5e28e120668546605851613f984e5ef8c8a72b419b1658e121d7983200780be5ff83e2003978a605851613f984e5ef8c8a05684e21669d8e3f397a23d586be4358fde0664fcf384801e02f97fe0f8800e5e283c6056981606385160188096613983e3228bd21389d8e3f1dd2e3d34f1f151859a1f597bd384c5961d78e113b4ced23cf4e136058ddb19a83e9365c30a1c446e335b8a61165d83200780be5ff83e20038d9612a98161b483ea3cd90f23d3859653391be1d997be7639cd613694b63f2803e00b81661f386e27159419165c3e21b483ea3cf90d63f385963c797bd165c61e02f800e36584aa00783e273584da3258fca05998521ac975e1659ce9365c4665e898160f8801e61180be5ff86be003978a0f186d20fa8f3643c8f4e742841e5ef8c1276a985232584dd2efc0d211246d300386d25e2401f007851e5ef41bf3658d25007c01e13b97a260583ea3cd90f21db985206f985a3cf90d63f384ee14e984e38487bd1dbcc762ef41bf02f97fe00797a2399876d007c00e5e284ee0f183ea3cd90f23d981be309801e1eed8525d7828731d858605284c506fc1be0c2981613b800e5e283ea3ce90f63ec82863cd90f23be8f66119984a184862a0f883c6112804202980d25d7814a1ee98323f1858661494be1d784ca31a8c72376984d52fc0be00383e219c8d1639986ae616980676e4fc7052800e5e283c612f84c61d78c6a31d882a52f98511eec14a1f0857e3f1428702f97fe1ac870506fc3e21ee97a206f80d216b851e5ef84ee60583ea3cf90d63f3801e11286de759401f03480be0fa8f4242e8f123cd90f23d98b822e1843e309985231d9dc202f83e2003978a0f186721d784ca051801e017808e74a41bf1ee97a20a1851e5ef83e25d781be151857e161983261486de309844a18a80de34189723998e6e2b198166168dda6138e4e384960d376c4ee0fa8f3e4358fce37687bd06fc51e5ef814a1ee97a20a184ee0f8800e5e283c66058fc616a86de0fa8f3643c8f663be84c612f8c761d798523098d06112894e18a80a606f838a20a43eb003978a0f183e93f1c4ee003978a0f198321d984be3db90d63cf83ee2f1853a61347bb14797be13b80be5ff800e5e2876e1ee975e224c0ba15d83c622484222d38b5a0fb9d023ea4893))) (q (q (ReplayFast.packedGroup 6 0x76ecb1227a82c676e5dfb0d69df73e59df342c82a60af910705d805d40eca5e0d04fbb3ee8f25073d03a44141c307081ce0175def37a8de62e95deb2b39de72b98e51402d0e64025de30b981360cf4f9f4358f9d1cccd761cc8dd552dc8a226f94b543fca9a43f429b2088299282c9e62825ddf3a49ddb35b8dcd43fcd5a43f506b296833d40ed06a40e4f670f78f65775ca462978dcd774cd563945dcf3a4936f35b8e7943fc9ea2c3936d1bbc6ee43f57ff7698da5194c2a619442cb0b297fd772cb0e3945cf727a8b120b19cf51bbd10243746eb1ba8a5e1bb5dc73609ccf3a69ccd770caca2b3879d76fc9e63488a0d76ecd5a2895db707482690fac8120fa58532a982ee1c7985176cc9660835dab04d9c79769cc464375d9f04781060175d930d69d8f0bf88220e85cff27a9cfd3eed1023ee5d77279886a2815d2f2a99d2d75ac07e0635cd373486c93e9d10e3e95d674378da574dcb0a74bcea62d04fa32c2835a0b98aa670d9ca22d088323e883853cbcb123cb5d2b33d9d15734dcd23e95d230d990b1747c2a60175043443904228d5d1735e8d7e2e95d0b31f8be63315d035e888062978e7973ec9ea73e5cf72a68a2573bca9e2ce5ceb0a38385735c2b242c50234309021733cde239e5caf3568b0e3925ca71ce833971dc73a2145c5f3ac8e01715c81e70f5c333a58e032c18b410abce020ab4f9b0d68f9919bc2b20ce42af202879e1e8866e0ab585b055805d615c1760a858530ac8341612caa23af584729798331fa9c3d601c9ea7694d6b35c8d6a2e957ff0aa805d5fdcb1637b8e495f8c80639e8ae60e857a32019c355dccdf637c8ba5599c9f275d54cf1619b0552fcdfa2078e8552dc1de25c541b27a8a25287c9ea287506741a90654dbc2b628951bf31f80bd433c8aa29850ab2c18e493f7ccf633f8ba53f3cd363538ba53f1cb163934fb32ac83413e8c34a05480c60a84f9b1fd82fe0e84f6b2ac8f693e5c2fa729436f0db81c20e74f732c283853dac2b20d0817e05d82e20ba805d376caa23764f6732284e13d5c1c205f805d3d3c2b20e14f2f0ad83850abc4d62e942a30ab82a20174f1f2c28e9f2a88e9e2d04ebf2c28b413adc8a22464eab44090fd376cb0a3ad8b41203c80e0bf9c3d34ccdfa35b8ea21fb8e7919acaa219a4bbf0b98341247cc1639d47d771d90fd1dcc2ee0d046c734c8d422e9467b41a8f2d19acb063aa8b410fcc07a0fc44bf2a48b12288442b05685ca73343fb03d83f73d390f23b843eb37e829b3608e79065cbb23648c35007c00e5e281965f88dda0fa9816007866906fcb4e2d48cdd02fcbd6331401f02f983200783fa5fd419702f9832151801e5fd800e5e283c606f98562f38d0e06587765ef85a216685a65d797a261480ba1b18c1210a8f4e3d490f243d8f363e6864e00283f5065c01e5fd81be6158d0e003978a02f983215183c60a697be06597a216b84be5d7814a1338f6e4358f9e19286b611797fd065c29a5ef801e5fd81be6158d0e003978a02f983215183c61b1864a3e890ba3d68f7219e975e16f985231d8c12065467b05280ba19e84cd0a6c01e5fd81be6158d0e003978a02f983215183c6168859a169975e5e898521b180ba304864a745842906fc00e5e2877206f8baa2f1984e0a687bb1488c8a331429b1dc81be02f983200797f6003978a5ef87761f5975e16b97a21ee86c63db90d60a647bb02f983200797f61dd85461ee429b2d583c60a647d702f87d6003978a1dc81be2ee984a064846617c47d71dc81be2d380be60c854600797f6003978a0f185a616c85be5ef97a25d787761b180ba052842a74d84cd1dcc0be60c854600797f6003978a0f18b5a12f97a21b1877261485a616f97be5d7877602e842a3d490f63da87bb1f598151dcc01e5fd80be60c83fa151800e5e283c612f97a22d6801e5fd80be60c86c631d97be168975e02e842a3d490f63e68b6219244bf16685b23af97bd06fc0be60c801e5fd81be12f86c65e885b26148c02119984912fc0be60c854600797f6003978a0f184be61485a616c85be5ef97a25d7877602e814a1338f6e4358f5610644bf2d780be60c854600797f6003978a0f18c125e8859a16b97be5d7877605284ce3db90d60a6cf9e19241bf12f984e0a681be614429b02f9832151801e5fd800e5e283c616985b216f97be5e8975e1dc86c602e8f6e757842906fc4be61380be60c854600797f6003978a06f90f63ce8f6a3e687725ef829a0fec762605429b003978a0a6801e5fd80be60c859a5e886c6003978a0f1864600283f91dcc3c61dd850275641bf3d480be60c800e5e281be61284925ff86d211997a106fcf5212f984e003978a1dc97fe60581be01c86965dc477302f9832151801e5fd800e5e283c676397be1dd85025999d591dbc3c60fd44c33d590d642d8cdd06fc0be60c801e5fd800e5e283c606f84fe5ef85a2166975e5e880ba1b18fc624744bf1dc80be60c854600797f6003978a0f19816) (ReplayFast.packedGroup 6 0x143850a6a548c313f85026c0432b27988c240b903e31190423b790de0ca88ce36a4a130279d7d231c1e209a48c32798a2e28488c60ca8f1a3b7904243b88c1231c8c623690424368da97eccaf62834c1f24088ea2984c1b3078c1a2985faf4fe93625275fab0ed94a97e9d4320ed938558ac3ce13c83f14ebc4fe1429a713b4c3ee1efced21ef52f351693ae0ec92f14d8c3b24cb52934d892914ffcafa2bf96294d8dfa64d883ba4ff5fa70ef83b252852934a492b20ed9331250c86a2505fa314b8f657e7ca723488afa7ad5f9b1878849783cae6783487f7418f8512fc3667d042c321f82c212f5f971c094117e4cd223695f8f30884497e2c02e0504a0b29b8a097e1c16601750a305990a13cacc9617284e1255cf2a2555f8305684e17dfc9a626a94e5733df562c58e9a3788e4e2f983661fb9c661e89cce31f83de2939d167dec8622ba5f772fd8d5d7dcc73612b48c32308da97dbcc5a3725f6b30597717d9ca5e0eb5f635dc8e757d7cc523178ba57d6c4321275f573a69f533789d4d7d3cc7e2e95f4b3a89dd97d1c3661969f4337e879d7cfcc623755f3b70a9f374008f497cccaa63af5f2f33e8cf22e95f2b2fa88897c9caa670c50fb01f9e9d406d0fa386494b281901a25249432bd89424068a057c8cdde2af500f4038945442c7420d04fc33f091097c7ca9a0ad8b12288941a2fc87420ce81262225f1b1d083397c5cdfa3a15f1329589197c3c8a225b5f0b2908a5e0cf5f0702588857c0c0967bfcbf22235e4b2bb8a6a267886a79241f3075805d079c1e607c805d7becb167794feb0348fe9779dde642c5ef771f8385777cab21d68d4a7775ef304c83397bbce923789eeb35b8e757b9c1320d25ee33168ba57b7c2e67285edb2b08385602c69e60286ad7b5c09675f5ec70ac9ec57b4c2ea7885ecf2938ae97b2c8a22755ec71d283397b0c0ca1285ebf295897d7aec09679b5eb75ff8a0d7acc2c62885eaf02588897aac35a7a9c2c67a641cf0738e197a8c1f67285e9f054818d7a6cb120e15e9729783a17a4ca9e2cf4abb2518aba3865e8f1a583857a2c08a0505e8736088223a15e7b0d98dee79e5e83031814179fc81e793cdfa39e50230d98dfa7934f2b4088f29433c0ce4335e7b3938e4a2ba8be63218cc579dcca62525e732958dd579bc1560635e6b41e90891e4c7922ba5c4b2f69c4a197cb8235742f70bd865d799c07e063803e0505e63720896a24c5e5f77b8e49796cc364129089795c08a2215e532c29ca9430c302430503340c8a0540dc13a2aa8c623544a0b21a8a0a24f901b4069035793ce762578ae9781c17605f9e05792ca0a311905e2cb5e433e59e41791c2c63575e4305f824e05d9e0578fc2f20175e3b05f9c7d197c65e0a25e372fc8889769dda62815e332c18e962d15e0b2c28b3d756dc2a3cf860d726c35a3e582a9721caee3a38d222cb90322835c4f0bc828959ac122782504f3788e7d227c89e413510f2f78889440ce8e348960143dcde239d50f31a0845a1bd50e73188911438cbde22050d7020808a28850cb2f98bea3718a5624250c30bd805d42fcc7e331434f0f7834d42ec09272150af0f89c990fccbd20fc50a30f796693c5cbae3c5478314787813eac3ca3ea509b0f39d59106c3ca1064feb0f69c4d195c3d2195464f0f4864d192c3d219246470f48645108c3ca108441f0f2841d131c3ce13144cf0f384cd21cc85621c4877215887521ec85621e4a132798a110fbc3c60fb4a0f2798a0d281c9e62814b2f2c68b2d0e4cb220e4495b2c78959255cb1e2554fc33fa8fc13bad0d63ba504b43d904941fd0f64324ff343d8ff13c3d0f63c34f3b43d8f3941ed0f6428501b430901928dd0e628d507343990e1411d102411501344090113dfd1023df4abf4438abd3f9cfe642f50573f99099400cfe6400489f415889d40ad05640a4f074158f053bcd0563bc4fe342e8fe13edd0ba3ed4f1342e8f11414d0f2414402743c802541bd0f242b4fd743c8fd53bed0f23be4b6741e8b65414d06e2d9504f41f8b65412d0722d94abf4138abd411d0522af4a374128a35401d04628d489f401889d78bcc0e109c3ca1095e2b0d682e60e8560335996011cccab21cc5de32ab9de112fc9ea12f44cb0f684c90a1c3ce0a15c2f0f79c2d10ac3de10a5cb30f79cb123ecc2623e5c970f79c951e6c3de1e648832168881223c85a2234d1b27c8d190a2c9f60a2444b0f68449136c3de1364a2b27a8a29288c9ea28849332188931221c85a221488b216888922ec85e22e44eb0f784e9137c3de13744e70f784e5138c3de138578b003978919cc3e219c5dcf3789dcd771c7fa771566735e96653b1c3de3b15cdb0f79cd9789c17e05d9e2301782a20b8833d787cb0a786ca9e2d05e173f38dc9784cd6e3754a272a58b1227a82c62895e0f2b28385782cf9605d8246781c05e780c2f27284d5322889be2464a273548a2577fc1da0dc88160e9491f35f891d0aacb120e182c20aa9105)) (q (ReplayFast.packedGroup 6 0x48846e327b885e2ac86e1076c35a07662430ed917d88fc97e2724a673788a6588edac26ca84f66f14a672998b163a68e4d88dc2b27bc623382a927987ecafe2ae60ab4928caa4785f430d987ee7d05d2f1ce883d704cb1282a5c0f3a99f316dfdb7e44e83b22c29d2e45b5b7f376832a3a99b7d2c0c85a2a38b027ac5b7f81b9fb62dd8b863198b9a357885a49c924a48d927a497886a3489c0e7048d9e1cd9b7d18cc6322145de71d58d6e3a8a0ed073cd22073512f1d58ab27d251272c582c63569de50cace9a2c58b922dd832a71d82b20e18ae6393853a331432b378832a2c58e4e299cb922dd9c450cacb1600e80560ca83862b98e4e063853a72d432b88b8b167869c5e299828e0b18de23928d1e45ba1fa2c882d20ec912e44f91260ca9dc6447432b35987020ca622f88b91320ec916588bc3b60ee911188acae639362273788e4d888c85a2178aae245621f44e83ba49a608382092691e1c7862ba621b82d8541885cdee39362131d48851883cb1621889ee882c36637b8ae9881daf663085526a260ab2a6a0a9880cde221889ee2c5835a2ba61ff216885e04d8aae24361fb3529f5587dc8062114a232c48a2187cc3b645d61ef2ac89ee2178d760bb8a6187ac3b645c61e734c87fa19c61e346783b244c61df072a1db24b8971875cd4632f8c8239d61d329a8b2d073cafa0738a0d873cb022884a1b286888d872c81a7935ee33139ee1721ca7a72160d70598c9683561c73a28851870c3b24b252830ed83ba4a061bf0ef92997e8c15a7e887e63b161bb00a803e06361b7025a1b32fa9d7d86bd5e626895d54a2c3ba4a261ab1ea83a1869c6821e761a358194820ed93d1867c15a7e8619b0f883de1e961973468ba582fd3564fbe0be4fb60cf02ea0cd730c3ca7306193724876d863c68e0e1618b7fe8c35861e1761db618305684d985fd06e421617b03b82923c38ee585dcef23d161732df8cc585bc9523be81b185ac69239261672549321858c0ca03185ed51cc17a017546751c886a5194b572d5864d857cf367468285856cc72131615714e8e4d54fd53e06892d9854cc6e32c614f724a12d852cbce3438d25851c0b284861431af841d84fcf86181613b02c842584dcc761315fff2ee8c027ff83ed84ccc0230e612f02e8592848612b1cd883d849c32203b61233048421836c14a836611f0548205846c0ba845cc0e10861131cd84b1843c1661e6610b1a486f5841ceea3e26103108a0ff30ea0fb4158f6183dc0c608160f31a6838583bcab237560eb05985c613860e713ca0e301a9c29837cc8a1489c2d836cc76155860621f84c5834c0ba83460d717584e1834cc0e833c55e1819d4610860cb2d38b5a32c60c703da0c34008ef582fc3b64f060bb189883d1b9ca5e39d8e7a30985de1b98449585d61658489925885617262899e5854d4731f8cbd094c96e25f82522774a1f2a58b0e3518a1d29bc8fe2f7808a22348ef29688ee0cf494b29b8949813cbd62f98dc57b4c0d2813541b0ad8b122a68a225068bf205f817622281367b4833d82dc15a13a60b30228bde23f888914acc8a2fb852a33160af16984e182ac2b628860a722f8c65828cbea2fc8e45827c8d2584609b8269a9267384f26bf609b82684f61429981826d9aa13f9a65825cc967e060931ab827e19c608f0c580f9822c24a098897181ece9a81e60873a68fc73788fc5536c76a53660830ed916d81fc0460129d1581ec736211599f697999e13f9af14bcd2f281e99e214499c181ec50a1439b9d4bcd99e6c485166bc52a349a923626792490e8d2f20e883be0ed92a181dc5a632584dd81cc03600e9d153facc263fa606f2c08a8e2d0606b4a389a64f96067027805d07aca5a0bc82fa07a8971818caf22cb605f20181c1816c1f607ac1ea01760572e18b9234160532db8d05813c44a35f8c263a1604b1eaa04712d9a95810dc42393603f2b28ace1e8603b29682fa25ca03724b805d80ccc8624c602f2a4891980acb7e31941c30da81c1809d7aa0c59909808cbd6129601f10c85e90aadc7e0aa41c30709c8f0da83aa0e982fa723601b7458e81071c1c6074805d805cb1270d836a0d68a460be83a62888152025805d804c3620d7a00f048810a0174e1f3778e1d802c1520824f570d68f960da8f560e960075dc9d2b39e9d2a39f600304e82697ffcc3a7fed0563d25ff71fa88497fcc3720e953472918a5a245528707589710e8d3460ee92850dac36a0bc83a17fbc17e4415c4f0da9c4d389cda61bb8e257facb167f9c35a0e15fe330e80f67f7cef2425584737e984639e5fdb25989d57f5cade39f5e3f0be9e3d076c1da0e95fd318a88497f3c9c22d15fc73a99fc57f2c62a3325fc77a58b427f0ca4229197e17a5cace2b288067a59fbf2018e797eec07e7a05fb72a789c62d252b72e38cc543bc35e24c8ae9255c1aa255839140fc3660e1494b2bd886a2524f1b0ef92b53b7cd667e74e2313684e61758df63a14dab32a8e2128bc4f2) (ReplayFast.packedGroup 6 0x43f95f546ac10e225945e57f91aa521545f348945e2a695f5521ca7a2bc95da40c9f1e57d545f3478d2273e95f546ae2aa225c10e105d5fe51e83b64f2432b8b1a1b624441932909e4d043c32a0438192105949d1c9c2b2729441729e91ae4698afe0ac873a0ce807e105949a34890328aa94850bbcd821fe82ee1c988960ce4f27228a1dd2e2d59240c9581064c2b21ce833a2e281920bb87fa225c83e11886f9064c2b21ce833a01f8b223c8945e49a926656595c635982de0d48dde1f2841659189e629c8b663c990060e488960648132898a27a4cb89de0e181a22b1897258f44170ac84152d9ceaa3118afe29c8d2228191aa2d9545f0ac873a7bc945d524ccaa88e545f0ee82b20ce807e887913651784164ca545f29e8afe34890328aa931540cc99e21a90322cb5287200883d105ca9a7c78f2e89a9c7d043c10e4d78416514949e1c587fa0ef883e18d92ad105d49e4d7832a1c08e060ef92ae105945e061942e332a2b21ea87366db44170ef92ae0b687023598b1a2a291ae469836637e87ee897879e526866227991027e790da43a828e410906640f88968188ac605d817e260898a0179286524410f105810e8af87161fe863620f42d325d897e22889dd043d3fa0ca95961c0a2be06182d204395c50b4c7ca0b4553b0a382c67e796450b4ce06332951632a87aa6db9bee20c9b9d043c70235982d22a2926649a8afe381836637e87ee897879e591863e1988d228959eb6580961a0c590da0618fa605d817e33295161b2805e32a87d20e3810e55781d25d84abb1858841105caba0ca83b68af871610593923818186332938232a87fa0fc93b21f387aa6e751ab24d8e192aec3b64e88d668af83b629e832a2bf8aba0a382c64fc8d2276f9f9e7219e4a31186fe26093d64378da204e863630ca2962444abb8af83b60ca8e060618176332938232a8aba4fca25e4ec87ca1ea9b9e2009392136a0452aec32a0ed938232a8e06332a2be87e8982267898a4f593ea228938205da24e4e48aba4ec84da8124abb40f87ee2b1a03e8259f0d1fcceaa4048afe32a8ab90cac32a59494ae1fc940a0ee933e468c2b27bc4f231fb836637e87a20ac873a2e2883e0569f161479f451fcc3b659444130288a290cac41277187f20ca8b160aca266735873a0ce8ae60d8807e3c8818e3a68e4e14e9c753c8c3620d782b20419d9e411889f0f5869d21bc99e4c547f346b91a62c582b28999cd61ce833a0d7836201f9d9e89b464354e819e4bd44137718411105c7f282e44133c89d764d7949e0ef92ae733945e51487020b68d662bc8b1a2a291aa46888be2c5a2c652689e68a094421f18e9a7d58de23938d1e2f9960243690de43a8fa64108c464199c461b386ca281a06231a8416104864221b898a2276283200a079800c8aa8a04f2375d8b16771a00245a916e4fe93a229e8d660b7a2be73393b20d487ca3a69f56378a07a3938d1e2f988024e4a2ce36990da43a8f224198392818819206a89824fa9c6a34f9f2d8b3c6fe8b2c63621460037719d760b4a2be0ed959673395c60d487ca7d5a07a3478802580955e4368f220e4819206a963e26f86368005e3b78e9df18b1ca9276e62c312d877975ddd764d7949e5218a8a2bc899e2cb906241c9dc65149602769cd1e7d55d777719d762a283b658695963a69f563789cae34796465808af621a9da575dd3fa4f58af229e899e2cb905e3118e9a7d58de272b8d1e75d93f18afdfae0eda2bb0ee928d8adc43a12b5ef70629ef5706c02a00b8201656dc1a6568a0270155cf32a95cd8ace25a52b62af66b88c269a5c6f2068dfa71b62ab0aca26171bc36671b588b633988a13f98a98a9c85e27b8a6143bc04e27d90ed8a8d3ca51ea29f0ec93058a6c9ea2c38de2055629742484b18a4ca3a294833d8a3c2e20a259a36bd99a21459b1d40eca3a29483412e2ca4240e48bb2b69c7e2988b8a22e628b6bd9b0a280992541aca3e41a628722a80e18a0c91a243a27f2f79d7d89ec3620d782b21d0833a01fa26d89dceba8725b5b6b39b5a1da9bd1411c35e0f886722e69c7d2d9c9e62bd9045040dd3e2d940ff03f800204062730d49f21073ca720735ef31d09ef189bc18e0ff91bb1ab869e3458671461c1ee71c5183460918601751b746d91ba017626b0ba81160cf62670d98f4d898c13e7c65cfb0ad9cf979dde767be510b0ac910970fc81670f465319490b187ecafe29e8b2e4178eaa4048d2287e625f2c483660b1838573adcea7e7625b32a942d895cafe21a97fd894c9c28938a3e2cf624f0788d0225e61d30be827a0174e230598e21432cbd643260af2ee83ed23bca3e23b58472079845230c4f22305fcf2c29fcd286caee87446e72fc8a19036c0da1b95f47325a0ad0fcc8127d143c70f183f11e0c3de1e061cf2a3a1cd80dcaa67175e6325e897622ca03512ec9ea12e57ff34897fe281416b2ba816a798624b1ab869e3458d5d891c3720e75eb32168b127ac522b48a8e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ca92f64b892ce21a9abb12d9ab97a6e03e18d9e9980fc7367074883828888180eceb22145df300f836277c60170d786717ecc15a1395f5b82486a17b5c1520805ecb2c48a2a73f94727ab5ec32de8b963315eb7878916578dca8e6019e368735e9b0ec933d435c8f6435888979dc37e2ba5e4b0b19e5277dca8e601a1ce778cbf27ab5dbf05c84e94adcb724ad5da71429a0975dcc8a13957770429f5949dd77649d5c273a6a2256e3ca4229186f5064cea61fb81922d05b8b1cd8636707510f0618cc923cc8f244350eb0d98dfa1e8464343a86416d2c9622ba54db2df8cbd43ac73604390ea3a994cb18a885143ac2c643a810e0a38e063328ea621187fa1fb94ca5368d2254393f232a87026e254db3818cca6e39c261c08caa4e050eb043828e3818d8a0b1983e1a286963a9885221187fa20087ee43a862a13794da53287024ec8dde76954cb5328dde55b54db6e29b766d29a8232a94d91bcca4229186f1532d59275d94c9769d3f24e09d7732a81cd73ec8aa0468915190c736190810e2c283860d886ae0249c1e14c818e0988ea62d15ceb14f8cc9190c736190583f2db8b8e35746430438b0a362964238183860d8835e43a903e1909c1d602cea62114643381838a362863618a861e063983e00a809201f8202892980a1a784aa2dc86721b786415ddc31a0c89775190dcea32a988a19087aa0e39b9d73dc31a6525ceb4b39ca70ec9381707cea6214593b14d8cc960fc15a07c84e60248b6e89257ff02486ad5d8c51e07c566b2fc9ed543ad45e43a5643043963b3a9a06d104cb121a4841154ecd823a0501b377925a406549b37d84e551ccbe62fa8a29517cb722e38cbd4cdc62a20f527764e8316600525b2c8a27148cc8aa24651ab3479fb1441cc8a13741f3056818d072c1ca07c51032c4841373f841143acbe635750676a89a72142998d3f0cb122ba4daf0ec933536acd2225241fb07e805d369c7ee2124bbf1fb9c652cbcb2e12c4b8b12d9aa11decb1a1ea84b61de4b1b3778b192cbdec205042f70d782f51decfc21de4b1b1ea8da929edbd26b3850670741eb1fb9e4d043c10e07a8a7e57f82b278a8af22c6882255e8d6629e8b2e41890720d69cd6583945e36986fe2efa2aa2a695da40c95f52c6c99e26995da778930529fc2e65e841eb043835a07a95fe4f29d9255e8d661c083be4c18f962e2810e07a93ca57f8a7e57683be4c1899e487921a0d68d8a06190b25388eba5838cca32a9e427074a7f04381ea57f93ca0d68a7e55e8d661c08b1a0ef93063e58b8b0a3921e48682c677c95f67e7960d2c6c35a42c960e2c69e9a57d4b1b1c08d6629e835a44083be43a9306419a06226295f273a8ac652d4a7f764810d233c98a57c489702483fe06341eb3e681ea22593fa565961a2a28702233828e3e6959635982c654e96465948af67699eb5233cf9a5658d660d69fea594a2567a69645225c8ce22582c60af93f2496925e283c3be8179329233c8960d683862c48a7d225cf9a0d688960a39e4a4f5958248c92361c08d660ef9f9e4c59df6587489727e89e629e8af22c68f9a7fa88963598a0e267903221a8b2e348905a418940a49e927641c87020b683be36b90424cf9f062339e4259a983d283d3d648c92360ef90fe4c5489727e8a7a2bc8b8a348959d07ac1ea4fe889659182c6499926a201a015225cf9a5658d661c08a8a2bd88960a3953a7ad9da659448973e6959635987022bd8a8a499926a0d69fea0e196522b297fe21988063d5835a20197a20da83a62918a5a29782fa0548e860179fda22541eb283910628381ea3479cfe29fd3f2496925e0ef90fe4ca4a0f07a8d223478a0e0af82a67d5940a49e92760ef8a7e4cf516f0d691aa70d4a0f07a8d227fa940a49e92760ef90fe4cf41eb3e681ea283916d494c1de72851ab0e98152874516f0d68386441c08e0b182a64fc925a49783be4ca8a7f3e59105283ca7a2b18b124fc959258090ea419a06229f898a4ca94b658e41eb29e8af207a9fea0a38a0e31190de417a06226089a62629fea023835a0a991aa580916a45b9df64a341eb29e8af23e6835a07a940a567870235996027ad90ea0a390668188a7e0e1898a4cf8ac652d964107aca7a2bc81ea0a39dbe7218c4626089a626290de0af82a646a960245a916e817928d46acf9a48092064bb958e077a03a72847f30ef92ed07aca7a2bc835a0e18ac61fca062269898a07a94b6495925243fc8063d541eb2608a7a3e6a06a4bb913644e93221c08d6622897fe21997a229181ea225c07e24347f329e8af23e6905e41897a231190720be82f228188661fc817605f889648092060174897580916a45b805d1fcca7a2258d665808da245a916e81a8c321fc93464e0807e51c489748092064bb89a61fc94ca0629471043c10e57f889646a90fe58354872459eca24450ff8aa95da43f8d1e5219cf657d54878aa95da43f8d1e29e8af22678b2e417901221a9e4a0a39e7543fca7a2bc9032) (ReplayFast.packedGroup 6 0x1f8c7e21cf88457a5c7ea211516f185883d1b3c54a1b3495722689552c6c8060d69e960e18a770af916d1f5ca762678b1a1f5a0617d2cea23a09f4a39e8dd633f8bda5dc62c337787aa8b063870a68ae676363831d183fe7b884a18dfca5e8be816a3a15c7b2a99e093ecc2e60ac874a3ec42eb0bf9c35045c2ea0459c798dedbee67785026a863773538bd637263731808f8a757a12d433c4e21f984e5398c26216f9fda2598b3680289d239890cd8dbcd6e3a0636b2f7888d8d9c93a23588718d8caa62d2635f13b8cc526bc95226b614f853876d8d6e35a01c807a64f635b63f80766716357343864d8d4cbce01c876d85dc06e85d80f53ddc14a0a181b23c18f758d3cbba1db63171aea3153decf623dea34b108801213163472b983ad73bc9c673b6343201a0793b5c0c68024d2b0d69cd521ec2762808d0e0a58ed634a41fb0a581fa21e633f09d82918cee326521d486277528b4d2928a4f1633760a88da6ef6333015803a063632f0148036063632b2c58c8239263272aa8aa2277492b24a897d4c5c8de4c5610784180fd85de1760f1632305984e98c7c4b2128a31b03284498c5dd62761a13a2d7864d5f8c2e63a88d6e5f8631305984d90e4c3520b787ca0e4630f2eb8c0e2378c398a3c8723fc8f517d9cbd28a354bb05a9f65503c2e61c99ca209190f94aed4ba4ae940d7ddc73a7dd630b2b9835e61663072a88b498c0c96e25d88b20804dcf2ac8dcd8bfc0ba15784218bec35a0e962f73788b063a58e49137cc9a13762172c5a2158bccd823a162ef0fa8d8213a8c9a39d626b37e8e7586bc8da21c479b1df879970ec21a70ea1ad4dacc9e13852bb4ae83b64da52bb53883ba82e92b97dddcd60aca1b20ce811271f5ebf7dd86a50bbc2b20bb4c4b3158c4a5dc50470d99045432caaa4325dbf2aba2693f2cc9e76f4e131b785c21df8e123f284e979ecb1679e42ab05f82a943cc48643c5e737af8e81556ca3e79c41a3068819e55662eb2069f158b9c43612b577718897758b8c04a015885e08089713b2cbee3b24f2726f8f25774c09677462df0249c0d55ac7ce55a62db37e83661e8986e8258a4e7c55f7b27b9f797dddf761a75c3b70e95d98b5d70a13f96c58b4dbea6a784fa6c25c3b26a9305227c3e22274ffb2ab9c3907ecf123fe41ef07b81f98b3ca5603862bf3fc90890bdc2a60bd4da33488da18accd821fe8e817b2cd5a0b19eca3915db71889db586cc742049585b29482ea616471f0ad833919bc71e19b51ab0f883d61a786a20a391a9774dd7e86c9dd1894e25204395e9866c366866416f61b816e13862a307395e5894cb26894629f01a86e72f1876d027c09e1b9443b10e80e18a5cfe63d8628f3ce876d8a1c2ca73f627b8289d7d895c6da39e5dcb3569dc9449c2c63569eca449625307395e9877c3b64ee5f932e58cc1759c0c60174a7329c9f91049c1260ae83391dcc71e1dc58072c2903d435c15624c4b230348201190c3663cb42c33f98f49073c1ce8778b221909f1e2a982b67048b0a2cf98062fc90d60cf82ea0ce885a0b09e8e4869c7d2c8c6422c895f5281c86a2814b2387781ce7cc8e961908b22348960d2c8e1de0739f323a58aa62c28b3e26086422c886fe0ac83420ba960e0ac921a4879ef6538a2aa32a894a5764b23894a1de0738b0a190a2668958a7255e95b23598b227596257073a1de7cc8e96190960d894e1de61481cd281ca722bd8a0577de28e0175c0f14981f16aec4ee79b541b704885a50641cf19081ce8774d573558d3e2e9566f2a789ba2ce501b3278931073c1ce4f24e272938e752bfca9e22889ba2434a33217966d073c1ce7948afd0fcc09624341cf07383f2389a29e2a295da57d957a35987028958a325834e270b19df5073c1ce28c8aff0e2a2a128cce963789d4e3558b0a3938ebe2909ab9073c1ce583477b3608e75073c38a2bf877a8a89c0e0c68caa57d81ce37795b11dec38a2bfa2a22c281862a294e256c87aa1de8d2257d477b32a8a3289487792bfde4a8a84a332bf8e2628c95f2248901a56c627313c99dd1ded5b255083521f3877961bd86e0d3626f2f58c652c6cafe2c641d7075805d887c43212961fb07484321888ec617b61e310ea285877c64257f477b3778afe1de41d7430843a04281d622c80e1874c79a76f83622ba5c0f06194e1190c642703810d536cb6a536492f218892e0a84c1b3068c65873c49e13284b1855d7621859e9e17c503b0ac873a3a6903982ec73a88d60930ac9ef289e503b2148b160ce838640e807e0968ae68559e6d284cb6a2844b67054a0392c8cb220d48dde2d9603f1488cc980ec0c6080564331f9e9a33152f71cd863680e464319096424bd810d7a6c7365325abb39d818642f52f72c2a03e4bd940a7178eb228e8a9e22093f24f5886a1cd862a18788464e09e7a4e487826ae93b14bde03e2c29e9a7178eb228e8a9e4bd604b0988b454bdc8821cd863618a861e79e88461e092f60ec93154bdc3b2)) (q (ReplayFast.packedGroup 6 0x216925e28792796e0c9da007593737e8b0a0d99f795f8c85a2e6873a70482b27af47ff72887fe082552b3a8a1f5549cd760bfa2a5405c75688d500f31b8bc632b9ce2838500b322a0e933ac42e18e4ce72b3a229282cce62d68ce924fcbb223689fd238c86a282893e405900a0c588e12c7c3be4ca4abf2c789222af900d371c692371551f5f694ff08a9751395c152395a00945fc73a45f50830f28c1242054c353099360c8976d530c31a0c597f950dcf96781538b1279f8e12c52f718da1294b1ddfa43f51ef47b9c3243f529b07394c147bd1ee43f92f653851ef43f9f2643f91ee19a8b26538938a4b192994e2ceb219a938a5f893414e2e06e53b88be44683b254994267c194224b5c86a1cd9b8147bd0fe77194e147ac61e21350ff7df938a44690fe50d83b65478f1e54a81ce53f50ff43f951e7f194e143fdf7e4e291ee47a83be53890fe4b55f7f7df943650394e17dfd85254791a286b5dab2c281914b4c5be18e52c744692c607392d170fc2e670f41db20981d974dc5be16ea2f9729dc9273054ef53894ee2a79d355f8cb26446937637681ce4e154ef2c9911a37694ee7f1941e07394e5446d11a538553b2089539446d11a7f1942e5f892ce76a9ca57ddc6368f55dab8f19119549d4327e593414b0c5a28c452837df92c626792c1478c90627751db4a0a1be4d0411704d9daa045833a0b8a065446d11a538a342545942e871911a53891e24769f75446d11a54961af0ee92d5540c06e86b511b8f890763a28d6e538911a540942e7ef88068db8c1647691e25dc8bda7f09dd9540d4e235b90763a28dd67f0942d446d502446a1c70ed93810c1c04a01683068a9550341d8e8a54092ca8b294e17d2c7fa211550341d8e8a5408dca446937e47591d23a28c5a8f99f69540df4a446937e87192ca8fa94e247591d235b90763a2a3e639e8df637ca3ee5409f2e2f68dd67f0a2bd8fbcd6e41d8e8a25383b2341942a3059fc237563eb446a1c64b28e8a8db937e8f9d4e2201a2bf0ec9429312cd6e2aa8c4a37561c753897e318d97e133cccf23f357e341da1c5446d5168f89076446a2be45fc2b2227511b53897e241d917e0eea23644662bf53897e241d942e0ee8f6a4b35f6b35ba36e7da8e797d2d0768af94e2200a3e235b8ab247691e27d262bf5458e8e538880241d8e8a548938247691e235b9f4a7f0a2bd45eda1e62b8576696514b45283b645e63e35488e8e54563df0ea83a62978ae67ef52bf0ec92bd8f6c08e0e163d70ec92d18afd5160ed942d41dc7365384f9f02a88da03d9fde310465715d80ba73281ae3c18f5d0f3cbb6234a2be21c40230f384ce3db8f9e41d802219563038c0820d8f3cde22ba63cb2f79ead8f0cd9a2378c418eed05631058df30380ba15d98dd83ec31e01980f921ecc0e30ea0fa73240270f3814a02a802507eca022f0827621e8caa07e637f41b8ce18c5c75e19c60ff30388da2f0a0fe73049ff01d89fd84ec2768c55fd730380ba8405f671ac867179cc8f6753df1e0505cff025888a73f9d7d72adf3227756e37d99089567cc0e637559b0229f29565cc0e84e559330f9fde03e558f3328cc62c58dea05550d3280807609d8d0e434558b3e59fed560caaa35d872e7cf557b2f488767cd83c555bcd821be54532ac875a0d253a35b896de1ae96a54bbcd6e7934793715881e37ea37d1e3c78e1e4525b35b9e7d481cd02480dfd679c502f318a3b93e8ceb22d149432a08d222504c93189884d281cd0239f47f31fc9579279cd4a3788e92753493332489311fccfa24e887f251489e60ed9595279d2024bb89e64bd959d279d2024bb8b0a72a9582376959a1fc9452064963a3a9956e5649fce2798afa348958a5638a06248925a40b52031fc94523e883b24e84f572aa8dd51fccfa24e89fc656587f220192024818f550bcc2f27fb4fa34809206562a3c2565a3ca3e894518f0e3c28f35df70a89df58f4da5a20d9aa18f3ca7e51463cb5659f323768e8a07395998f1ce8a7cc63c30eea0ba4bb63bf295890d8eecaaa24661af2eda1ad8edc37237e881e1e84b5f2d784258d2cc1231d857a8d24fab7589d1a7328b5a3ea58e36a49a4215d98c9637c42283e8c355d7d8e25d788da63757bf6ab88da5ef63b323699e58ebcbd632f63ab6fd9aa215e9a4d8e9c82607f8e862b78ae625f8a5a0eb63a35828e8e58362670cf848e0d060930739609614cb0a89998520aca0920e1470f1ae870d7c6c2b27c6630b39681568c28ae98e7d5fa21a95dd435d0d62ba4163058835a0815f1f7c7888554cd53650e87ca54c585b0b898598c2dc8225789316d2c3966d2586f0d9878a61b4a9b092839d230ca9a28b88c26964a9b66699d213e99710adca9a0ad9c123cb8b120ce8342022a30974cdf3a21c470f1c39d328d5639b0198bb22368a0221da2bf8af8c3d8e5dc9270a63931588ce18e3c2e68915c333788b160d69c323a58a3a2908a4639da38b05a9ca1543ccaa54360631f99f99) (ReplayFast.packedGroup 6 0x8d96ad0c9d6ba2d79d865b0807a59d832621c825a36548730c98b5e76196c201e967685396d219196ba3d08fb621c8d975ab850a311c55e44f48732b68a520e78ac228e8e662d084965b686fe2938a3a5b28dd63678d964a443272d79d865b0807a59d80ba3d18ef2597821e84940c303096b90c4c21a09380f623596c5030cb5e76196c201e8f423ed8f36758840e1bf83e6405870a1c19682362830a0c883260c4808e59780c25ab850a3b484a238183e627c88725b586a238583e25b39d662f59e0659d48732f69e45030c25a03084965b240c33d18ffe3cd9d621bf965a2789e2e36380a603080ba050900659d88be3119d6621c91aa21d5e0727c89ee02ea14e10996d22ff9f4d77cce1643f5d873d290563d18ef227a809676196ca29ba36a59788be01a80b20c880f9761c9ea0258c0e30e8c3622f8d9a7bf96d52d7c9ea2d789ea5af464727a86465afcbd22f196c286d96cd191c6463d48f3a27a8b5f1db83ee01e96c286d9db65ae46475af86be27a86467618f362d79e2e10996ca2d3876e01e806a5b08a6e5974b5f27a800202c876e8d3965e2f496ca29b96c11d8c0ba1628419191c6465ae464b759965d191d6be1af8a4e1bf8a5210386fa2b68ad627c89f61e886725ac8762191864a0058b5d759c07e27b89f60549d65779ddb65a785065a35db714584fe5b356875a1831e5985d3328e8ae926bc22624e89ad715cc1284b9c3f8a58ce16e0c3f603b5b7f84e8ee16d5e12e3d78f0606c5a6326a96113f0c9ea3f050271de88293fdcd8220a478b0f1924e6ec47871e2878526bd7562358ff640989ad694d8c66a39a3e22499c964ddf2e7bb584f236984d63cc8da21d47bf1ef9c291ecc70a1ec86b28c55113054824e25980d24444f172eb8c023c59e6a30e4f771618f754c5c23e4c5527f01e927d434cbca43458eb201a3dd55ec07a55e57572f0a365549c0565d54a672bc8a65491c4fa4914b670918b6527fcbca27f479b17487994ffc862549501b0c093fd05cc172406536b05c9369625c5fa5385893189a1555f8cc9687457570149df1549e2e20b954bf0429db54ffc11a87844130b1841135ccd72308a0ed110c4421be52f70c780f94a8cb1275f527f2f49d31498caa62ac8eb9497c9a232c5257025a1b680b9f29493cbc670a5247154814a856523b262932148ae06a4fe51fb2f1a0e10cfc31664a412b2ab812a0cf51834609a5215b9895460c56215798f144fc22a17f8f8a7379d5e70a8b4e8bf512b175a10d405c31a1c147e7340a3a5190c7e640542e748a82e6460912a19091fa48ea1f23a3810e0ed916144ad1fa49a464382e913e47e923a46082e6190914244c912a3a3810d190cd8a2dd864200e80560ac873a063a24a14c88523a283ba47f522b44f922a64d921548ac2e6362923a48aa252460523b883913d48bca4243d5213187a129226c89a52f520f79f889b2979c551d3c74e7b942e722682e64838d3248751732aa891544fc2e648348e335ba1c9226d13e226a0ba488489b49582e6484913e22688e249b4a872809949238d17244f82e648483b646c92221fa92f5226d17249389228838186794927e2c091e648e93fe4988caa22689862a188e144fc2e6484993648b917244f83be49b522f44f922e46c92460ee926d491d22e46c9b7e488522f0b99212015804a8e39c3e08242e70b9918247ea08147fc1ce49151fb4609b7e48751f34978d2249e42e748782e61d78b9a01682ee19c82b21c997e23a69c7611e873a46e51eb0ef919d46bda8e698850a65f518346b921e015804a201a2fa1cd883e18d861e08251536a89b0e13e9bed40cd0324484b87894918d213c3be4854307208829a0bfa3450b9c2e60c1884e40c91fe0c1821a0b9804a4609256213899a3c7875e2e480562e191ea13a915247e81a611291f147ac7523a8880247a51ff0c183be21351fb3a8a0568ac51f3015804a0828b922e189da34198a6624857a63a518335b8ea2459484f35b8f1e4858ea221391672aa87527cf484f3c783060868d6e48592560b9884e2018ea28db9fbe2b9918247f916600e8056012814248b899603a9b8208291f206987c65d55183015804a1ca82fe1be83ae444c5e208250330ef9159299ca6a40c484f0869eb50c1d21e1cf921e0c18ea23c782e644480560128a6644588068db884e8be9d360824a670ed91310c1d21e3a88a660c1873e18c43072e4875e015918213a873e2e48b763338d6e3a882e63c78b9a016952a21187fa879a2320c18aaa4a889ca6b09bc61da9b55460cea2200901718988492aec8022ae42e740582e646082b21d5875e0168b9a1ac86720ce848a1a7518377990174058f1e4489e060ee92150b9d0162ac8f1e0b9921644891fa549911f0ee918d1ffc13e318a2210b9cf1e0b9a1ee47f42e7405803a016805601282e687b911e0ee9e2a46042e700e805a015804a87b911e0ee91820b987fd405d0164875e073ec918d1b8c2e61b85ce335287463724a1f))) (q (q (ReplayFast.packedGroup 6 0x1a096b234383d20b596ae0f5845a2f396a25b48c122568f524128c6a3b249e35ae810224887aa030968e191869a5b589ea1efa1b65b08bca21586825ac8d0e0f4868e0f589f227b8a4e28e8d8a3749ee2349845a2f38c6a43196a25b48c1241449231ef80c25a394e244696da2488e0673a49233a690fd1efc0c25a386461a696d65ae82d65ab8ad62b096ce394851277c410304080c25a386461a696d61a096b2343868e5ad8ad62b687a60b596ae0f58a4e2948ac21ef848a11690f259796a21ae8f0a55d9d3e3948f5a2f3895a5b447bf030968e191868e5ad869a5b58a4e28e87bd040c0c25a386461a396b61a696d62938a3a04087bf5b28dd236680c25a386461a396b62b58ada1a087a65ac8a4e29482b24ed832259784565a886f61ae9571040c0c25a386461a696d627a96ba38596ce86d96c22f288562fb8e061a096b234383d21a396b60f5845a2f396a25b48cc23c28c1231a81011ecc95a1588d2d0d2ca5228e8349192c9ea2928a3a42489150b5c2d659780c25a3864a1a69682019844e11d847e5a896b65b280b230387b25b088da4bd8ee275884261ae86865ac47b302c80c25a3869a5a0806627a9d0e22f86864bd9b7e5ac464b0b580c25a389ea5b5864a113847611f96a25ad96ca2ec8d9a42496ca303965e02c80c25a396c22368c3e4219d6210986ba1a096b1192c0c25a3864a11d96b5192c2d6597968201980c25a389ea0c7844e11f96a25b280b23038bb2366a39a5b09d0e22f95910b5c0c211e968d030c0c25ad82d612382d65ae89225b28bba19284ee0f985421ec87be38189e259d9d662de8b9632f49e303096b60b5864a0f985421ec89225b296ae3f48f3675889da11a96a1276cc0e8bf49b72ee89b1248c2d6030849a5ad46472b69ed90b5c2d619196ae03084925ad42d759796ca0c996ca597806a3f48f4a4158bba24896c60b589b5248d65e01a8fd23d2905619196ae19280c25ad853a5b3a30e41d42d75b2892259782d608796750b5d6ca248821a0b59fd9248c0c25ad965e01a86465ab8fd23d18ef20c980f602c9075191d65e19196c608f806a3f48f3a3e1864a13b860d191d65e01a8fd23ce8f8627883265b2892259d8222191864a13b855e17f4923278892222f82d6259824e276492359789e20c989225b249e3597806a3f48f463bc831259d82d609389e27f696ca597892301a8fd23cd9d6224849e301a8fd23d18ef20c496763d290562eea1325b491125a889b33038c390b5d65e01a83e640596ae3f48f463d28ef241582d626c96ca2ee83260c49676129911226de1325b449b35ab89b226d492324896d1191c6465a849b701a8fd23d18ef203096b611b96a202c823603d49b322f96ae03096b626c96d230589b61d1a26d26dc64a0f9854126cc06a3f48f36758892303096b6248895b158a1450b5c06a3f48f4a4158f4640a8ef22c9965a27889ea5b182d65b2895a22f88d643896c1256c0c25ad823e01a8fd23d18ef203d80b2248c46e5a842d708f806a2ee88de0c48c3a31089b203d80fe26d8c023028c062a289220b58a364078959405d65e03096b6124845e5b296a2303806a3f48f4a4158bba0c98c393f4c64a13b9dad2f3cc1640548733cea34d1ebdca61db432727a8325192c0c25ad864a11796a212496ca44f965e1eb8bce01a876e3cd9d6273085463d18ef202c8fd218e821a098887203d513f19280c212396b541dc45e5a84fd319280c25ad8ad6293882e20e8e791ebd6d603096b62b68ac27a3464b5ab96ba14280c241d96b5191c0c211b96b5030c0c25a887ae3f4864a11c965e0c88645405c9f227b8bd67d3464b5ab83da405967608d8649405c22211c965d3f4c7ae5ab96ba14296ca2ee83ee3ce8f8603096a20f68fd25979d6659d822a18347b327a807a1ec4fd31eb86fe0f980e612c47b386d96c11ebc0c25a883da27c89ee1eb96d23098462597806a1ec8c7e2e98baa2f58be61db96ca5b58f423668fb60c887111ecc0c25a8846603096a2118965e01a96ba76d9dae3d09d723f48fb65b389f227d96ca40596c244f96d63668e1685287b25ac513f27a9669405c0c25a887ae5b48462597806a5ae9db676b8f463ff96ce23697565b1911259d8ed302a8e27087a175365c21e03d47af03096a211884665b28c021eb4b5f2b58e2521cc8de5b147af2ee89ea597806a8d38f4a4158c3630e8d9a22f88da5b59f025b04647597806a5ab86fe0f984b21eb96ce8a7850e3d186463bc80a603b47af03096a2308806a27aa1b62f596c22f4876e3d08f463ed8ef21c480fe362a0a5191c6fe0f99dae3d08f3a3ed8f861c185fe1ac85464e2432722f88da7c196c10c4c0aa08880f5030c9ea5af8b5e3d18ef23d08fd219189f227d8a3a76196c201e80c21ac86ba5ac83e219c875e5ae8326759965e02ca1260c4887216d832208e80fa5b188be1eb84ee76d863a332883638089dd21ccb5e3d18ef276196c201e80c21ae96b20f88326759965e02ca126) (ReplayFast.packedGroup 6 0x1b3c2da1f087025808d666dd90da20b8fa61b39b0d2e2c6327c986327778b8a18c8de25ca8b163938e4a2f9912e7b08cc642f8b9275490f60d7836251da2a251f9d9e0ac9f0944bd49e8a8818651f4b8b18c8b8a4d58d4a44b535780d96252e2c63280d949d1d5d43e516942a4418b8918cc6321d59f3252747574d586327cc8756589d62e532c1ce593475757e8756532535718c9f3257f52fb2ac99ad18cd2fa4d59fae18c95fb33295166fb46331cd86314d5e0027f59bee7a68cc94d4cd6e8c996254d3d3524d5886a4d352fb4be95fa57f52fb4a2a06e4be9e1e7c1a0194bed2fa3a7e06e2c29e1e7c18e9e6ef81ce8e752fb4ee83b24be5fb773189d26f455fb7eda06e7c195de6efa25251955df7eda06e3af9f062a89bbe57795ee21a95f9806d4666ef60070c79b75800dcb67f8cb0a8125fd781b9e1e7c19bbe7a6950f7f8950e21a9fd65875fe34f9948e0ec931d7f5ccaa543886a53b5fbf150a21a766cfca766551754596517d3cbae56755177d3951556dd5b689494554d2e2524d25467519946956ed5aa56d8d2256e5f9713b9c62394949a2305f8f01f8b2d7d3ccaa58b4d8713b9f7a7d3444336184417dfd40a32a93e57ded60e32a95e97d3ccca6525f3f576886a57a483320c88366ba502b6fd902a6365f0331d80b2304857a7bfc4c210841fb01d81f97b9cc1e3195edb4208f617adcbd21db5ea3304a391798ca2e79849af01b89ad63ccbb663c42570959fd9388ce163884e033a58e0137fc06a0de466737f86655d5c06e5d55e7f02588f176cc5be0959db1563c17a56348bb0b988b95b8c0725b84117216811579ac55e8dc46570528655791cbba7f549432618941525c952511c59271541a3068944606994951e4c3721e45d2b217886248f507741d9d2978ad6663f75e2735d87223745e0782d907d77cc9720b95dd77548cc1071c2e60715db72fa8911761c12e12956af20987e60da82e65ab47e720987e607f8a5e0ea5d7336088226df5d3f37da3216dfce826df8e85729d0f632d9d15533d8ae5339a59720c81e71943cf30083cd3f7cd020b98fdd717d7727ba5b8b340a2e96dfcde23ae564b129a16a12b4a072008a05543d50e59259af35b9627813a1d5578c2d2275548b2b18ade39253df6db850e66e4c932008c911cac72a3a89f49490c6c6392523f25f82e52c7cd6e3a14a0f66b9626283948a0ed83ba4f782b27bc9329283d5e266b96262019e2a4f78a0e05f8b1d283d24266b962648f880678a8a0e4f759af66b95e1665cdfa66559af66b9fc652259af66b93de7cc8ea657859af57883b26e29329665c3722079e7e52e9c655b0c81e37e835a2c29c36226a2fa2948169354c1363544fa32c18fa1011c0360118ab22aa81414ebda7615d98b5252c99e25251af46b96c213f93ad5b0d6c2672541b05f81362ab9e26506a001661c55e76589d965ac06a643c0b23039fe15d9d7da13f97a95b6d87e666855265c56d764984f264456d36a6856e6284f9f01b8f9d5b3d1de18256cb12188515b1cb4e2d48ce15b0d1ae13d99a54ebda8e13c9af9419d0664eba2726c353af4eb84f666c4a2f217886225b82e5230c8c228b96c213d851266156c366b850665a4a2f2308a2e145a2ad5afc15a5aecec65268e4d5adc4822144de701e8bd28534d3b34e99ba69d84f26ba4d3b34e9a56142996d34ec4fe13d99952c3cb0e3798d3a39256b31579a115abc1e672356a32c19d32717568f5a383160c697ad5a3d7660c8990d1becd7677586f9197cb6a197522f33f8d7e8ba4f5735b8f55380d22e38056470d082e246e556b78789d1411c69e46e83860109045199c6663464d532ab8d5154cc02a1cd863610193893a4cde23a48e4d4a2d28a59183be0ec9475512d53251287c61f49455512d56a51254bb29394b95a0cb1671856770d69e3e7a88651597ca4e7208d69596c7527b88dc9591d28a4c083b64a95593059820955dc966274557303b83f685153db2daa1714edd61a21a96454e3c24a80252f71d18dd5239cbde2398a623198a9622351ab02592a11e6c3de1e6a1950e6c0ce0e6513f0c8938d438caaa24350c70b9a006341487f13e8222154924621f860541fc54223091191ddd80e5ec87765fc507737c8df63f7a019414cbae31b8c3685f8cdd412cbf65dc502b3fa9a4d407c5761619a49405cbee8084fd389694213c2c9c22314e17173a31134bc3160a74d27171a3110c9c5620c94a8b15b860528dd7425d18d9a5c043d315883d127bcfb63d6455b156a141278c6de192492322f89fd1efcc022ec8d9a30d464b30985de11243d31ae8327304841d0b5c6ba1074103155a135030c0c25a383fe030968e191869a5b586825ac8d0e1a396b65ae82d65ab83d627a81021efa1b65b08bca24887aa0c99d66122845659d96ca5a889da3668f5241f8d250c9c9e2030968e191868e5ad869a5b5965e0f496ca1928d9a0c982b20c893d90f4c0c25a386461a696d627a87be86d96c22f28856)) (q (ReplayFast.packedGroup 6 0x3cad4f626295053b4d23a4c74d636fb9be22eb9b0e60a8d6222f8e926368222834887e6939aa205685263ca9bf684c91de2a24e936fb9be22eb9b0e0248152093818e1499aa231c8da269391126fda13230085562759086253a37d368c54a3038c3a4158f79358dbe2028a336277818653a48eb6c3982a6fb8b2623a9bd208f8af235898da21f9aa21498c62548810e53d4d63358889705488952bcc0a22e29bbe24e94e6061931123adb0e024982a2c99e7e6ef806e35889de22f88ea63683123b89d1a4918af123acb2660a89de22f9e7e6ef806e7f69bf623a80b22568f5e3bc80fa0ef80f5358c18612188525384af37039aa123ac45a693414f256a2967a840af60a9bee07d8b266778bc602b9b0e14391fa3d28eda41588ea22f814e6f88c3a310810e832414f01a850e2f1814e6f4893708f9d59053c06a14391fa3d18ef222f831263681523cd9d1a2c997265cb89820939e7e6ef927e55e8af224d8a6a286905a41890727f69bf64038d626a88102155814e7c89099358cc3201a850e47e8f463bc88be0c498da3cd9d625ca895a4039a4e30880d217182021328c5e3188f9a0bf9ee65828d6236848eb60a81f602b88e9365c32203f48eb6779b0e6fb850e47e8f3a3e188ea6c3850e2f1806a365821a7564d9722081f52f7c2367564a8b0888a8923adb0e6f4823e18340af6fb99de02b85026a8815a13b9f466fd8bc660a8b262f788be3659bd2098976202380966549bbe23a9be2373d6e284c48eb09897620569f466fd88ea275894e373936a860863a25f84927a59c19373cc6e15185a216698da7159a4d365c8be1409aa205684ee7d19bf62f1806a2608d9663680aa08980f63b88ef6758905684ba13269384666f84d970569f460929c2e1688c9e7c38e552f7cb262f79bd209889dd32ccf3a8a74bdf0569f460f7898228b8bde6ef809622288865d88b6e13894be0aa4bdf2e29bee24e961102bd9de2f1982a01a8b262f79bd209891fa02b8f463d29e7e3bc90566f88cb222fa1326fd825663680aa3654cb36f488832c989dd02dcc0233640af6ef9bd20988bc660a8b260f18f463d28ef241589de22f80ae023995202d9be284c9bf60958ed263640b711984926939b7602ca0f902bdbbe6f482622c9982a2f183c63d2905627788be55e8a1a4168a6a27588a25c9972e2209be22458aae32ca17602b80b64108c0630e4cb36f4826208798da05483be063862a4f248830f18f463bc806a32ca17602c888132cc88202c83be03e4bdf677919a6ef80962608bc660a806a47e8f463d28ef23b6905632c8dce2f78bf26f89bfa237a3c23a49b75373c09660a9eae75f88be2a480f602980aa02c98da693846616b8eb64e34cb308689a65d88dce32c519b6778bc660a806a7ce97552d4d19a1818f8a3e0908e74684c62d48b5a30e519b15291331159a4d44bc25611898da6938f2f3ea8f360f14523148a03e79ea076441918675d4e9f415a1326fd4dcf31c9aa121bc86e4c7426709989dd33ccbea7ab4b8b23788d66f8a3ca6ef4b473318c8a41948831199a4d1d5c8be12584626f889b6693466b1af9e2d07dc66a2c281f67948ebe2d18a460939ca280087551e4c15a0d341f719a81f6220a0621e49e1e1d54b3b5ca9e7a5388cca7de9bed220cb3a72d866a7879fb607d866a1e4972a2208e9e51e48832c288812cec1f619a87922c28b8a2ce81f619a8b8a1e487577cc8b0a81b8b427c18aa21d54b8b1e49f325ca9e1e18aa06e7c19e7a6ef8cca5439bed2ced66e08381a663649e737e8e7e793895e2908b39220e30635b90211e4cb0a5ca879119ac1f648381f6220818607d888271b89e64a283663cb866a6369c1a8aa9f1e6ef93b658b466b279928a2e2912e4aa866a35b875a373913237ea19a7ba8cfa33c512f08b821e6f4982a04f89dd279de9a220d72a79e95f918cc4ee063439f35f844907dc632220835a2c283860238ebe291839e0549d8a093818e13b8a9e55d9bf670d972a7ed9b4a07d81fe2539f327a0982a7f0a38637da3226a88c762799b0e14c853a6779bee7c091fa6938f36112906e2ff8cd9279c23627992d940ac17e747488318c888257f4e93124848e11d845e6f8982a6779a4e2eea0e27fe89b5350cde22c59b492e2c9d66f4962e4cb898e58f48838d088067f495f9069c1a654f819e06a92fd069d2a651b81a650e47576ef8d4251946cf200884919ad332073931918cc6322e286ce1d5866a2204d4335083b289495de4c2488318c8b8a1b387563a488813a7e09257a4e933a7a25257b4d434ee81ce4f348832c1a06e786888280647571d58b164a28de27bb8e923928c7e3509c451d5d4768948ab51b3c6321d586cd279c54a154855640a47578bd8b067098be65908e011b3c6322e287562799f563478b16709a07a771a28253293e258c954e56186ce6a89106322817a13a47577d58b167098be63479dc68a08de281e972a4d6919e466944e50f875672997e26a886ce27994a1) (ReplayFast.packedGroup 6 0x41784c64048c7a25141034789be22ee810222f88f684c9bbe4228f3a58a410315591e26f889ce566894e6ef9c5a0b0962903cd72a60a810214e80f20248bee113847642f9a4e6dd9bf60ca9bd20fd824a4688622636832216493910fddbf66938092703818e6a8a3aa0548c766368952715432b14e826223140f3040982a677806a0ca9bd203c9be22378bba0fd821a09298da02aa18603d43f703c832a6f4810214e972a8cca32e21b89120258bea49592a279b88a63209dee33340f30ca9bd260a99de01a810214e972a2f59cf242f80be7b087ba5638b166fd8a2e3219d526a8835e0df995208e83160fd824a7fb98da25d80a62548586052961606c88be3bf8eea03c43f72c9886e063922a0258aae23b890d0cad9de040853a2c9826227789d673c8b160ca90be2f99c510cad82a01a88be228972a1489cf22c5832a6f8853a0fd8be68289bfa3929bbe2b782d2054818e02399522cee3527cd893d0fddcf22c588a214e972a5638cc60639d5224a802a02380960d682024d1812a18792890cac53a5ca8bd642f80be6fd9d520df84666549a4e8ea831602ca1460fd80f9040d82a0408b3a0868b462d68b8a0ca9ce92e2cb466f4982a0868b5a6f888de46880a26ef806e2ed990e693845235898292d6cbee14f9b0e1169a4e42f9bf62d4c95a1589d952d1d1a22fb853e6c3982a09398da2d19be242f9bf62d480a2424a2c63324b5360a9bbe8cd82712d1cbee14f8486116852a42f9b76214a3aa17b913d2cecbee024853e249d72a231d58e063427301b8bb6099c3127f7a131040d82a5ca99de01a8102086817e05d81860999bd22319be22378bba6439a4e0f68272244885a86d8bea49592a229688a622a8a3271f82ca8a19d520a28d162e942732319be2040821a60a99de01a817e06182666f488de2ee990e6938cf26ef827224998da4029065231c10205f81860998bd62318b462f59bd233190be3219f0e3ca48c72f5810205f81860998176677982a5caa3ca6ef8926419a19e3229d7633383662c58dee2ba88c605c49272f4821a6c3875701a9d59099c21a60a9b0e677806a09398da0999be22ee82722fa9f2a22f831242f8e9e3bd42736778bba60a80aa6c3806a6efa3360c4a1763b88ef64199d6241589da84c9a4e10a9bf5099d9de6c38bd679f8cc642f9bbe3229bf62f49aa2419a15e839410360a9b0e677806a5ca81026f4823e0999be22378bba6439a4e0f68b3a244885a025a1b62fa92562c488a622888aa71f9d522e98b0e333817a28ca28634490ed099db0e6778bd62ce826622f8bd66f4823e314827242f8d4606287566ef885a75f8b0e44d9c411d5cb165caa17602980aa44d913a71f98da77b816909cdbd208f8bd65ca8a2e44d8ed24b39f0e2b18ae27299d55040d82a6c399de01a8b260409be22ee89de22f876e2ee806a3d18f4a3bc90560c4a1326369fda6fd41036779b0e2f58102099c4ee2d1410379f9bbe2f48b2627788be260806a329a0e255e927e3cd8f462bb8a1a7589d1a3bc905e0c4901263689467f689266fd81022569aa269385c686740af07d80ae09c847a6779bee2c982662d4807e09697626a885022f187564228f3a0fb4b536f4825a21b426701f825a5d89aa21408bc62209be209988be23d9bbe44b83c66fd8a6b3d2905684c4883241826509cc0ae07d82726fb8b262209bd229a848a6f8813a0289bbe24ea09d29adbee6c3807e7039aa24548c7229a88be1229be22eb8da244c4a6b2c98b3a220db0e01f825e7039aa2454888222f89063a49be2636814a08a8b51220c25e27742736fb9b0e677850e02b81f609c81860979bd204e94ea26794f509cdbee6c399de14380ae07d888209c9bd229a94f626992cd29adbee6779b0e143888222f9bd20c39bbe82c811a6f8854229a98da08ca0d23b49a4e71a8c26172844a32583ea8864a6b6c3850e6f4830e6efa0b26f8824229a9bf6175912a2d99ff64c14a6b1439ffd0c3c93a49f427322f850e2f197265cb898223d89066ef9be201e83c655e8f423d28a6a2868f123b69056416906230e8c4241c8b5a3018c0a32b90427218a720c382720a448832208b3b6f4886f21b88eb2699a6102bc1f602b88ea11f83d660a9bee2c98b3a2e28262244885a4248a9248c82a92e2dbee11f9be214c80925d8818e6a88152636844e693857683f9bbe2fe80924a8818e0d890ba0e14b3b2ce821a098824a6f498da02a8b892cec532024818e05498da02a89de6f482262e248eb02b81f602483d660a9bee23a84ee45481f23e39be22eb8f7a42688be88c8b3a244941a4249f7e0b1841280199512cec21a0569b0e09398da4669bf68258c9617484e62128b39466e13215b96cd426dbee6f880a28cd961232a961d3decb163de4f8f454809213b81f212191a23584f7b88596bd358db7621483224f24b8b0288b8a6ef806e83197552bcc32203b8ef23e3860923adb0e60a9bee2c988ea3589bd208f8af224490922a48eb63b48186))))) (q (q (ReplayFast.packedGroup 3 0x7c818e419815263682324b342c303c81026f499de6c3807e13b852e05e9aa20b09be22ee886e22f832a6ef885a86d8bea4a888c61ee9a4d231c54a14847bb0f680ca71f82ca0e145232ee8c0e26d90864229d623ce84220fdc00270a432b6c3807a49f89a675642c314b9aa213b886e22fa0b26ef8472051854a693414758a927e3ce89a684f41036779b0e01f8ca62c98982097832a07c818e6a89066051815204098da6fd855242f89de332a0a222f82c10cacb26097898232984ee14b9aa20409bf67f689de63688be23d855205282c36ef962a55e927e3cd8aee2869d1a) (ReplayFast.packedGroup 2 0x919986636414703c810214f8bee01f8925040c0f20b0813a03c82c209198da06181026f499de6c3959a6ef832a46f9be223487ba6a8906615481451eee19e10a85467919a4d0cac246636818605d821a5ca9bf6332832a79e9d750cadb0e6a8906683642c303c81026f49b0e01f82c2)) (ReplayFast.packedGroup 1 0x3cdcae42440af07d80ae5ca810214e80f201f825a063815e0d89cf22c5a3cd040c0f26c3810212284566f89a4e051821a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14315832778760),(6,64326293),(7,14317174956040),(8,276136600306751655651071498),(9,7009926146103710212),(17,17140317757577),(39,32935873173),(40,52529829),(43,67174460),(45,25166254494286),(47,31871062700),(48,55399466),(54,34425360023),(60,17626208766629),(63,18151611834377),(67,30098387533),(69,3627838087874552458),(73,48312965),(74,13833189533829),(83,3912760048242185),(85,33612211339),(88,14177053777542),(90,8812546560177295),(91,4511847916955588779),(92,54105771),(100,30256759483),(101,24756356436582),(102,8811239545853579),(104,4474830789428650511),(105,7261198185209871),(111,49152838190),(112,6838846670840452),(113,3717134510257938052),(114,3735817411837107844),(115,8812358572575),(117,1912739254832059454596),(118,45956753),(121,3500961729889246852),(122,34424324795),(123,3735818307338051204),(124,23130349700),(126,2111524470667882517),(131,14179607584911),(132,17074569464008),(148,4295322396700806281),(149,16454074589839),(153,1025689331325967536644),(156,2003297550698028553),(161,20493313791503),(162,12252775786643),(166,34425368223),(168,6836921314907270),(170,14663329325702),(171,2125489689980095513754),(173,14663335101593),(178,7507624615810182),(180,8389301556027534),(181,10351222444547111),(185,105667),(186,49901215),(187,50687641),(188,6836922120741510),(189,93843),(193,34407792270),(195,3840672517085221),(196,9293628614382084),(201,20218438509095),(206,24736245896),(207,3753197520692457993),(210,28368253576),(211,7755016348718730),(218,49888915),(219,21380014731),(221,6838640511356036),(222,20080191621636),(228,19661703626254),(230,6732192562617994),(231,16998184078982),(232,7894102416891962),(241,39209687077),(243,2165640512876349956),(244,10351840919839271),(250,67204791),(251,39217813541),(252,7614145052086405),(253,20079520532999),(254,10384339718376452),(260,55931557),(261,30115183768),(262,20210785996294),(263,20217230548007),(264,20217228447238),(265,20217230544390),(266,32123213479),(270,6979101507784839),(272,8140671397224086),(274,15829952974470),(302,16933632445590),(303,49903282),(304,20287171644462),(305,10492233332577802),(306,16036111404687),(307,10492234943714826),(310,12805221734026),(311,17273598859435),(312,16103756617354),(313,16105367230090),(314,16105367754378),(328,3699313057222181),(330,62215845),(339,25166254465575),(342,10351223251427879),(357,9024618899032796),(396,19363596333),(400,17618139176593),(401,108180),(402,16449638321798),(403,21043474884114),(404,8914999500674182),(405,3591766132924431),(407,17350658477780),(409,33081648827),(410,10351429409852934),(411,48050824),(412,16655125669522),(414,219935),(433,4566420599288202402),(435,34410422447),(436,10351841726713381),(440,33471413913),(441,39220169220),(442,13081444705446),(443,195449),(444,14937676148402),(446,4620463720179527334),(451,2165848316537745426),(455,28636689032),(457,50672264),(458,65372855),(460,17625667169945),(467,14869351181457),(469,3521810378530825),(472,20211996053007),(475,39217809924),(476,29039080084),(477,3429010235613804040),(478,34425396407),(480,25684435627),(481,7755020111804075),(482,5268521353663760900),(483,7755020110751403),(484,15146516306091),(485,25550480554),(486,310080955790626680631388362378),(491,1895033447044616708),(492,3908838472032265),(493,17349448419500),(495,24754744250937),(501,2310247731867973165),(504,17625656948407),(505,54353567),(508,93238),(511,33473005209),(515,49114783),(524,9055672137183280),(531,15419385590289),(539,26881344081),(540,52775111172),(541,11406619797654020),(542,3701240691969551),(543,7497010912777),(544,16041757729417),(545,28506688132),(546,30654171780),(547,15696547383940),(548,3029438581263),(549,43327631),(550,62486175),(551,48318100),(558,2272847892889711742084),(560,16241463478317),(563,14182007480909),(568,34425108143),(569,2273154982782281526404),(570,26869015057),(572,31327619716),(574,32132126375),(580,15970888681608),(583,34425393895),(584,22292118931989),(586,16386830994574),(587,7297136859622022),(588,32132142730),(589,1804293158257037828),(591,11407790846519817),(592,4406372997044809),(594,4088821907233353),(597,520199608588817691063318),(598,20218437193225),(619,3912966614556169),(620,24753130737703),(621,24753123380773),(630,20217631886863),(632,16449637535366),(633,4619617648268639419),(635,160551),(639,22280832846357),(641,17625794839215),(642,49152826414),(643,55617612),(644,31059970709),(647,33471395924),(648,29046966420),(649,127701),(650,16797136160916),(651,62496963),(652,7085755747341444),(653,4403832719413408364),(665,4511584128113225),(666,20149732427848),(667,31328406153),(668,6777926045398510136),(669,13357122403989),(670,4620003846742122541),(671,50675353),(673,4256613390003505724),(674,10703683565133321),(678,12184728448145),(685,8741143252119672),(686,17618138390189),(687,1127200186143294134810),(700,1028547912518601732),(703,15489718126728),(704,59091651),(707,34426185429),(710,17618274960543),(711,33619827902),(712,6133578140294794),(715,2143431678293348262020),(718,4123796350183945),(724,7634448818185),(725,21041730053650),(727,67230931),(729,23395376777),(737,13426109251705),(751,34422227643),(755,16455825729186),(759,3521810378527236),(774,4475784486135107734),(775,8671395412546198),(784,48349893192),(785,1727063133527556),(786,4620534434000105634),(804,17618138390161),(812,52776159753),(818,66181804),(820,59091664),(825,34426181787),(826,6767998907010704),(828,62230725),(838,17212950832818),(841,12804953034383),(842,66403993),(843,18977855377924),(844,65372859),(846,6486041952284717),(848,4565045931241455247),(852,15970754441873),(853,8918513877615778),(858,8777913827689634),(860,9024341457063577),(865,8879675785894420),(869,18151620485129),(873,34410428080),(874,2256064555841002057),(875,4547519636010188313),(881,4620463863264015013),(882,17625670340792),(883,2003299475251284501),(886,65389249),(889,7637133183503),(895,20080191621641),(896,66444513),(900,25682597543),(901,13150429730447),(903,6849983638758520891),(904,16930000950927),(905,1299467442983801350),(913,34426185964),(917,14179611254927),(920,9058835822371471),(922,2033040360812197000342),(938,213885),(941,8177645703238280),(943,67224280),(944,39338662956),(945,62223531),(946,62248101),(947,34022746348),(948,14175565029904),(949,14179603914377),(950,208749),(951,2310249382204698132),(954,203529),(956,207625),(958,199439),(961,207631),(962,7930732319941256),(963,201493),(964,204565),(965,4370504658227244),(966,4545197467452587033),(967,127713),(968,50689689),(969,27835835019),(971,2430751112710671),(972,204577),(974,201509),(975,156453),(979,57750681),(981,17625667179192),(985,16309915047562),(986,8774264967213713),(988,59061396),(989,2002345645007969798),(990,17626205083819),(991,213805),(997,41755271),(998,50687647),(999,4229349460942345),(1000,34016174273),(1001,211767),(1002,26737793322511),(1004,65355417),(1005,204601),(1006,161567),(1008,33610372250),(1009,67238636),(1010,27295046827),(1011,8777776389260450),(1012,6062586482415646),(1013,199487),(1014,20905635635756),(1015,16662251265698),(1016,204607),(1017,208751),(1018,32125832847),(1020,201541),(1021,8703759729908894),(1022,15969948371097),(1023,207685),(1024,208709),(1025,7498148007314492438),(1027,4370504642218505),(1029,16317298068616),(1030,27025808519),(1031,8385296055686671),(1032,4620356520486739643),(1033,2365695228162574212254),(1034,6836920776987782),(1035,17139119787144),(1036,13426107687009),(1037,33474581137),(1038,66421401),(1039,57767572),(1041,3969724634148972676),(1042,8848144587115170),(1043,34426182846),(1044,4229767169887278),(1045,208745),(1049,9019316742717485),(1050,26749511816),(1051,199535),(1053,9022893383573154),(1054,201581),(1055,8315629300941372),(1056,7335878853892539431),(1059,203625),(1060,55675557),(1064,12530075127439),(1066,17626208790753),(1067,3447165995216348298),(1068,66401428),(1070,51726997),(1071,32140282028),(1072,6838365632402564),(1073,2365496931657792978082),(1074,9024342274187465),(1075,8246431608559242),(1076,8536936703509),(1077,8812202962820250),(1080,8775229331048584),(1081,17139119786120),(1082,49903274),(1084,8671391777107093),(1085,34426186990),(1086,23123271305),(1087,33868019756),(1088,32805046932),(1089,16311526185131),(1090,56701590),(1091,66181777),(1092,32132910735),(1094,45154860),(1095,13426109235729),(1097,129749),(1106,6062934520283692),(1108,4620001647718856749),(1113,17625670849217),(1115,13288408702637),(1116,8776878598490248),(1118,3176526907431739439),(1119,50677401),(1120,4295741783590068783),(1121,16383070527115),(1128,78481),(1130,59882181),(1131,7330466882428973),(1133,2327141174671534258206),(1134,6556962062936210),(1135,32140284588),(1142,6062590115496492),(1143,185137),(1144,16041757712521),(1146,7894720860140049),(1147,30244141100),(1148,17345813475957),(1150,20080728492553),(1151,7894716857499679),(1152,17624184224910),(1153,17620019011214),(1155,67204767),(1156,50691247),(1163,60651183),(1167,16382399448718),(1168,1211263845116600739005602),(1171,20080728492548),(1172,27824827537),(1174,34425108127),(1175,3359274727278951815185),(1176,17694785372313),(1181,8316176096614425),(1184,7048713520587308),(1185,25952346287),(1186,15418974089360),(1188,8741138687139960),(1190,1681756699178783234079),(1192,30659676804),(1197,63822508),(1198,7893279663741996),(1199,3284682143588957721),(1200,12805624387215),(1201,3500856176772708396),(1204,8422282870464655),(1205,2364720862934015971896),(1211,34425109691),(1212,8316592178887725),(1213,17625670865112),(1214,17626074307225),(1221,7046784136536585),(1229,25953923245),(1233,15969947823752),(1234,6766277553091096),(1235,3826100236524469272),(1236,9024550045328016),(1240,15412515323417),(1242,27291900075),(1243,34425402046),(1250,3321064999489704070),(1251,14180014431878),(1256,3807524265697766960),(1259,3320640435233250855),(1270,62246572),(1271,4257883250764046893),(1275,4042697567569460760),(1279,14319869312144),(1283,25949191833),(1286,7332188090086033),(1293,13353363513998),(1297,7642109464079),(1298,6768205737049151),(1300,33460399240),(1303,66184941),(1308,16317309627028),(1313,4187236625057652872),(1314,34426185931),(1316,2180468999736296249901),(1317,7642110250511),(1318,17273598334602),(1324,2165429203028433964),(1325,14252096437905),(1326,4512306620809166490),(1327,27963236999),(1328,12664283625497),(1331,4293630996130062383),(1334,66181863),(1339,30244114476),(1343,5005534751367688),(1344,22279223282185),(1349,17347418053216),(1351,6202225922679304),(1353,66396811),(1354,33470902431),(1356,6803114149875845),(1358,34422222495),(1366,17625667178168),(1370,17622439926928),(1371,13081444699286),(1372,1024624332264245038084),(1373,16452058947727),(1376,34425115319),(1378,13353363514513),(1379,31869478027),(1380,7259960828305030),(1381,20217633197577),(1383,4229353629568518),(1389,8738943423545402),(1390,4548368743015180858),(1395,8879258239005741),(1400,8389301824462990),(1408,13238136269205017),(1413,27701330513),(1422,59091649),(1425,3897667040111047316),(1426,2365749696323236482184),(1430,2365677428312044569250),(1431,2301077618371229992090),(1433,64087730),(1434,64334021),(1435,17622442811081),(1437,4564939341284840580),(1440,34021169339),(1441,7434091262669337),(1443,6485626675287065),(1448,8918856259699354),(1451,23530651268),(1452,3068292482136298511),(1453,17618136287881),(1454,4620602807860418186),(1455,9024614859102379),(1456,59078303),(1457,25166253169710),(1458,17623509459109),(1459,48465468432),(1460,4293417954743442986),(1461,3176525659471366676),(1462,3176526769992785444),(1493,22279761463817),(1495,2143576213353649967630),(1496,23801438340),(1497,3176524833227033096),(1500,17279518606498),(1501,12667914887815),(1506,14311925762056),(1512,50675350),(1519,1921998196476869644842),(1528,4512023838819179691),(1533,34426185915),(1535,32797436037),(1537,59078292),(1538,30249680056),(1548,25953123990),(1551,17350658479828),(1553,34410428063),(1554,67236577),(1555,2180467588098120782405),(1556,115353),(1557,6836921314910854),(1558,4511353542591983236),(1563,3970569540789164203),(1570,4257390680574286350),(1572,4294230509572934788),(1573,13217237851665),(1591,4229353628782095),(1592,4185333223974271023),(1594,34410413710),(1596,11406963394220548),(1603,1895035233745506820),(1613,4566420392318436514),(1614,33885086373),(1622,2254761506879107541584),(1626,1895035233751015433),(1633,7222131957775),(1637,34417505951),(1639,3428939870628241453),(1640,4258306301824622637),(1643,17626074307288),(1684,1921529683307246155820),(1710,8811239530629165),(1746,2309813579994122501775),(1749,1025201040337946809350),(1750,4619016622739333179),(1759,8742661271945406),(1760,10381041183493124),(1762,33071920815),(1763,14936870577318),(1795,22994559108),(1796,55937177),(1798,11978433175173),(1799,30249676976),(1801,34019064001),(1803,16104159270543),(1804,66437791),(1805,49888918),(1806,15420056707601),(1807,10387031881980974),(1808,4566173758381447842),(1810,8883537141147848),(1811,23932512403),(1813,3912760047455759),(1815,4620463313242916002),(1816,17418838718651),(1817,34422226107),(1818,16383207117454),(1820,16383070510219),(1821,34410422425),(1822,59089049),(1823,13353362459780),(1824,34422224543),(1826,17349179197617),(1827,6838846670838916),(1828,151333),(1829,17271987721866),(1830,14663329332881),(1831,16454879108267),(1832,41757838),(1833,2365749274455447263906),(1834,17620290056848),(1835,34426189013),(1836,16311526184591),(1837,67207856),(1838,4475677004569595016),(1839,8883521541429865),(1840,20217631100425),(1841,27701354577),(1842,20217227660815),(1843,66421435),(1844,6795584262119384086),(1845,66401433),(1846,27295045803),(1847,203557),(1848,34426188520),(1849,39625716278),(1851,17622442807953),(1852,66181809),(1853,8313696806793753),(1854,15971962423431),(1855,32808995476),(1856,34425373343),(1857,201515),(1858,32946117292),(1859,28506688165),(1860,201523),(1861,17005177570466),(1862,199467),(1864,66418324),(1865,13217941772431),(1866,62490254),(1867,25953919129),(1868,17209454072986),(1869,32124526239),(1870,33604335282),(1871,17273598858895),(1872,26669745723408),(1873,156455),(1874,39607098412),(1875,7050431518018692),(1876,16318114931866),(1878,3521810378530820),(1879,203559),(1880,199463),(1881,28362481289),(1882,23123268745),(1883,2237627809432624172),(1884,8742109628690079),(1885,16311525660298),(1886,8670227170405511),(1887,30657317508),(1888,17626208787173),(1889,8176610605353093),(1890,67224272),(1891,48053914),(1892,93855),(1893,39607098384),(1894,4241138667688122010),(1896,17144231334584),(1897,2365440418530687476269),(1898,59081403),(1899,39203129860),(1900,16452052925583),(1901,8354669894144648),(1902,66433237),(1903,27017947271),(1904,29712021170),(1905,66421431),(1906,34022742229),(1907,66450110),(1908,17419639826629),(1909,4547982818198247578),(1910,17625670332600),(1912,64327877),(1913,8318034482592301),(1914,34021169307),(1915,8918925657080994),(1916,14320815146638),(1917,1792546448556163665028),(1918,17412108402321),(1919,25144671889),(1920,41756302),(1921,2180937726360179245628),(1922,59093200),(1923,128660),(1924,17625667186872),(1925,2365677075780592038050),(1926,34418833609),(1927,67224265),(1928,1995748863672387177604),(1929,17143959761079),(1930,8601441393008290),(1932,66437840),(1933,15490523146372),(1934,17412108395142),(1935,6836922120737924),(1936,14388451425937),(1937,3699313055910415),(1938,59091601),(1939,34424323259),(1940,59085457),(1941,28506688137),(1942,1108862022625356973090),(1943,2365749485080650286242),(1944,4294759441364491396),(1945,13767020716169),(1946,7634450140687),(1947,8811239537975428),(1948,7367090866818180),(1949,17209452237973),(1950,17626198275756),(1951,61186757),(1952,7047339143139972),(1953,33616916127),(1954,7050432593597062),(1955,32941109914),(1956,30256767177),(1958,67207853),(1959,23123271300),(1961,109210),(1962,109215),(1963,59871429),(1964,56732355),(1965,39209683460),(1966,8811239544543376),(1967,4548370807283344532),(1968,62216355),(1969,65352328),(1970,67238613),(1971,17213078738074),(1972,8809174196113039),(1973,11978433175174),(1974,5318266220830557223),(1975,41759374),(1976,8777570231616674),(1977,2291836020968150114966),(1978,34425402094),(1979,66450158),(1980,40183953),(1981,7753916700240006),(1982,34021169300),(1983,3912763268681222),(1984,14909459977),(1985,55677125),(1986,33191962760),(1987,16383207118025),(1988,8706511870202504),(1989,33080048827),(1990,78472),(1991,26895266436),(1995,8531072656442530),(1996,67224217),(1997,166693),(1999,26893920837),(2000,50689714),(2001,16447756654218),(2002,34410426551),(2003,4229629178564102),(2004,67238644),(2005,66447553),(2006,8601641915870372),(2007,8530729728574626),(2008,4620357760126649506),(2009,16655124866103),(2010,4620462969368181922),(2011,17625670339256),(2012,15968868846728),(2013,2290879283522041822745),(2014,33873254957),(2015,17337737828888),(2016,31452649643),(2017,3500820990655270020),(2018,7047339142091398),(2019,2143431678293348262025),(2020,17349177596067),(2021,2337916957214335112237),(2022,34410429615),(2023,2310249386641485844),(2024,31860293291),(2025,4473633420460737068),(2026,17063668138521),(2027,15414409109600),(2028,31455795371),(2030,13764334263945),(2031,1116511421385442548074650),(2033,59081375),(2034,33885094577),(2035,34418826897),(2038,16454074572943),(2040,34418811537),(2041,57753236),(2042,66403988),(2043,13353360106118),(2044,25550470798),(2045,17618139177119),(2046,185125),(2050,14179603914374),(2051,6836920374334601),(2052,13353362465417),(2053,16655125669531),(2055,6697148857523335),(2057,3176525669672703001),(2058,17074032593096),(2060,31863707274),(2062,6132957785691273),(2064,1211263844870033907473058),(2065,4257386821264891437),(2067,9024343484254936),(2068,16454885153966),(2070,3735817413582200452),(2071,6839052829270660),(2075,67224277),(2076,33213237381),(2078,66421438),(2079,33213237383),(2081,66443457),(2082,14252095660689),(2083,9293624854711300),(2085,32123738283),(2086,8174891812573229),(2089,17073763371081),(2090,26217609837),(2091,39219124261),(2092,61180553),(2094,50672273),(2095,4042697568392620056),(2096,166665),(2099,3592179123232783),(2100,3697732239499279),(2101,32123213455),(2103,31856088719),(2104,20079520533001),(2106,16103487917711),(2107,9024343482921113),(2108,32941099674),(2109,7258857692533897),(2111,3842321375841801),(2112,1895107531072097798),(2113,20969110380553),(2114,4440174804092930710),(2116,15968868845704),(2117,20217631100422),(2118,20217631100431),(2119,14177456430726),(2120,20218436406790),(2121,9292593391471620),(2122,50691248),(2123,39489129999),(2124,24753937369160),(2127,26944623630352),(2129,20218436406793),(2131,3912342493732356),(2132,12814753958238252),(2136,8385998717784711),(2137,7257891174359055),(2139,3589894173668446835718),(2141,1299467442984063494),(2142,433085675141860356),(2144,25010198699),(2145,35593931268),(2146,20150940388452),(2147,29576481434),(2148,39620463108),(2151,62217387),(2152,8881880740475004),(2153,8809174864835733),(2154,2069391583973744081453),(2156,78469),(2157,62236869),(2158,45162631),(2160,4041286886624345625),(2161,11840176543775),(2162,34424321711),(2163,3321064999489707656),(2165,17626073520868),(2166,14321486208139),(2167,13214566094879),(2170,8739145008595487),(2171,33471426201),(2174,8390192083575431),(2175,14320680120977),(2176,66422431),(2177,3537026258733922351),(2178,17415610668219),(2180,34425111216),(2181,34426181819),(2182,4259643996797229732),(2183,8174892483678343),(2185,34426181852),(2187,15419375165471),(2190,4258728515105497133),(2191,4295322534139759758),(2192,6872793539172377),(2193,25140472974),(2194,4548369845210663060),(2195,14321486225041),(2196,25803420191),(2197,9024412190076583),(2199,109243),(2200,52769428),(2201,14867203697812),(2202,34424347835),(2203,17074301029576),(2205,4548371083773965999),(2206,17626198805124),(2207,31328406148),(2208,66421423),(2210,4402421487757457456),(2211,10386271933336068),(2212,28360124552),(2214,66431627),(2215,39220169225),(2218,103065),(2220,34422227639),(2221,8175443316379783),(2222,10464713260568),(2224,5660923447027194394),(2225,66431689),(2226,34410426513),(2227,8701967509033095),(2228,4403828865601927213),(2229,7438218999912997),(2230,15143835360428),(2231,44911248),(2233,8178673266024072),(2234,33080047279),(2235,9023579097749130),(2236,33616919735),(2237,66447585),(2238,49888910),(2239,20217229233679),(2240,2198916658883004014218),(2241,34425127632),(2242,9058837164827290),(2244,12805221734031),(2246,15829952974473),(2247,4187445528637824164),(2248,16105367754383),(2249,33477206672),(2250,17626207214315),(2251,45172368),(2252,51206288),(2254,4493763424451371144),(2255,18973426985476),(2256,66421407),(2258,10505161318356519),(2259,39219120644),(2260,39222266389),(2261,21043877537298),(2262,13491067975685),(2263,31871060013),(2264,34418827417),(2267,34425134270),(2269,17625668504248),(2270,4620001234596689965),(2272,2300987368114448845986),(2274,4512023838812091542),(2277,20285678963204),(2280,17350644531809),(2283,33885115625),(2284,1921997983236976035849),(2285,49108127),(2286,54658126408),(2287,8705411282995336),(2290,61182149),(2292,3483510826905657386),(2294,57750661)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31336,get4 s31336 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31336 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d1da3a5e788f6153df1e7a042a331b818a13b9e7e0a883c63cd906e153979e2418a1b03189cf72a814124fc15a1718b22034820a258879e2b2a2ee24dc39e39d479f0d683de7ef83867fd87864878a751b5dd6659843770dd8c1207d83c64939b920008fda751a12107dcc6e07d8f350ddda3a3449a350a8d81268ea03a24180c61589e8247d82a27f9414f217923d040cbc6854406303980ae41f8102053911a0188a2e1b59afa6669b026c19afe237806a2f1a13242290963fc8ef25d59af602581f2086990e03d8c7a02a837662b46d728b80e61a5893667499ce6728c6e2eb8c02237a132421908a758906e3fc895a5d58c7a67180960dd987e15b895233843770f78d2683a90a203484b20dd8c9a1b586da1e7493701a850e21cdbc66f588de2ee8875018c0626669b026c19afe01a8bc621c8c0284c819622f88da24d9b0921de13221cc8724224063446907e056869627399d26738bae018987e088856e09c99c60258f7a7de860a2128f8a433908e2dba13222f8889018d9d26738bae039824e07c8f7a018808e02598fe67188da84c90864229d623fc895a24f887631e99da27ea0ea42884b21cb983d273d11a41f850e6f58bba30089ce633822215b82726ec860a3e2908e84c819622f9de26fa42732368271273cbba143824e07c808e025994a6ec88da373414f04080ae13b8a1a05389ce13b8b4667499ce6728bae08f88de84c90563e4860d2d1c4ee2d18c076f19bd629ac8de2ee8a6a37f4b231718b21053c0ae04084ee0538a1b6669b026c19afe2f1900e47e8e0a3d29b0a415a13222f88da24ddde26bd414f13b810202b814e2869be66f699d62eb8935286ca1a67498ce6f58a8a3cf8dfd286cc6e28699ce61f8c0215b8a8a2f7c1f63e04a1b2f191fa3d28f3a4158f862a298ca301a13222f88da77898c124dc06a2f7414f09382367a69305040c0ae41f815a053893628681026be9b025b99b0631b8f7a342834e2c28b2a545410302b814e24d8a1a44680b21a5895a3d78ef20409bc6674823e01a80f62d6c8be235a3ca6ec4a1b02c84ee2869afa6669b026c1806a47e8c6e2f18c123cd8f463d2906e3ff8ef23b697568549af68f288be03d898e3364a1b02c8a1a6f99bca675823e01a91fa3d18ffe3bc975603d9bb622fa3c9286c95a1588f527588f3a3e0860608f99ca47e9bc524dc0ae05380e641f89366be999a6c09b066878a1a13b8b5a62b8d2e26b9af5286c06a6be815a47e8f463ff8ef25d59af68f288be28698ae02a822603d493702b814e41f89364468c7a2d680e641f8d2e11b8d6134bc09609a81f12d6d0a20fa8d2524dc14e13b8d2e3518b5a6f989366754b5b13b818611b8b59389c23e08898c52d6c0ae053907e3898b5a24da3ca6f198ce71a823e8594e2761f99ca089856e4b89306170884124dc06a2d68bc647ea3ca3d188be3bc831224d98c5273dbe66f289ce6754d2f02b814e41f84ee2bb99666919a3e273c06a2f189351d5c26e0a446976f9850e675414f1d5840e02b80e61278696053999a6c09b0601a8bc6273a14e62b49cf0539b026c18c6e41f824e07c89ce342cc1215184c285149cf8609c8270649033049c3e851414f053840e24098ce4609be60889d9684b4903446850e675987e25685620889d95053d07e09381f200a808e053894e27389023af89d5053d11a0539be625685623d88ccf3f98a09053c50e6758c6e05349cf27381623dc469779f84ee333999a6bd9b026c1806a1e28bc62158c6e3d08f4a420900e3c48eda3428e0632b8bda36f8d5e1a589fa34b9925333c4ee3339be6674895a01a9c921e24ccf2d199d6040cc6e0404b4713b8ccd1d5c0ae1d5911a31e9e7e41f846e2d18d626668ef662b4d6335899c6675987e66e806e3a44d634468e9e3684b47056824e0348b4531ecd626594b4734985c6428880e080475713b8b463519e7e11b8c7a3089e7e02b806a1e28f4a3b68b5a6bd98ae2f480aa1d58cae2f680aa79f9af638988be31989de8c98ebd2d6c06a2d68bd22f74b4702b907e056824e2d1999a659846e17180d2132820225182364c14b4713b806a2d19a1e6918bc62f74e9302a82223a44ef76c09aea08780aa01a832203b8cb23b94e9f02a806a44682221439b6e6f98e9315b8af1368d8ae14398cd358da1e1439a45351da1e6599a46692988e47e8f3e2a24d130f18f3e3f64caf6c09b066c28c6e3828cad301d8ce3018e0a63547570f18f463bc806a1d54ccf47e8f3a3e182361834757086875531ed99a67199d666e987e088806e2a280aa3e28eea8494c0b0c898b5301d8d240398cd2d6c06a6ec9af66308bc62d6475703b87562e2c3226ba47572f487552d6c2227564b4702b907e2bbc15a286c5c68bb84c9251c7f621049274008ef608e80f50bec24a16f896676c863a80282fa5e848ef08ea125231c5a632582c11eecbd201e80b2235a28e848432b01ea14d0b0c51e7e041f741b8cdd051c5de43141032568c1215884c1) (ReplayFast.packedGroup 6 0x31825e01f9b026c1999a2f19e726bd83c63d2905628688be241a1326bf40b70909bc5001c1be02b806241f800613b86961b5821a0fd82463de80b667499ca040cb2a762951502dc50e3689bc615b89521828f8241b8a09001c1be02b806241f911a00199d25e0818601f99d631b99ca02d987e08c8952525931e4c8996624e9c6a0329d4e67140b767280b66598d0a30482a22bb40b7672846a21482424c1400702b911a06f86da02d80066f99bca634818608c8bc64c7893a6eda0b26f6a0d2692846a6dc8d9e4ce9d5a3728072006994d001c0ae06f86da446818602d80060409bc669198ce304823283341033588c6e040854e82c8d4607d924e00082421818f8a3e09d5e41ba1223388952623454f31b879e26d820b68e949663041032f18d6268f98c630480ba07d83c64939baa01ca0b22ff400702d907e0019bc6633856e08c895215393221709201001cbc6040a0b2082800615b98ca0fb8c6e3d28f3a3b690563e1a132497860d001c20a2f1854e1708b2e49380020018b4634b8242181846a3e0a16e62d4b4763282322d1454f55492e226389a25559c6a552420b2f19bc2631856e34b846a6d9410311c8102082856e6328bde630420b08285c22cb83c6326420b3b092e20f1823263041036f09baa6318c020f1856e07d40b701f907e056824603180b66f99bca0409a4a0c39bb682c9bda0dd88be148854680e820a7c38ac66658fc90ddc24601f854d0c3c93a0c3931e22f89aa7a09f3258b41036f29d8a04040b701f907e28b824602d837682c8d0a31e9bd6691852222f854d342c56268f9d8a2ca82424cb4c7b2f18c6e82c8d46031824605683de07d924e00080722ff8aee1738c7a081894e33890b641b9d5e3e0a1223f69a3531ec1fe29d9cc6641994622f85212bbcaee5544bff6f09a3e650959e0068d926f343770dd9bc66ec9a460f185623ce8f8609086050ddc79e26d9a3a6ea85620dd85ce2bbdd8a2ff49b70f1893a31e9a3d02dc0c60918a2e41f815a17184720829d8a2538aee15a8d0a26d8bd20f180b63d29bc66f59056234a131342c46a41f815a0918b2276283de01f8472031805e2148d0a2ca95fd342dbc26e59b663848d9e713960a0068dc92bbc5c65508a1311a885126ddbaa040c46a214930657a89a657f40b731b83c63cd8f4a41b8eda040893a02d9bc11b6c1be018981660798221b6975215b823225486063e28f827378efa493800200181b11b6c0ae446818601880ae06f9816607982226d979e4468a2e41f8aee6068bde604815a2c880d20f7818a01784b20da85c603483de38486da713844a0b28a112ffd2e2269955d2f7c8d20c349b72f18c1215881f60fb493f30484c284b479f040909e4299d6273783c64939a3a000878b158a12106fc0ae01881be6f999d61a598222f1807e097879e634893e6f689b669289da3038f523ce878926dc0ca79c9bb60f18f4a3ce90563e1860215185666e889ce22f8c3a3108bfe367844a1b69b7124fde7e11c9bb669283c615788f73ce8f8608a86051e7c0ae01881be608825e41f807e1a5911a5c799d624f9a4a28688be24188f66f69bb634289b506fc0ae01881be086824e09797525e0981e15b850e31b8bc675b9d5a382807a01c9826604801a5db41bf02b806241f81be1b5d11a07c807e0fdd782143981d06fc0ae01884ee06f99d25e083f661f856e1e799ce2eb8d2e66e846a1b5479f11c86d779a99650fdc1be6748c6e01897825a584ee02b907e24f996630485621e782a317399c22f78fd906fc4ee02b806206f82a20fd8d4637398ce1b59a45373cd6235181f61e24d63158856e623478b0f18d621e288f67c1a06e277478b630878a8339a39358d79e606975253fa0d1351cc023049a410fdd07e13b82a20fd981e6339bd615b8bba34b846a6db4d2f3008d9e52c43f706284ee05683de0fd85461708b2e0f18c9a34b80ca79c4d2f53f8b45326c78a2d1c84a4c14b2f3ce81f63e18c023f69b990fdcbc606284ee0fd83c649380722cb856e5d498c261c80ca23d885a0b29f052cbd2e21e294fe11a88f67c78b2d1e2c22a63043f731b8f363d2906e4158ec215b98ca300a13222f89d22538cd90a8de7e0fd82a21e298ce6ec886784b9c920f1478b1588c1279f81f60f198c21b5c22a83342a368e82a262343f779f847260497520a8c3c615b8ec106fc4ee02b806241f83de1b582a2607878a69185621e785ce6e78fda3e28f827379d5e41ba12206f83f51e7c0c6062815a0f7a03a47d805e0da8806550478b03184ee41f815a1718b2211c820a6f589622ee879e2c28382277994a22f88f601ca1327fe87890a8c0ae41f83de01886d606284ee31b893e0a8854617383762198b4630481f649380027bf42a341f83de1b5893e2f1818a13b82a22c2838227788be3268d2e1589e9a5504d2f6908b46344e132342dffa0f14c9b79f89068d6979e1e28c7b304856207d42a341f83de1b5893e05682a2129a03a031820a258879d)) (q (ReplayFast.packedGroup 6 0x134a0960618d324968cae550947a4c1819e62b86962d984a532be0960618c9b3628c6231ec9de0dd9af92a8caa25608791312c0ae72d8a092ffc1867de9119238c23a5f6479b08998ad183c3d60f7907d134d07e3259e05003cfc6003440313e9a750a8de8e128410304f9289003c0ae00181023c7a2121d182a20038186446840233d8d020b98cfe04683d63da860e134826a1229e15134cd020b9824617985e212b8c5a7da44035509f7a6a5854a15484b669198ce56c83ea3fa42a3003811a0f58c960a8800e0eb811b41f8c96056818682588e2139400f884811a35b921e4c184d21e6800e34089d61008942115848217aa0ee2aec8264a2440302483d605485e6063840241d400f4c1954257f95ea2698aba11584520034abb2869fda241da8e1529a3d003c79a35b8dd68c9800d1e6cc6212289de00344d38b7811b41f811a325907e0568d321d49e062ae84e5046d07e0568c960f7921e134854623885ca17485d63408cfe13990c613b8c5a0468c79134d07e0568c968259e06062925a4bb83ea37e83661df84d21e486cf1d69289134d21e32583de35b8c163169ee21e689f236f8dba134928a0449df5134c49e4e280da75e4103001810202b42a31748d0233f840a43141031b38bfe7cc9cb604083d61348ebe7f3818605d9d8a28f8a460b9911a097824e2418452038869240a82a1134c1022ff9cb61348d0255a9d89134d30655083fe62541032ff907e32581020618c4a825410341f815a3258bfe72d86ce4c1810215185ca1758d0213484e613b9e1e31ec9d27319bc268f98c6180c60275189d9040dcb64c1907e3259f322c29e0666581012ffdcb61b6400f08d824200346cf30586ce2f884863199e1e279c8521b646cf305907e0f78c961b386da27985d234090c63178bfe312c15a3af8186290a1ca1394bff2749d89279cb0a41f8c963059c9e78183662798e727628b4228e9021279cdfa2799ece79346cf1b3907e3258da67814b230f58dca2c88dd52f7cdc63754b471e197e12cbc99e6ea4b232fd965d2bbde3e72843af149a095046c4a21d684a6761811a71f928a78f83ad2a8c1961cc8791286ca1a628854a6234a1b15496b11b5d75215497b1134d07e17584d244686d60888da261f4943389981608c97511e4c4a2309a31d0f3c8da0c441977e384b1001c00606587926129b020f3873e21483cf6c19eea4878df237d8dfa3628c6e0f59ee26bf8bae3008c364149086151906e336894e0f3848211497da6879f021649a5a74f98ad0f3dafe36283d6312894202889ca6499af66be807624e83cd1e4c19602b80061e49afe6c08a1a391869272d9afe6ba8d9e5824a1b72f9b0a2868d9e1a49ae9286d6365958caa0ff91191e4c196001845a687848a5f68a1a2c29b026c18c6e02c96e62739f021519a5a1498791286c00602b84862148a0b3f186d9273cc127bf49b74b992ea3a392dd104c41242449431a68dc9219ca3e2908c2e7d846970598b21065c1961a5825e28b824602b80060f58456120810a04c88662149fee0619e3a57a960e4f282a64468caa73d4697065800612088521a54897558955e3a395651a5c4560249c0e0ff818e05481be153c5ee550419700180ae065854e1a542a3391960e4f28d860c582a11a5c89612b869622584ae1cd889612b818644686921d19f7a5829bd63649be9225c452214889611491a2061911a2419f7a4f28dca1a69275241c8527de960a6f58d9e6db454f065800602b8be20f58486468854e225cce621fce461a690b1153c54e3af9fce794a06e72d8aa258295ea58395f2576894257d454f1539d2a1838269219db726db9a2e62d9b661e7cc6e52546db8e895fd183de422148415153c24e28b885257f854e8e8419706580060249c0e225860d1a5c692391460f06f85ee72d9541181d33e4cb8e8e4ce454f3139c5d0c3dd1a8d242a36078e0a6094197001819602b41f708d94fd065c092703845a11482a20c3819607d8d9e72d93060dd8e26003430f054818e13b830e5fe9b6a6dc9b666db9a76237823e2eb855684c91de181430f762885257f930657a89a60c39bc10ddd30657a960a269a30657f430f6f19bca6a38bae1558d2d0a8c45a114809270383fe0638152057819607d8d9e5788b0a2d09cb68c9960907dd7fa62d9b6e21f9a7506fd6d2155855263441976a4981a6f5887e63241034f283b251e40631439bd5001c0ae01880065f6819613b807e6c0907e07c8f7a09781026be419700180ae01897da06f9afa6c09b0631b999a07d98ae5259a1e06584726bf41976c09b062f18c022f79af60a8908a065a1326c288be77842a36c08bc63ce907a4938cae01c801a64941f701f8bc6091830e6bda0b20dd9afe22f8f1684c8e0a4229b0a3ce801a493807264941bf01880065f6807e6c09b0631b999a09781be62b81f66bf82a20329a1e1649c56148894e0fdc8be27442a32f19e722739af622f8d1107dde7e11c9af62199a1d06fc06200197da) (ReplayFast.packedGroup 6 0xdd86362828dca1a69f1a53093c90ddc006095847611e837614c809211f83d618ea2de8cca1ba0639c7e054815e21f857e578839a8c9a33a2c88bfa4a8457f001863a02b839a3cf955a02889723a79cc668f9bc66ea9bc26a398c62eb8e910e6c0ae181889663a8dba6388d9e59383ba52a43770018256113825600180ae14c847e0f5862211d861e8cc8a0a3728bf634d8fde33f4257001857e09889de0dd839a02b861616082562318c2618a8466117911a86e8ce62208cda1128d9e5608f9a4ce956206794a9160c616001857e09889d627783760e680ae18a84661178582446a1ba339888236786261f895820e791651f8d56258d96562ef8caa81195c9189cb163938d622b795e1185c00615f826227589de22883760e6861616c85ae5789186338457f0dd800618d800602b839a0dd857e2318462189862a119845e3ca8c52446462700180ae0e6837615f8fc611888c6181862a246911915fc00602b839a0dd857e189862a119845e1188f2a446a1ba31482c28608b7e1f88449189c00602b839a0dd857e18a84624468fc61818bbe860891915fc61616c859a16b86264468bde336822e4cb8ed271a886d0ddc39a02b80062828376098a326119845e784437702b8a0a362839a001857e119845e1188f2a3729de20dd821a0928176061911a28b8cda3828ce63e78da10ddc00611980ae282845e37284623ca9de23628d6e3758a9657d83767cf9ba915fc0ae282839a00184d316c85aa8db439b0e6800618a84d20e680ae001911a315825a01f97620638752125860e054815e3e3857e8c99e1115fcce63718752556860e3628bde25c9cc656791663128e7215f4c570e6800618da3328cb8006134839a1d484aa3138c6231680ae4468c522319c5d314c9de2f7891a281c86e4cb488369d9b6e14099b9160c62a22882c25d8a18224a984670644d30e680061348a0618a8c563f180ae134800609886060e68a06225888218aa1ba4468ce63149fda7b588061604c5302b862a44698ea31e8cda123819e36e8d9e52a488300182620e6862a86ea3328cb80ae44689de2208c5e31497727409ed631e88c64da95e131ecda20878cd9281c26227588022818d022b28ae68f69891134cfc602b839a00184d218d860618a911a3158bde246807e06381523c54c572318c79246cbde08e8da1134c39a18780050e6c0ae001839a09889de2828c628c98d6e4bd439b0018dce02b839a2828d8a246824a05d825a061911a1348a2f2319c967ba44d31348bdd246c0ae0e68a0a3628006373863a13b851e4c195ea5508d6e28b8aaa375848e3ad891a31588aa8024a2f00180ae0e68a0a373863a147930657a954235b818a13b874628b4c576388c563618dc6303896e60597b25d489a221e4a2f3628a2e6388da63614e7f68f9a8e15e9bc928be0ee7a084a90e6c00602b84963e48c4e3188c5a8f2839a061911a28b88c62f78da23828b2a23595d50e6cf920018dce316863a147817a3188492125921e4869f6a550930670e9a3e6a398166d985760c898c64f2839a5144a2f28b8f85373c0ae001854639f8dce09889de27588be184911a1838f8e3f28ce63718c0e8404fcb184a3328cb88a23148c5e41d8d025dc85b64618e7624aa0720634dcf00180ae39f854618886128cba332446860e2f78f8e3f28ce62828dc63734fcb00186223e48c4e3188c5a7318d027174f9328280ad3e3c0b202e8da243e8cd93e1d21a7174e7f231851e056859e39f9c665264f7b03495913cfc47611e8f2b556902d3c5c22e3364cff0f58cfd3bdd6ae4a24edb67585026a64e9f5e7981e60698125d497fa5ec8bc236798dd3a4c8da21e4e27034938d382cbfe6ec4d933829bae237981115fc57e3644e0b23488d66064dbb4eb9a2d134c60e3398dc63368dba1344dcf362959d371cbae2ee99d1339cce66f54dbb1838cda6388d8615d8bba5ec82262379969369cbba0fb9a523d289a28ee457f15f988e15c98a115fc58a15f9a11368d78260785025ec4d9362f9a3615d9a85361d972659857661f4d6386e81527b5818e0239fe92f7cbde6f14d2f087822e0074d136a199c21409b9d342ca428ef4cff35b9eea372955a30b904933dce7689a84dd183c60e6914ce767385026a44ce32b18ae28f6818d336d8ce32bd87e14098a125bcbba8628dfd160c96e1609a4a15c9a9925bda866e8857a68d45831638582684420f60f86a9080d36a4b0816608080ce035896e60c820d326cb2a5574c7b2efa181315da3e5e782266234203564820225b8a5a60c4c4b3129a4a68485866234c4b312901e15e98d1312da9a16498a12ffd9c61409a892f7da8e14099c9183d9661409a11046c5d241d4007312a212001400f4879f2d001cc4a02b8006003811a3f19b021838bfe35b8d8a31e8aaa2f7460f2ff8c99175cc0e30d44d302e959d046d07e13485ca68785d662b80ba17485466c0999a2f18c96362860e0468cfe34090c62759afa731959e3159afd134d07e))) (q (q (ReplayFast.packedGroup 6 0x2a589067bb4a970cb80064c193521e6490701185de77348bb3b4932d209c79a095ca1a095475b74a80460018bd630883da71744a331f81450cbc04612882620cb8622001863617c862e0f69cf22d78596378817e05d9e7a2bb90250cbc4a218b80060cb9cf11d3d7b213c97811b5c06e63c454b63285526a444a315284a11b3e19e06f45eb8dd9c5d152c54a2d79d2a01183da0018de243d904e286877a2908a5630a911a17a803e10c85c21b3846e114846a1b58bea2f98916522897e272898646b403f550844a06f803e3d946cf001804615290f60f69d2a35e8a1a378877a4138b5e10c881a1b386d73318c860cd46cf2fb8be67d645eb001804615290f60f69d2a2868a4237880da2efa2828d0874e44181be55794420ed9391152c006152910d051cc260f68d02051454b061832e001452f5b68c26192879202980ca89b88be85d86d50eacd6a1b187e10cdcb467fb410328f8a5681340472c880060118c7e04086da35b852e14e8cc28dda04e1d68a460cd863a4b485ba0ea452f0408b2200186da487921a0118c7e332945e8e044a344380050cdc62e33243330ff8cc1003d21a00341030018046040853a0cbcde22c59d0a392416b2b18e4225c8a3e776413f0918ed5046cd020b983de04641030018046040a19e2aa8b223788bf604f95424c1832e2d98b160d6816a5aa96e615280c10cbc00686786ce241413f00181028678b222a541032aa80060118c7e3788eca3408102129813e17981520318e7a83d8b1605894b904fc006129820601f8b22011813e17a420714b80f104fc4a21298d022098e724a2813e04483320cd832e2c588ba0e141030118d022aa800631f8b223788eca2fd8bd646f84ee14b8102179815239e8a5e81f9c36081410317a882630693060408799306e3ca7319a3e6ea99ca6318f2e6a34aab001804631f8b223b28c4a2aa84a60918c19312c21a001804631f8eca2fd8d022aa84a6091813a2619afa68f9bc266198c52aac0462aa80052fdc0062c880462fd89d67f68d02306e19e2a54bf7001804631f8eca0978aaa1294987585961a58b898658f49072419af92d1cb160d78ae92cbd21e7104a1f4928a1e48d926a21a8b2d2c8c00672d9cf272d8006011862a238c8e242f4abb18d9cb52aac18646f4a2f6a299122809a9d247ce6e2d148e32f99f550eac3aa4a248976f098162369ba91f8ddee3469c4117cc85e2189df1011c00601185f22ef8ec517cc00601183de16585f205985ce3d99cb237e9eea1b6921e28645f3001804617c86da35ba26a3b145f374a83de2868ec63228cc62f997f5153c03e7e242a32c5a20903cc15a75a404703c80060118bee2d79eee7ba8aca2b9853e77540f301182a203c96b617c80f20a8824615345f30a885f203c96b601140f303c82a27dc80f20a886da3788b1659240f30a880465b280460a887e215386da37884862479cba09390f62958a4237880f224347e301184860a8885217cc006011853e02482a27a7854d127c53e7a742a30a8824a0a88c4a18d862255042a3001804614d80927a78006011809211e85362fb83d674a8c4a0a8861e2258b5e43d8a5e29580e25639c7e19442a31b68b5e37882532c59e6d011c00601182520a8a2121538246129849e4058dbe36ca1d606180068ca8cc50a8c2a20119cb50a8c252011800615386da09382462d78de243d84a64058a422978a561f88c19094c046094a21209480067bb80461538d6e66b92fa8758aaa7ee9015094c04672d86da43d8a56378904e011854e05485f212884a62c88b1639288e208182a22b8810209448e30e59e8d17cc6da43d8d7e413800689b88e2126813e2ae85f255048e300186da43d8a562978a4241380461538b5e23889d62588b163508e6a0df9f0a4a248e343d8d7e89b8a562908de21f8c90e72ba1b51b3c24223846273579f5917cc04628b849e12891e21898e7d011c04618d86221f89541011c046001853a3148046001853a73c82562fd86ce17c4c533589cf11b3cc4a32645f368f99ca6f298c63799ba9011c61e01185b6165e36e41386d90d1ca520d142575788c562b18595011cc5217c9d2a1878006209921a09586ce01145972b78595314c5f218788261b690f62908a5e3144c573318c865784c5344292892fde1b6025a29a063404735b84aa8dd8dd601188651f8c24a312454f1f8854d2c8c0c68588a971f8954128bda1e696857a6c14a1b32e9ca5282c6c679741bf06f94cd1d4c7523088c2a35c916606549436bd88da6bf46d71b597d91e6c9421e697d91ccc73235c8449264c56231b8992240496f297a2cd07dc1f6547479b1e69af907dc1f608798ad246cb2a6f0487f2ca9b6521bc23a6f1460315786011f8ca1a45e4717367896d189cb2a0909301185cd6e33d45834a383ba4d7457f50293fa3a394050ddd6865bf42573168256053cb9a2188fde05342573138c5a7da85ba7174007001825611383750e6c7167d24377095800611f80ae11e8476) (ReplayFast.packedGroup 6 0x13f85166b74897141987521fd68e49d85065304843059936a7258ae91d6d3de6ba42132f88211078c75a50141c707881c50adc1860ad465f1978a05209cc4e8b947a377ba0410adc2b61cd8e9a2148b1614e9c251e4c7924ce465f23a865d1ccc3661e8465f58689a258b45837eb865e16042b70ad87fa1cc42b70ad8ea67a647331cd93350adc2b63a89e9918ac3fe17a42b71cd873218a82b67eb462b1cd862a1ccc8064cd462b18a865f0ed882518ac5820adc72645f87362108a7e2d9862a74b88523999d2a0ad87363c8862a21083fe8aa865e1cc484b76684e91cce31e319a26e1cc46a31ab827e1a848431cd880245b479b043948d1e4c10e4c747731dc87921e647734a5877250048270ef92ad1fdcae67a347e36d4876a6aa479b36b94a51e4c3b63c647730ee93651d6c10e4f9414f0b981e22dd814d0aec2ba5ff47530f883d61a847332dba2191bcc3e22de83d62e78d5e1a8465f2e0865e7d646ef207804722680468ed46df174891d1b3c08a79c449f093849d1b1c9f62d1443b2eba1310c0c30210e464b1718f79181c5ae38945f3097824617c943517ad03e41145e31dc964507fe1fe50641e707f82e607940070019b0d176ce8a001454b188a01d14bda7a0c897b5048c12254c44b33ed8eed0bccf960bc44a346892c910fc7463539f6d10dd3961f393650cdc3520cd43ab4c396060ef93d10e7cd661c09f9d0ccc7ca0d4819e0cca2c10cdc7ce8b043333ee83910cbcebe2919ca20939d890c1cd222be8a721bb8e1d0a6ccaa523425716d8639094c18e79b81522949ca106fd34a4f341970738a0d05acb6e80a40df098863902bc31664840478359ff100fd4064d781ce4f9402b25e897628f8ac62cf400f02b8007011800e00f802a00185ae14e9d2500fc02a003804616b80d2117863600f9ed61fd884500fc00e18a804600a800616b80d24f68449003c04600a803e003816a11a885203486da3788b660a68fea037416b003803e011802a03481967b5816a1b68de20a6825105ac04600f802a034816a0659ed61cd894687341970039cb61b6803e011802a0348de206581be094cfea24d41bf360a255065c04672d8de200a803e001816a03483da12ca1ce308877a31f8d062f3896a487833505ac09200a81520118452116800e00f80d20f6816a7b5a00a21486da880967505ac02a093885257f960a2468d9e21f41473439e59037c39e43d40db3648895003c03e011802a034800e11c845611a87320368f5606540db003824600a400f00f804600a80d2001800e1cb844a2da8c2a875804600a800e1cb8fea7bb400f00f804600a80d2001a3760378852036a1ce8029ed654e829a37c800d036c006011802a00f80de034845a37280da0518d6e1128dd61a186f22089ed5037c0068dd803e00a80460f680de87384b210f8d76560824e33ca1d63819dce7bb86de31f91be28783a9037c0da03741478dd8b7e0cc40df35b80068dda1d5036c0461169ce100fc04600a85da1788596176884900ac04600a846200a804611a803e2798006011832e051802a00f80da11a84720328732037954235b9eea3d581be89a8c8215384e9036c46a11584721e48aa21b687fa210403f011802a118814601183da00180da74a80de3788a1a43d877a30a803d037c02a2848045036c02a011846a115847203780ca051832e0f6800631f8c261e48d063609dc637880da39e83ea0c1930655089e2867825205a911a6258d3a62b9a5a367819e12d946105ac07e4878cba2cb87e227c8e42055805e71f8b460a2892e4a240df011802a001832e05180de05a86ce550416b011802a032814611c846a1cc84560cb8752065958211240df032847211a873237284560f68c7e30987921b1958200e814100ac16a037802a095800505ac046037845e001a37605a9d2a00a83da17a8b7e722416b037802a001816a095dfca1b6416b0018c7e01180de117802a8dd9c89037c02a051832e001a19e05a81be03781f626d416b001802a31f80de1b682568eba111037c02a8848a9500ac1460cb8046001802a14e863a0379dc643d8c2a86e8449037c53a238863900ac32e037802a07d9305037c146001a19e0cb80460f69d2a06f88264b8402b0518006867816a0cb8046771a07a37880da192802a86e853e844402b19280de00a8c7e3098e720f68bd689b845a11b8bce30788e6331879a13b92e214ba205094c54a6bf416b05a85f201183da0019eee3788b1631f8c26490416b05a832e01183da001a33a275885a2faa1b62c3993505ac1460cb80460f680063088bd611b8c621d689de31f8d0605a85f22824147051825201185b216a8595094c61e051c43605182521b642572fb8331094c046284814610d832e181879a2009206275414701182560cb83da0018de201f814674a8b5e2868251051cde231f9d8205142570cb80460f680068a093061e689d63409d2a0954437011890611a800610d83da1289d2a17a44a38dd84a1241e212)) (q (ReplayFast.packedGroup 6 0x6ec4aab0239e6d2a8db6e3669bd52a5c5066974a732a58a726cd4a9713d85126b44a770788a760439faa5934a7752383b658b4a731419a650c3dd620c34a671769bed287c38279d4a1b6f199ca1439af9284c31e282e18603e42af32586dd00ec03a0ab4a0700e95891e8c03a1e841ef00e81ed279c03a816486700e8865278c03a2bb49b700e8d69269c03a596499b00e9075263c03a80341cb00e81c925ac03a355494700e9e3d24dc03a616492f00e9df9247c03a7fb491b00e9e3923ac03a80441d700e81d5239c03a29d42cb00e82c9194c03a19448bb00e9ef521ac03a430486300e9ee10aac03a0aa41c300e81c1217c03a723485b00e9f5d213c03a790480b00e9f2d1ffc03a78847d700e9ded1e6c03a3f346ff00e9d151b8c03a71f46df00e8ba5017c03a01746cb00e9855195cb7a7e4463f18f99fe13f9ad118fc5161419981018c63e67380626bf463f18f850a1459b3518fd9fe14499a918ac4f65de45eb7198d6e3ae429b0a694ad12cc0ee12c8705150cc0e07344a357395c1110d69a2ba436f1e694a90bfc2fe22e898e266962d0bfd63e3b489a658842f774c8b3d0b9c5422308121079c5da8f4417b05e8121061cb0a7f9414f2daa051016c03a0f79f85015c03a3da404b061812100ec2fe00e814e2c09216053885a704804a00e9031012c03a079814e0b9885a7049eb22c08a46494836d00ec4420ad8122079814e2169c127ac8a9200e804a45791621f5a25e455404b015803a0539eb22a48a460ad8122053885a7048b260ed82f60129191015deaa053404b079814e0b9925246587d6897918900ec14e7ac885a704917629182e600e805a015804a0ef914249483b646d41e712881e63a3844349a8b0205341e70799271053d21e0ad84a282a8b920ad80562e884420bf81e62dd8cc205384e20488b9a35782e6218885e82285ea6b69b4213d9be917ac2fe07991f249c44a30bf92790dbc5ea12842ff0bf836e880918e079a25248845eb2e181e687a91b1128c1e649b91fe46742ff3a682b62e48b760bf444300e8056063c2b6063436f3a28b922dd921e0ad82ff3318fc5079d21e0bf8e8a88481e60b98862217a0890bfc1e60b98862217a08a2e48b760ad8cc604880560bf84e23a882ed0bfc1e62e8814d079c36e07982fe456436f3c7836d0e7c8d260d436f0bf91220bf884d0c1c51666c42ff37681e60bd873e54a42f788b911647a91450bbc8e64549a721419b45079e1ee00e805606381e62c2874a0ac8629079c2f6079805600e818e0ad82ed079c03a0168ba20799edd0bdc6e24ff98521ff89dd0bbd12244792150b1d5aa568886a56941cf0e38655048c2c607381220bb83be4b342ef0bb9381048d4e205f82c60bb81228d0839e8d083060738b26446810e11041230b182ee0738b2644681227aa836e043839d048d0fe0b181220b187361bc4123048817e0bb81ce44682f60bf84422998d22479a05e0e74443471a05e0db42ff073937247083b6817941d0bdc2ee0bf82f50e7dfa6073436f07393760ed94210bfc1ce21882e645394b689042f70bda1c607342f705fa05e50b42ef0ac94e289891a20ac81ce2c9940e3c887261ce82ee01f82f64a0818e7a7804e05791ba11e8456214883e39988025788cca4ae82fe4609b290bfd0fe07382fe0ee8fd10bfc1ce2c9911a1e442c70b1819653842c7538873e54a82fe0b1430745281cd0bfc73e3a8a2c90bdcb160ac8e9a1c9873a71d847a01f85e90bccdfa0d984be1e9881a61b42db424966a1ab42af20284420ab42c747681cf53882c67f18dda614911a0b693424e181ce4dd42db0b18ea60e69fc637682da1bf88520bc870250486364af42f37dd94310b6c2c63a99e1e58e812253b8dda44682da53e9f064b542db0b18ea60e69fc644682da4a694110b6c2c647b963a0488d220bc8ea63af8a4228e8b0a44682da35996023b78306436828e3e983862b88ae639d8e7a1b787c21b2876a1cd9a810bcc2c62c281927f18dda44694de50581ce53442c753888ea446951a0b1891e50a42c70bc828e24692ca3e584a24df91d2475911a77e82c640a90fe048836e0bf839e53142f324692ca47491d60bc891a4b28f96128937e47491d64469c360db87c24b1892e05f805e0bd9c4e531863e0b687023599cd2580492f24692ca47491d63489c9a04844a3128891b538892e4df88ea246951923ad1d24758ea22c688ea50a492f24b940e50a492f4468196546891f07394f1246d11a0ec942a2468f9a7aaa34253594c604890fe1c08d663488afa3778a724378eaa5458e19246d4e2241c7ea01148eb3a8873e065937e8b2a1c1065cd321cf8ea20ac87262ac885211e85e1048c12254294e27f18196509412323a942647391ca241932a76481da5388122817490724183be4de490753888ea503942523ad4e20ee88ea4ca4197446950a376819654448eb473817e472a05e50983b682e9379239d15213d85126b748e38de88e2682850666348e3) (ReplayFast.packedGroup 6 0xbf9c6a1974cbb67c85167054aeb2e88ae932bca5229289f632e4a3f28f8a4603848cf2338d11225d88a32b85162254cff0bf8bdf2f78cfe141851665f4cff6b084fe67d4cf78be858133ad77a1419791225c8966224ce72f98c19338dad66f984fe681463f38086423068be68bd419b18f8ce5013cb92137819a1364033013803218c4b9f1429975233c8ce14184fe67848cf65d85166a946cb0e1808e07c46672e78665165ce8a165419301b8191152c1d2152449f0f688cd0abc3de0ab42bb1d082b9047c092127410704781061b886ca0e143e30f88d161b74a9314f820333ca1b62a49dba19041ab0808121068c1a24c992b206a92e5230cb7a0f58b9618b88c1336d7665df4ccb0308cca13d85065bb4ccb5b984fa5c5495f25797dd331dce61074cc35d485065d34cbb038805d324c8d223797ba13f97852ebd80214197ad220c8822eb996e1459a7d2ebc4fe14199bd2c6cb1a5a4969e14496952c6cb1a14285165bb4b1b5c5850e5b9479b77980c25c585025a546671e6866527fdf3627f4abb2ae9b290afc2be0a9805d0b2c2ca78d4a972c68bae2a5977d2ebc50e14497812c6d7ea5e4850a6074abb14599a52a5c5165f649b314299e9257c50a5e1495714299e524cc6721aa48cf05480d201747f702c83fa256434728e83450abcc160ab47eb25789311edc19e23395e904de1de579411704d8ab226f88a23548f262438dc204545eb17a9f150a2c28a017473337b87311cacbae26c467b32584e515fc57e19e9b1213d9aa519ec5122a5457f6e79a8613e9af10e4cc9613843532fb87b50cdc7462188dc90ccc69a1a19c4d0b7c68e19d9c4d078c5da5ca41932ed88da64340470b781924d783324f28046064935e7f185da0784047064935e0b7833650287aa4ec93ca1fa80450cdc1924d783338d093c90b7c1224f241934f2838a06482de2c98dda00f42df06482de50281220d493b21ea81e31909f7e2c681e1064c3524ec87360b7940a04887aa064928e0cc87f23a28c924e483363ef867a0e481aa4fa9fce17643530b78d3276a83510ccc2de1ca83320d4c57e07841930ee819e4f281921fc83333a98399064c35250183ba06793ca3a981220b7940a2c2963a3af93f20648a4234893b21ea87ca0cc9392200980a39e87f66e943534f283ba376819d0b7d3ca77187f20b79cce4ec835281e87c28a093923a6916a7d58fc62f98d3e2ae819e78793d63e88e022608cd620289564fa4abb2aea2b91e4c3ba1e4410f57a810e58244ef13b9e7929fc4ee29f4aab13b8aa932dc4ee5ae484313b9fb1037c4ee037425313b82511bbc4ee1bb47b713b87b5195c4ee19542f313b82f10adc4ee21041230ad8121326c4ee7a7404713b8045095c4ee0954c7b13ba1b9185c4ee18540f313b80f10bec4ee0be420313b8201319c4ee5454c6313b8f65317c4ee5af4c5b13b93d905bc4ee05b4c5713ba181314c4ee4b04c4f13b8e15312c4ee3494c2b13b9d75308c4ee33a4c1f13b8e5502fc4ee02f4c1b13b90bd2fdc4ee7ae4ba713b92d12e8c4ee52644df13b84dd2e6c4ee8c44b9313b93692e1c4ee8cb4b8313ba2d92ddc4ee4ad4b4713b9ec107cc4ee07c48bb22e81212cbc4ee8254b2313b9f452bec4ee388490713b9e651f4c4ee42847c713b9c2d10ac4ee10a47a313b9cd91d2c4ee725467f32d812114fc53e048453714d8121149c526048453314c812114ec53a048418b0628121147c51e04843ff0ff8121136c4ee136463b13b8639186c61a048464313b8cc9139c4ee13944e313b84e118bc4ee330434f13b834d184c62e04845fb1848121060c18204843eb1e88121072c1ca79841e70f883d60ac874a1a7419f06787f257f872a070964e043962d070d5fe06787f23a28afa0fa82b6594812257187aa176419f57f819e200819e48495fd067c1c24cb8afa59495fe0ad812255785fa067949e19095c686087aa1f181e5190c2b6241419f06793fa0709361067d5fe0ad8122070932e55785fa2be87265038b66527819e332951603c988a11e98b1070d5fe2be96520ad81222c887aa5718b2e3a2864257f82b62be96520488b221ea95c65458cca070949e46893fa55787d22d18b7659387021fb9f4219f9b792ddcb2e3a295fe1cfa2c92d1d5fe2c882b60488afa59487aa5718cca5458b2e38387ee7004b2f57f82b60488afa5948b221ea95c658b810e34c964d2c8d5fe2be82b6545962e1768afa57f82b60438cca5938b1b3a88a65070d5fe2be82b658b8cca54581c21768a660438ea259341c357f8afa59482b604892661ea95c605f87ea0704b0f01f808e60783166524b032399fe92bed5fe8d0903a7eb95fe2aece9a2ae4a7f5fda2162f990be2d79e79065c1963ec819629f8d2a6148eb9065d1a651e819652782b21c981123dc807e1b841972c98e8a51e81960db41e712d81e66a140571d280552bbc0c22bb84f613c96952bbd6e613f96912a1da366039b926e6a0fe6e74a2f8a28a2e13e8a86)))) (q (q (q (ReplayFast.packedGroup 6 0x39d413704d94691d9c71a19c473f1f0a2f2512472b0f583de0b946f72868aba144850a67d461b139861a13a46f33a5a22507bc1ee79846470248c99189cce20d18506145998914dcdee2e8452b3688cea14584fe5f144a3632988e33083a383f98c10ddc8e64a243473b68ce107acb168858cb5063c1aa18e41573d890562368729014c4a21fc87ca0a640371cd834600d9fe27074037602985220081223c780362da81e21fe805281b8b7207a8c7a7878fc6112890612a9c4a7d640531028037055805200d818e3c79e4a0dd86f1055c1560ddcb060789c25055c8523af8a3a2918a9e2a98a8e055980a0dd81223c788021fe9d8a09889d231e890633e844a7b984a90ddc1ea3c78e768ac8df218941573af8a3a048844e11f8092219863618c8b0a0558e6e15c43533258c7e0b9434b1cf85710d1ca423af41a72398385068c0c6017409b19181a6026869a068847a0d2844e14d8bee04783d62928a520d18c1a1908352246824a03843532b58a4a2b08a3a18c8c9a0949c722748b3e4a2434729385362b58ac20e88e4a0d48e75069c1a61a086450b1c76a0b141a7069853202483d62b68ad627d8a4a29487a6113815a017847a038824a32641a714c847e06889ea0479d0e2938a3a0dd80c2069869a374834614197065c3972214a84b611e966283f844e5aa452b06885320dd80c214196fe11f970e36689ea0479d0e5c195be236847a59843472938a3a068847e3748ad62b08e520dd80c227a96fa28d97165d1876a5748e0e56e83a25d241a70dd80c211f81a227a811e743847a0d1852a5cd97025a296fa5d09672236831e069876a4ea452b14c8506069437714c80920f5844e0568c5211e8cad069c47e06889ea0479d0e2938a525bf97065bd970e11e844e8a496620dd86f65aa88da1ae939d068cac22b6a18d047c11e27a9091047c3fe191809a0f58a4a28e811e0688cca8b7815a1d9824e0978cae1168915068ca4a28e81a1047ca4a28e811e068c47e11e8915047c6461a0869a0f589f204797065c896e65bd88562f28d0e068848a2f3885a11696625c78c6a5aa9eda25641a3191868e04796fe1a697222939da22fb809a0f58ad62b48a4a2b08a3a245890a5c39d6609784563068d9a094967e25fa2de17b81a1047c6460788bee02683d62b58ad22928ac228e811e245890a759825e1158c1a094897e8b780c217b84f60699679047c6461a0868e0f58ada2b58a4a2938a5228e848a43c8bce116890e14a811e03087a617b84f65b796f25a993a259e876a164952d1d9ca4a28e890e12289091d8d78e13f97c118accda1428629078c736078461f1d98762187831618ac62a5df47671d987720c596d51dcd76613c97b11d9d8fe0c597811d8c50a13fa025187d8fa13d98f5078c1220789f56190457320f81aa21141e315c8e3607888510e6dd5203084f65ba41e315c8b1607883860d78ada7488e360488e3218d9aba024839a46e41e315c8e362119fa22f981223068e322c5808e0df869a006861e3219d525a89d3229281e203084fe1d8825a098a08a24389865a647633268d125789699187c1222f9a35d15cc64204843f30db9d528d7436f38f86410b6c29a7df83b631941ab18d83a218788360488ea606a82da81e836e8be9c362918a5a73c8bde326865e01f83f10dbc57273c88ce2f788960e3822e4ab42db0b6812218781aa3a983a220d8e8a81e8ea21d8876673c88ce225838e0db476715c81211d8e2fa70d82fa137ca5e3a142db2b784de3a98e5a0b6858b05482d10b6cae62b28386023818d06acea60e8861e20d883a04883de2e4815a2318c560b0874a0d98b6e3f0858a2c0a2fa23981aa03c82da1aba24a36da339162c12218784de2e488c63a982d215ccc7a7b544df048861e20d8ea616288c631584de2e08a4229783828998571162c8360488ea60e8858a175c9d633f458b81e9cf115ccc1e33d454386a8771137ce867c584dd14bd85e60685065f0441f02c83221af870627b84190e8c41e64e8e2e38f8eb23ab8e3620d883a0e8847a11f86360f581220248b027c69292150852e5bf9ab9150c0925c39ab914bcd9a5c89ab90e8c41e0488bee8d78c8664e8e2e38f8eb2306863620d83a20248c9a6ae8d1257897310e8c41e64e8e2e38f8d1a0e880c218d81220249ab90e8c41e64e8eb211e863634683d620d87662c087327c683a1107c44e11e847e18d8d1a0f5861e20d883a0488d2621f869a0268542107850614b85726838bae2398c9a162989d15cc1220c897ca5f097963668c9a1af870a5d38fae7588761107c41e6d78322603441f1a6841e68b9b6a5fe9a7615ca0fe42e9b61107c32260698265e797b22ec8d9a1af8c0e15c841e3d89056175454334c81221508cc60c8986534cdb7a0c89839331c122150832233197c615c97a5150da3269f98026e18c9a15098b9331c32261797a636686be3038cc5150c21e1504d2711e8d237c68045346c6368b7458b162838e087929d344c982) (ReplayFast.packedGroup 6 0x1a686826fa9b4e1ae841a3d48f5a3d79d123ed8ef28d5870a0028d8a8298311073c1166339b021579bd608685fe6a58c0e0b981ce6e7875e0978192607475f399861d17fdbd66c0815a325811663389da7588f823d68fe2157821a17f8b2e139867f174875e6e7838e1f641170938115077c0b21589571045c1de0459e523349f05045c1de18782420458eba2c58de23949dca59a411718782426f1811606795da26795e9045c24a18782426f1872a04541df092861e6f1872a19f9e520908e8a04381171ed81de045841519fdbb218782426f195da2358246607461f7628a6516ddbe66f19bd62378c022ee990e30e9a46425845e3bc8d966db453b0c883166db868e65244bb028909214e84b911ac46a69141930399bd61038c0e0649cc212b9bb23d880a241588be1a48c3a2ec9be9165c7b269144ef2c190aa33986f1137c24221444b70bda35d0fccaee2aa439b66784f62e742f72c582f62b68c8219f80e26ae807e0d681e231f9f1a3809289038cc8a00b825e098867e0bd837e038833f1878d21038cb960bd835e247802e093825e05f837e0d983620d681e231f8c8a3208b8e2a480e231f839a22c833d0e6cc7e24a833f38089c9038e1fa2718a3240683f219c944a20a833e13780e10cfc45211686a645c8e3656d87e200342f72c59d5200b82f609382622c5838619f8c7e3228a4a2bb892a047869a8bd89c90bdcb160e1808e321802e19f8c7e3268e02578402f78c802d0b1c37e0bd40c3092825a28f402f19f8c822e58b16030892e0d68c7a094802e19440c3030a2aa0788415030c1e2321867e31f8c822e58b6e2c58cf21b188c203083e602482c61769bd26ea970a38d958e7548a1e6ae888a6f3898e0d699427bc8a025e2831682f42c703080920f98b9631f8c8232181e219f8c8a1b188c233c8b160e682c62b6835a0d883661b89aba26391267bc94be5e283f20cf9ace6ab991638d83161659ac90cfcb963208c7e07880c22c5867e3228c861b188c20b1835a0d980922b69aba1b894be0fc83e60d8898e5e2839a7bc912633c8b8e13d84ee38d833e11f844e11d824a28f86a619c9e262ada25251584b650e433f64a9b166cb833e165ca024fb934d13bc4ee6cc43f33a2902616542c732282c6754439b3218c8a320837e28782c70268399030cb9631f8c82321867e32286c62308b1624182c60df80c228742c72418b9631f8c8232181e219f8c8a1b188c246b8cf231a8b8e2c583f23a29eca29f8b5e1de8e764139d5246e8672117835a3fd854616d82c66b19a1624f98a50b1c4fe67982c666d43f32418b9631f8c823218b6e19f8c8a1b188c22e38b1621e8e3625183f2030c44213f80c1251c6ae1aa83661d949072e58c7e3208c861b188c22e385da6f4970a38d82a228786aa1d986ad230c1ca05f865d072c986072865d222c9ea2878a2913bc1e201286422c58e4a092826263b9ace5cf9c2221e84ee16186866d6953521ed9fa6f484fe6b3485b2ca8bdd211cb2e23847cf01b975683088ed079c7aa012405707980551f2ca3a0d3404f2b38ada0d9804d1cbc08e18c472319c8b8e13946fb0ef819d159c94689141a301f8152068410304086d914fc5660e3943914eca427c444d364c992614598f910fc09607c4377640991e13f994d0d2c9c622243378ec9789069c3be01141030408e8a4db8df28db8c8e0cd812206983d6269936e2b98aca83c43373a2936e2b98aca0e18e8a48681024db8df28db8c8e0d281a61a683350d2cf1e0ac921a0128375040c34a14f834a14e8f1e773834a048921a3a2936e2b7a36e323910e0628cbe8eb99ae536a3268dd81024328ab23bd8d0625c9e82129872e3fa434b773843d069ce8a4dba36e32392ee2108f1e1769dce3a292ee0b988ce0d2862e06995b24bb9dce18b87aa52087ce1f2954655f899a134872235386f9069d36e2b98aca069462f48287aa489443f3a2a36e31f843e18b439f0e7982e2379bfd0e7c8d60e7483f0f788c120dd4be0af44030e3947906ec7a22ba41b7290a2e9004c1b600481b9090c73606a883e090812220d87ee315424306a873620f8806090429b7a99091090c1aa07881220a6821a2118402091825e88e813a0b9848a02884560908a722169a6a62c9a266c78bb62348879216c4f662a9986686440321181aa078829a468873620f84022168906011485b468812213d885a0114403468840260789ef0c88045216da7e0c897c5211c29a46880360488e8a29d8eae0b6429b00d829a16047931448506642429b3a8803606a81e20b980921ca81223a287268aa8112277865e1b8a23a7358c661e4829920cc85a21144030489b6e100883125fc4f65f149075fa83226bb486764684f664c42436c09bd66339a460909985211e2d22119b41216e2d214484f66b648471419a6d20ec0d27b5483706a9285200dc368be86ee2978af91fecdfa2e8402334380211dcca0e32a93f51dac0b20fe959500dcea600d41fb0c581f9046c11a)) (q (ReplayFast.packedGroup 6 0x3e801216897163148cd600281662e4a3020dc82b61f18b6e1199a4602c99d201a91aa6ec8bd223584926db832228240fb6748466691806a6a580fa0c884926db40fb15ea1463d78ef231d80b203e80ee2658901045d9d201a887100ec0e66f18012335800a17d82e600e81166f5931612985c61928b927c3411700e801217d82e600281166918696312880e1f441176749bc608f806a2d687f500ec5f60b999d26f1823e0048a6a6f585966f1823e171803a15a9b9e171800a1a58822132403b00292e1004d9d263380126c082e615b803a60781166f189520508a8a3e28f82737906e5b1a0e1050db026f198ce2548222335800a4c889762b18ae21b2411763380126c0803a6078222674806a02a82e600281160c280ee3b98f3a032843e04cdeb66ec4117633801200e981e674806a0b9800a011811610f9bb22f483226db814e0049b02633803a607800a0b9843e6ec827211b9bd5045db02088856e0328f3a84f40cb37f83c66f59e7e6ec403b01f80126c098ce335800a00e9bc608c89524c89c6a25e865e22c9c7a050403b01f80126339b0215b99d2002803a03281161b39bb223d83c5045c2e6056800a18c403b00482e66c098ce674800a69180ba1e28f523ce803a6c083c66ec9e7e1809bd500ec43e3799bb1004d8ce004981e00e851e6a582863db9d5e118813103dc4966f5403b004981e17d98ce67497125c6848e03d84621259b6e6f19a466f5949602e85922ee8c6a31d959e7919a961468a823638d9a23488ca0f782c22108f7e4019bea6ec83660b386c22fc803a1fc40f7004981e63399d200284966f584622ee9a4631e86ce0ca9bb1004c0e6633802a607821e67498ce02a800a03d818206b811618e8546167859a6e780126914117002811506bd8ce6a5858605299d201a80aa06b802606c9a463bf8466737a34e6f541af002894e1754183002851e6a58f76045c94e25489d66f140f7614804603d806a00283226db84921179bd66918bba18ea39684b40f701a80aa335800a15185fa0c89b6e124845e6f585b66919cc23d78ef203d88be2369bb210f9a96274814a253802500ac1aa00d8a65009c0ba1649b55002c026096981e00a847e6f581160028066652868e1a686826db9bea6d3844e14e8d9a1c39a45045c21a04598ce009825a60780aa0989bc600a847e6f588de03d8ee275884761139b6e691876a303866a1ae9cca6e79b4e6a5877e1e0402b009802a6db825a60799d201a82626f1811663380aa23b8ee63ce8ee2758a34e1db9bd62d38466691a12e7329be62319a9504ce12e691402b00a99d1004e12e0e38f5e3c1801100ac026096981e01a811663380aa0989bc60868622184849216d845e2cb9bd66919a9630388de0fe9cc9009c18200a8452137813204598ce6c080266f9856e550402b00a981e04c81166339b020099be667482e601a815a06b9bd609c8bba6ec826622f9eae2db84e2012402b1158029053e14e6914133053813206bd9d200a981e01a811663380aa6c080266f9856e0868af26db846e2d49a4504cc14e00a981e0b9815a0099be66c0872a04598ce6f584a688782721709bb26e780960179e0284a840100ac2e605680266f9872a04598ce04c825e2639bc61879e022548242105802a57c414f0538183691811663380266f9a12e7588f826c0856e0868609053c0261169bd604598ce6c09be6053845660782720289bb1053c45a22f80266f581166339b026f9856e086813a114842e6079b6e1fc814e1c0a106182414f5b38c41009c1ce69181821169bd606081ce691845606081ce691831204598ce6a5814a6c08552086981e02a80261779b9e0e381ae3c08f321149b6e0c883c1009db0206081ce69183126a5981e045826a0eb80921ca98ce05380266ec834a29982423999b9e217853d009db0206081ce69183126a5981e045826a0eb8c263418df631a898263380aa05285520869712215806e23680f63b88ee67468efa0098ff213184ce06c81ae54086d60d5838e2bd84526e78abe3998dde29984ee21495450ebc11663380aa0528552086894e26f81b20288efe6ec8eea01b83cd0c4c5ca0eb41830739a463099b021ca811663382e60d485ca056842a06084ea04885660c4853e8c688126e743130739a460b9842a048815a0d485ca13a818223e9b021ca8116633856609a853e2709b9e3998a65073db0204598ce073831210399d2311806a01e981e82c9bb1103c31204598ce6c0855e08685266a58faa750431307381166338312607848a0b983522108b2e0979dfe174861e6e782421004313073811663380ba0869716039826a79f9bb201b831203b83220c59b6e65284860b9815a1fa815a1fe8a1d0c4c1ce04580e609a9e7e6ec8c166339b021578ee23f583120b98352210867e2cb431304598ce02e9b021578ee2758841a3bb8fb63b98ff2039840e1219b6e0c886ba0c487126d3994a362868672e89226fa43e32f683e10c4cbe204598ce15780ba) (ReplayFast.packedGroup 6 0x180c603999dd031c0c6769400700180c66d1413f6208516639413315c80361fb80c9048c86220989b619940e71438001032c1e21cd80ee032a086048814203985da053847a1c940e705080ee032813206a80e611e813d039c0ee06aa08604880e60038726053c6361504143201857104fc12200397ce1419869032c13203b81aa821819e04888e221685da098813e15c80ca04f80ee067813204881aa238885a09882b21788aae277413f03b819e04c812206a88e22168262176a0861ce882e150a2fa70d82fa2978e8104cc0ee06a81221e09f9a31540f703d800264484fa649411769d84fa6ba40ff1ea843503ec0fa25f97e903ec50614497a903dc79221940ef0909cb502dc0b614184f66bb40cb2018541031c5120c140b7695851269f409f62c8506626408b6f09abe13f99f1021c0866ad84fe67b4087145850665e40733788e9613b8e01016c7c21e5944900ecdbe3708e4500ac1f20239d21004c562273400b2c286f1000c00a000801200d9305004ca6609080020029305000c0126c0802a0009be600e805a0029fd9016c0126c0802a00e80126c0872a0009be6259805a06188e608d85e604f981d016c03a0009be625980126c0800a054a0f608d981d00ec01202d9b0100ac22a633401300a80026f988c66a58012691800a00e805a633821e15d981e125848e18e9bd66db85ba3039b9e732838e1af8f5a3f887dd016c03a0009be60028ba500ec01269180026f9803a607805a6f1822e63384966f58c0e14c99d22ee85be00280c67b5838a01fa0ae3d2905601c88be26a9e82065a362067407330e9bd5016c5320009be62319a96002805a6338892674405b03185be259a00900ec0026f9800a5c5823a0879bc66339fda55d8e6278740130009be6118981e004911208798cd004c46221b981d000c01200e805a6079b0208d800212184526918562064405b6079b6e0c88d2100ec0020ff800200e800a191403b004803a000805a1159a45016d8ce6c09a961558c7630484c28bf403b000852600080126c0848a6f58c0212084566db9a4600e98ce0169bea1ef9086758855a0f49b9e6d3877e313405b00080861229bd61209b6e1159a4600e98ce05980c60168562300800a1a686866d39c4e0b5a0f63d8894e333403b1588c0200089da3d48f6274490563f987be6fa869a65286866d386ba09d864e2d88cdd004c002004800a8b740136a580020248012607847611f844e6db8d46691832202c857a1088f5e3bc803a01180ee03f871e01b88be7439bb100ec00a08798ce054863214c401311e800301c82e600e8012002971602780020329a46022818a127408b192896220e836a384808a0e09c4d032c0020278012032981e03d8b65032c0726c0803a674895a72480c903dc0720278002004872a6c080f66e7856230482e600e99d2002971603181a204f894e258808a1b383826ec9c4e0f1877e3cda32241b8c6a33b40f71f080f660781a20da8b65000c09e01c82e66c08012674854617185ce6919b9e7529b0203d981e304855a1e29b6e000849a6f58ec20de40f708d87b1027c01201c81520b99b02674800a0209bb201e809e1719a4603c981e08d81de2c38631027d9d200280120209bb201e82e66c08b9a31e9ed620387d232680f26918b0e6078236077408b05983961e1884901cc08a01c981e00e80126748cd60029716054809e04880ca1478f363d29a96415830e69183da0348466181883a6f58bba300845e6db87166fb80f630f8d8a2a89bea03e8eba38e8e2a75c9b4a7b440fb6fb8b320af88b903dc15200288be2369bb202588860b289dd027c00a00a8639022d9d201c981e01a803a004800a15185ae691a1463d48f3a0328132020c096326407303d80120028072054807e18c40736748bba0fb8f361189a460c3814100ec03a6078072123803a607807211a801200e981e01c9b0212699d26f5807e054800a15887427a088be18c852101cc01200e981e6db80c6674800a020994a227807202780fa045a3521db9bea2f49bb223f8a6e0229e8a285805a0b88341045c03a6078012674994a01c8f423c49cf6068875665240fb02799d2020994a01c801200e981e0319bc60029bd62ee8c028d38f423d286ae3c4905630e88be2349bb20228bf22239e8a01689fa0c2826e0a5409f67480826528072227801200e981e6f1800a01f81a209b814e6f58bba300a34e3d08f4a1ab8f124158c3a22f88d27a09bb20c28bf222389fa0a540836db803a607809e6f581163cd814e00e981e020801203184720169a4609b827e6d386ba1259b020c98f5203e9d122d541170279bd600e981e75884726919b6e00481161a29b4e0f484966c0414f12582e5045c7521a881a1027c01200e981e6f199d230c8bba30080fa3d2905630d8c3a2a8809e6fa40fb02099d20028c9a0fb409f22f88d20279bb100ed9d203e8c0603e803a6c099d21199a4604581431479a95045c06a0c38f3676b40fb6f1803a6c08116))) (q (q (ReplayFast.packedGroup 6 0x1dd81a08798c9010c04a038a35d00bcbea012910e00ba35d004c0921ca835a01386e27c680120109e7e52f840e16040430df83620d984e600484860249f1a013872a1b884322e380a6151867a0d7835a2b98ace01080ae01d80d202d9925034c0ae01980b66879b068488f523c3a33e0a79ae21a1a28902dc2961ea80ee7be8e4e3528e8a06f40775f797ee5e6976a5f5a12201d8f523d68f0e3eda33e1c19f665f440af02b976a0c697d502bc32202b404300484867c6804649d851253040130d880920d984e62db9f1a013872a1b8843231a835e19e80a6151835a2b98ada2b3804212b87221a386921d19aba0719cfe28f9cfa070896e0468e8a02d80d2144801265780d6617401300488da65580d70c581bd004d86200497a5034c0d203589ce84597ee6c881566cf40d75e688da68840d36ce9ae65f9992e6c681fa6cd40b702d89ce033d8226ed88da6f640b75e79a3a2369a41014c3660d7835a2b98ae21ca82e6101840a7c686e202d8042014843212b86761a49e2a59985ee32881c681f81921b740b71ca86e2029837e03d82e60d78362121845a21f80ce1ac886a034821a07580b600d800209a8a3e0c088f22888a56076883277a8229034cada2b98ace6ae40cf2b68ae61ca86e20d9835e0d68ace0149aba0b9845a1ca81c61528a3e17b8e663af80ca0bb4053099838e15f40431c6a2b500dc3d605d817e00d81c6074835e088803601085ce0f581d20aa909205f824609380e605d804a2c58b0a03280520bb90e60b8405303289860148a7a0da87fd014c9860b6a239010c3d600d81d20aa909205f81c60d7824609380e605d804a0108a462968a5e21a827a0a09e0a24383867708b162be857e261805288e40430f5803607482aa05f81c60d7824609380e605d804a01081820e18b162c28135010c3d600d81d20594037091824e0398176012821603580ce034804203f837e053a1a63158035053c74a00dc57e1a0868e1ba803503fde0e03f9d3a748a25e601813719d8686424833a04d810232a92760c283060b2898a65640ff31580f615f838e19b956e12186920538ece03f414f12e80db24480da07040ff03e831603f8295010c04a039817608580ce034814e010824609383d60b78dfa204a25e0b38b9242b83921388b8e468837212b832e0e08a1e0b1811e0cc437346880e61a398060f1433323082da5ce432f1a99ebe36d86150b3c3661e9868219d980621f833a03b82ca0b383ea0c242df01280e603380d205380d60dc8c560998cca29881da01288321ac80d20298246086866e1c69b8e1a0910203d887e42480b6000822b28b877102dc0fa02d806612c414f2c5814e0dc82668898e5e3b381db1a1a109053d6821a69d21039c35a01281da1bb8c5603983da0f582de0cb822a20f86561068002183826209288960e98e660d1814e31b94450cbc2de0398b960f58b7a076835a0128b160cb8b461ca432f3788a9a098824a2948a5a0e990d625e8c1a3998845039c92e03942df3a2832e03240e7281804a07686ee3158f960aa85f205d817e278824a10b82de0af910e21f833220c833a42480e628b830510bd10e0b940e73e581760af817e278824a17c8a0601281da1bb8c560b7833a44380f6039842303b87aa0a5441b0f583de19588e1105ca9e2d2440f3349091100c38676f812a1b843ff2c589350fede1a07043ef2a781c10fac98a524405b09682e500dc03601643d300d873d0f3c0363bd43c700d841504dc03604d43c300d85e90ebc0361ed410f00d810d037c036037425700d825506fc03606f43ab00d9f790e5c0366df438f00d94490dec036409437300d8ff50dac036498435700d8c210d2c0362e9434300da2510cac03689d432700d92190c4c03618e430f00d93050c2c0364ef430700d93c10b8c0363ae42d700d960d0b3c0364ee42cb00d93c50adc0364e6429700d93a50a2c03656b428700d947909cc036515426700d8829090c036582423f00d95f508cc03656c422f336862a1d3422b00d862d088c2be0e141e700d83a906bc1ae24481c1078c03657a41133d39f1a86c81121b841df37b83662c58aaa0e141cf1ea8001070c03657641b36be97da2359af506bd1ae82688de18a80d906ac36680541a721082e5064c19217b8c2e22ba11d064c8b61118c2d060c6e20a2416705d82bd053c8962f789521894143188834d032c0ca3a28b163788fc63928be612d8036070814251e83ba0129305050c0360328b163a28de23928d3e7b2921a3f18be6050835a24b814e306880a0fa818a27588a6305a27a2428a3a291a389053cb5e39d9d521bf414300d8e8a0328fc63788b163928d1e32981c205095f6576894a57a41430328de23a29cad032c0361b6814201580c9050c03606786da4c183ba51e81333ec81a5040c03686840ef00d93d1032c03617681020678046105960e0ef881e4c181e656c403704c80ee0908036032882e43a88c62ef40e702d831e03e40c71af86b668a4007) (ReplayFast.packedGroup 6 0x9886220b08c6a867846609283de0358026017820a6ea405f01b800209282620868492119805e68f98c602c859206c405f23589ae0708c0a07f8045009c01609282620359bb66f298d202a8622124a19e6dc87ce000402303f80d203580226ed80fe04a801603680ce09881c200d805e2f983760609bf1008c0fe04a80d6005806a60497b22f48c7600980da606864209880de30080322dd80361518be660980b6117835616a85ae5fe980e1cc975219c814a5fc87761ad802102dc06a03f8016035812a00980da00d8be660982622dd8642604807a2f4979e12a80b6053e14e5d440b700c801638180d660482563268732023976e43487665fc4027035981201e8bd25ec8016009849211997fa5e7a14e1db97523cd825675886d26034027005821a098824a6059752254814a11980265e7406b03f80d602d80da04a80160538bd206f830e0c48466151823a01a816668f41bf03580da2f580f506cda3e6d9a1220c89b81053cbd66ea80f605340b703f812a035801609880de034830e00d85462f980b66eb81b264f808e326821e63041b36ee828e8d48f367589cc268e845e1ab40b704a80fe03480362f98baa01a81b20a380b606088766f740b70058036190822a51c8be6098830e03480d622f80ea23689de02d98520c141b300582620c380d206c81c223699460238c9a01d41b300580d20358262017994600d8baa037854601a81b261c85ae1eb990506cc0160988193087830d017c03231e8b46034808e0178c9a05795e22a79e1e2458a4a06f418327fa35103fc12a0358016000852a0d185020609aa203f82620c3818e046854601a80022f185ae059860d03fc0021408016035852a6a280da6a3893a03f824a119831218385461ee41833a285da060827a10581c1060c5da3a282620c381da046830d04ac0d6005978267199d604a81820648bde098830e04680d6671812a06080165e081922f7846618380de15184922208262095841e2334193000975626b8fee61f9d6209284660c4860e151a145060c0d6671812a00099725e08016036819a2368c0210e908641b8c760378546337412b03599c65e0801603480da673864209888da0c38b460709346087826231e987e0958c9a023812a2c0a11e26e8581059e19285140d702580d62e18c7a1b8829a02580d632681f20c38202054c52a046c21e22541173788e5103bc62213840d7025820203580ee75f8bf204640ef08081c5035cb1244980d60859e5228982e1035c0160989de20808cd2091800d005c016080801603580f62f580ee28e8a4a088891607040ef00580d603d8bee2f5811600380da4438e2e05d80ee07089be80c8122287833d03bc01603580f62f58bee060812208b816682684f203b412303d8bd62fb8b46443a19e047e21e246411700580d603d8be68bd910d03dc04244340d70c381920779af600580d26bf999a5f686420bda35e2f99b0a03586320238b3a64940d70c3815207d40d32f580378d782f619040170058036064401700d830e2a5823600d8b1a0b980d204599260358a96666806a0c380f63d08f120479ae28cf80ea005411f0c38e1207d86960ba87d1045c15a0c3838207d85c60d34017666806a64980f63d08f1211b80026668bc601a875a2e28a12005829103dc0021b99999035c0020b980d210a9b0600d843e6668bc62a5806a060887601840d300d82e610f80d207081822a59a1e056872e0c381c203a992602c999a01a82e6000a29e3cd8f427588f120a7a33e0a4a28a6b8826e2f68d160ab9b06304a146109854616386b242b92f1034ca9668780b2000999a01a80360b9815a22f863202399268a78f463bca08d00dc03604880d602880d2036403704882121ca9e5207f8176011803640d88a204d82e28938e3a03d8b1a0d382e503dc11e09a869a0d380f500dc122794803609940f700081b203d831e045426b104848603642670eb86f5084de5200341b35f684fa5ec40d70708a961bd80d6237a3ca01841237c6812200040d72a5800203581b1048c72a2138121034c0d2000872a21391a2048c0ae0ea40d300080d2604981624e81e1034c00207081b2143812203486f5048cbe212181c200081b213e827a1ca817609982122cb8c960488679099c45a070800206c821a09a819e0999baa6ed899268e427b6a288d66a3426b000800a0ea403700d8269099c8d601b9bca1bd84861169b6668f80b21588af1091ca2604d422b2c18e3e00342235989706236970d085dcee00341df086823607741fb0ec8045077d66207e86420bd81de8d78ec62fb822d07ec0022a584fa02481f25ec41db0868c7a3268b0a614808e011818603aa11e59b81c1075c54603741c70ea800106fc6420db8e2e6ae41930c3864607d418325097d9059da922369a89055d79e60898161e79751053c23a0c341370b8811b3788ecd03fda8a26b98a103bc8da67140b702d9945035c6f614380d323599c502ddbae2809bdd02bc0720f140a708798d1)) (q (ReplayFast.packedGroup 6 0x2c586ae1aa871a06a838501bc06e01d90ba2fe90923569cfd01dc26201b8c7a1b38082054830d01bc00a098806e03789de17588a21e68b1637887e66ae85823fe8492049406f03782620f5847a024800a7c683cd017dabe70585066f0405b11f8bdd00ec03a070805a0c389a2078405b00e89820168b460178c8a5498b2214d84e2186859a1679d2274e827e24788c20309e09017c05e016803a070806e2f58bea096800e01d808623599ea13f9ab1021c7620034077324800d01bc0f6016405f188805a2fba35e3218b4631687d6306803a11f847a02680a2070898203982a20f4839e0de8e961b18092072405b00e81c201d805a028805d016c1c2016800e14a88d6237819a8f28085017c47e11e800e017852e01b88d61419ab101dc0762c5952602ac09a050407700e81c22c5825a092815a231800e14d8e527788076019cb1614d8e4e36d816a03b403b26080660c3825a00e80e202a403b019830e79480ca05d898209680b202e817e8b180b689f803a04d8e2a031852a46889ee1248881031c25a34281762c583de231891a3a188aa16787ca24340bb07a88e100ecd4a438803a77a88aa1d4865102de2c62c589123789dd102cc47e244a2c642440ab8d780be76d4067086831208689822c580667a482fd019c21a26080b626080aa08680662288b1602c8c9a020834a095807e4388d0a2bf839502dcb46228803200d8bd62fa891204b81a2876863102cc79a086898225c88962b782266ae807e14a40ab16885a671a4067228806611e847e12e8a463ad406711e847e244406306389d616885a60b440571cb9d21013c3ba0c3403f015830d008c04a0c340032c682e6056800200f80620088b1601381ba0d69f1a160404f0b9815a2c680222c5834e7e5872a135922e25a402302a80660ac806200f8b1a0b9815a7b19f0a008832a0d4804e1df83c102ac066018803e00082e60699ec610f9c1260f81360328005019c0622a5800e00f80020c38b1a0b9815a0198ba21e881e608d8a1e1ea84d20c58295019c00200f85820b980662cb8899019c2e6000803e1608816200406300080f20b9403f0008c7a0b9815a1ca82be0618b0a6148b26000830e0e1903e1b8807e0038a9608d84d20c584227e581ea3528e8a00f40230b9815a069832a13840032c682e605691a2039800204283c67948b0a0d3a21e5dd8f0a1d1817205a81a61e382f1000c0e6468817e0b9815a1ca891e1b882be24683860188b0a198802202e8001018d1a2039821a1ca869e1c68062019810a23a891a0e18b0a0b640670b9800e2a585121459992134806603180b202a99621f49879018c2e60568b1a1a7874601386aa468806202d81d252fa21e10c9e7e28f8a220338ebe2718b321bc9c49033c0e60f140b7039817e1ca86e20e18b0a0f14063000872a097810a04e849a1bd82aa0709e5601888d202d40c70c5827685e404f2e4804e315874a1389ea60a88a1e08340bb04087aa10882720ed828902dd9a214299ed01ed7be1418079029c9120708cba01e85160cd407b6139c0501dc07623788d25e18516610407701b851667a9a025e389ae621406f61788d6702405f23788d261085065ee402724481c25d788de2349759008c2da01240176c588da6c9400f003801611d9f1a01194c2003869a0038682008806e0008026005800e035847e113847660498225fe979e60698265fc88562f08d4631b83ca3668145008c00e1a08016035847e03682620c4854601b80021138476008832201782562a186ea0ac80c60ad405f00580d6003847e03682620c3821e01b8002113805e0e8807501bc00e01acbee00d402700380262fb8c19009c016035800e11f80da098831216e85460be88c6113847600084a200997b25fe979e6068c7205280ba8468f5274184ce1dd86866098d9a7d34027005800e035847e036826211382fa0c48546231800206484a1008db6a6d8a0fe68b400f0358016003802216c846603780d9008c01600388c6008802601b8bde098806901bc01600388c6008802614a80d60008bfe01b860e02c88d6249975501ac01600388c6009852a0c3834a04640272f58c19008c01600380d603682620c480221908c1a2f98d028bd89d5008c0d60368016075800e231800214a819a183a0fe2ff400f03580160088026036826201a800e168831101ac01603580260368262008859a11782c23158b7e07c8c7a023844a196869d003c026008806a00580d603682620c4859e056800e1fe8b1e0e58a42521400f00580d603682620c4859e003830e2cc98522cd804603a81c224586ca2958ae63a1400f00580d603682620c3800e2c2985201180ea0fe406b03598125e098225e78de65d4402700880d60058026119806a6049782608979e01e8bd20c485a2053406b00580260c380220c485a20298312168830e01a821e61f406b119831215185a203480020c3805e8518cb23d4405f087988d009c01609282620088622119a19e00081560088016) (ReplayFast.packedGroup 5 0x780362f58bea009a19e00589d65218a426e2402700d8bea2f581ae27794862aba3b6160401f000800e0028b1a0b9801e32782a1007c00e00282e60568b1a0008b167188dee004816e00782a22fd80161fa81b6521401f2c682e605b922e20683e212f4003003800a0008dea38b81a5000c00e0028002034800e004800a2c58e363b18aee0fc9aba00c8b7602581ae27794862ab85820d6a30a7a18931003c00e004830e002a2de191806a03e8236087809d005c912070800e005802e00788d65f9850a5e3401f26c9b19005c912070800e007802623789560054027257800d007c8d2236801d004c02600280120b98b1600a869a045402b009800a00482e6024872a2c583861b8810a014401300280262c5802a0e1803a004800100ec02a2c58386009800a1ca88e900acb16009815a14d8e52002869a0004027002802a048802500acb46549802630a802a318402f67c850a6c9402b0979d225498835009c2f68d78be62d180e62c59f52009810602b4027009800a0bda35e2f58b46047807203980ae38b802600282f68d78bea2f581ae0038aee2d19526039802a1fa8e660a8839a19b838d00ac17e0ff824e2c582b20e1840241a8ae288f40270bd8ec9006c0460ec8285002c00a009815a0068622136401b00282622c58026056853600b8e5202a803a039804200383de748801a029806607f9e520f1400b009802e010800e00e830e8b7800a0c485a2007821e04f400b009815a00b81ea00a87a2002806100ac02a009402f00980420568ec600b8262015404309680f100bc0263b1815a14d8c621679d3a1668c8a83788c60f78b1600b802605680563b1402f0d9817e32b9d2209f9e62435402700e806e009825a01682f602f804200b8bee01e405b009825a01b803a2f7805a01d805d009c02601b9e3101ec00e022891207097be13f833501dc0b207080a201e800d009c0762e18c7a0208c9a18c86e205780ca0c3806e00e808e0218bde016805e0f9847a02c978a028821e009408f0c3887a63b83e611e821e5e240870bd806e00e8b1638b80362fb84428b590d5020cc7a0c3806e00e8b160248096023807e2f783860bd80be05883120228d2e0094077032806e00e8b1600c8b8601d808221e8bde38d8e2e0c4808607b82ba16040870d6a3da09440832e18032024864679840772c58b86044858274d831101bc2620378076023863205782b201b89d61629d36160406f18f806d01dc06e00d8be62fb8b76))))) (q (q (ReplayFast.packedGroup 3 0x2cf1e002828609082d6078802e0d08e8a2c2a06e2d09d8a008823e0fb898232a8da900bc28661481f900ac21a0fd4027039830d007c0ca043401b00083a9005c00219040130a18342090400b001830e0008049001c286086801a614804e0674003001800200480f1001c0060028cca000807e0048b163789ab9003c7f2011870209040070008012081806a0048b86000807e31e86e22c5838618c800a0fc8e2e41980ca6149e1e15340030008e96003800a2c5800639382e60568535001c63e000c00e0028b1603280024198c5e0018dee3928be600d400300380120028002) (ReplayFast.packedGroup 2 0xc980120b5800a61481867a9818a05e89e20a382a608f89e60038e8a3af9d8a00a83ed003c0067638f1e1fc800e3b78241002c012001819e04c801d000c00a08c8002005801a07382d5002c00a004c026001400b001920e001838a06580460ef96c2067400700280ca004800600f83c6)) (ReplayFast.packedGroup 1 0x180120008d2a01186fa0019c32000c002001835a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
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
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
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
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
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
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h32 h56 h70 h78 h84 h90 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31336 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z922 84),(zp true [11,47,61] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 Z1607 127),(zp false [3,27,53] [] 0 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk49.2.1.2.1.2.1,(zp false [30,53,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z167 u20 20),(m.conC 7 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,(zp true [21,38,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1880,(zp false [9,17,54] [] 0 0 (by decide)),Z1880,Z1880⟩,(R u127 (zu 54 1 [62,38,22] (by decide)) 127)⟩,⟨⟨Z347,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z347,Z347⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R (zp true [31,47,59] [] 0 0 (by decide)) u32 32),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2175,(zp false [17,51,54] [] 0 0 (by decide)),Z2175,Z2175⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,31,47] [] 0 0 (by decide)) u32 32),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1423,(zp false [27,53] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.2.1.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 6 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z980,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z980,Z980⟩,⟨(R Z1673 u94 94),(zp false [3,33,53] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R (R (zl 51 0 [50,55,59,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z189,(zp true [7,61] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1965 u6 6),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u16 Z373 16),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1267,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1267,Z1267⟩,⟨bk107.2.1.1.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R Z614 u80 80),(zp true [11,14,21] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp false [51,53] [40] 1 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R (R Z2484 u80 80) u111 111),(zp false [23,53,57] [] 0 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1029 84),(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1778 u102 102),(zp false [6,17,39] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u70 Z285 70),(zp true [14,26] [16] 1 0 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1163,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1163,Z1163⟩,⟨Z2049,(zp false [17,20,51] [] 0 0 (by decide)),Z2049,Z2049⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1341 90),(zp false [9,20] [40] 1 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,27,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1505,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1505,Z1505⟩,⟨bk113.1.1.2.2.1,(zp false [27,33,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 9 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1064,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1064,Z1064⟩,⟨Z1840,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z1840,Z1840⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z328,(zp true [21,35] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1185,(R (R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1185,Z1185⟩,⟨Z2084,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2084,Z2084⟩,(zu 59 1 [63,51,27] (by decide))⟩,⟨⟨(R u78 Z503 78),(zp true [7,21,35] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1368,(zp false [20,33] [40] 1 0 (by decide)),Z1368,Z1368⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z1572,(zp false [3,20,51] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z953,(zp true [14,21,26] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R u127 Z1611 127),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.2.1.1.1.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z175 84),(zp true [7,11] [32] 0 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1110,(zp true [21,41,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1886,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z351,(zp true [28,59] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R u84 Z1228 84),(R (R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2179,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u16 Z571 16),(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [23,30,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1017 84),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [11,22] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1151,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1151,Z1151⟩,⟨Z2006,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z386,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z386,Z386⟩,⟨(R Z1279 u26 26),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.1.1,(zp false [18,53,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u84 Z1457 84),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk49.1.1.1.2.1,(zp false [24,30,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 51 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1033 84),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1782 u102 102),(zp false [6,18,39] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z300,(zp true [14,35] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1167,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨Z2054,(zp false [17,23,24] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [7,11,59] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),(zp false [17,23] [40] 1 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u127 (zu 63 1 [62,61,59] (by decide)) 127)⟩,⟨⟨Z750,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1510,(zp false [3,17,53] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1070,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1070,Z1070⟩,⟨Z1849,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u102 102) u120 120)⟩,⟨⟨Z332,(zp true [21,47] [16] 1 0 (by decide)),Z332,Z332⟩,⟨Z1189,(zp true [28,59,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R (R Z2098 u102 102) u120 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,21,59] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1387,(zp false [20,54] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1589,(zp false [3,23,24] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z959 u20 20),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 Z1617 127),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.2.1.2.1.1,(zp false [39,54,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z179 84),(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1125,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1125,Z1125⟩,⟨bk45.1.1.2.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z359,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z359,Z359⟩,⟨(R u84 Z1233 84),(R (R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2203,(zp false [18,23,33] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1443 90),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,33,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 2 (by decide)),Z35,Z35⟩,⟨(R u84 Z1021 84),(zp true [14,28,59] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,53,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u84 (zu 51 1 [59,35,19] (by decide)) 84)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1155,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z2026,(zp false [17,18,23] [] 0 0 (by decide)),Z2026,Z2026⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u70 Z395 70),(zp true [41,59] [32] 0 1 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1286 90),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [20,23,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (zu 62 1 [63,58,54] (by decide)) 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,14,59] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,(zp false [3,6,53] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1037 84),(zp true [14,47,59] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z309,(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),Z309,Z309⟩,⟨Z1177,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z1177,Z1177⟩,⟨Z2062,(zp false [17,23,33] [] 0 0 (by decide)),Z2062,Z2062⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [7,14,28] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [18,20] [40] 1 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u127 (zu 63 1 [62,59,31] (by decide)) 127)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1516 u94 94),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 2 (by decide)),Z139,Z139⟩,⟨Z1091,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1091,Z1091⟩,⟨Z1859,(zp false [6,39,51] [] 0 0 (by decide)),Z1859,Z1859⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z336,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Z336,Z336⟩,⟨Z1193,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u102 102),Z1193,Z1193⟩,⟨Z2102,(zp false [17,30,53] [] 0 0 (by decide)),Z2102,Z2102⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1400,(zp false [23,27] [40] 1 0 (by decide)),Z1400,Z1400⟩,⟨bk109.1.2.1.1.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1599,(zp false [3,23,39] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z968 84),(zp true [14,21,59] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1658,(zp false [3,30,39] [] 0 0 (by decide)),Z1658,Z1658⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R u84 Z184 84),(zp true [7,47] [32] 0 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u70 Z1133 70),(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1939 u102 102),(zp false [9,23,53] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨Z363,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨Z1241,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1241,Z1241⟩,⟨bk43.1.2.2.1.2.2,(zp false [18,27,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z605,(zp true [7,47,59] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1449,(zp false [30,39] [40] 1 0 (by decide)),Z1449,Z1449⟩,⟨Z2475,(zp false [23,39,63] [] 0 0 (by decide)),Z2475,Z2475⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1025 84),(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1754,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z1754,Z1754⟩,bk49.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1159,(zp true [26,28,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R Z2044 u111 111),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1306,(zp false [3,53] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,21,35] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1475,(zp false [3,9,39] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1041 84),(zp true [21,22,26] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z323,(zp true [14,59] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1181,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1181,Z1181⟩,⟨(R Z2074 u56 56),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,14,59] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1360,(zp false [20,24] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.2.1.1.1,(zp false [20,33,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1541 u26 26) u32 32),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨bk49.1.2.2.1.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨Z163,(m.conC 0 (by decide)),Z163,Z163⟩,⟨Z1096,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨Z1875,(zp false [6,53,54] [] 0 0 (by decide)),Z1875,Z1875⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨Z343,(zp true [22,47] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1200,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,28,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1409,(zp false [23,54] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk45.2.2.1.1.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z906 u20 20),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1603,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1603,Z1603⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 34 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u127 Z1608 127),(zp false [3,27,57] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk49.2.1.2.1.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z172,(zb 61 4 (by decide)),Z172,Z172⟩,⟨Z1104,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1104,Z1104⟩,⟨Z1882,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z1882,Z1882⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z348,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z348,Z348⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [31,47,61] [] 0 0 (by decide)) u32 32),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2176,(zp false [17,53,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z559,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z559,Z559⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨bk109.2.2.1.1.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z981,(zp true [14,22,59] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [3,33,54] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R (R (zl 51 0 [49,55,59,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z194,(zp true [11,14] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1148,(R (zp true [22,31,61] [] 0 0 (by decide)) u32 32),Z1148,Z1148⟩,⟨(R Z1967 u6 6),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R u70 Z380 70),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1275 u26 26),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨Z615,(zp true [11,14,28] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp false [53,57] [40] 1 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R (R Z2485 u80 80) u111 111),(zp false [23,53,63] [] 0 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1030 84),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1779 u102 102),(zp false [6,17,51] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zp true [14,26] [32] 0 1 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1164,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1164,Z1164⟩,⟨Z2050,(zp false [17,20,53] [] 0 0 (by decide)),Z2050,Z2050⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1342 90),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [11,21,59] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1506,(zp false [3,17,33] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.1.2.1,(zp false [27,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1065,(zp true [21,26,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1841,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z1841,Z1841⟩,(R (R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102) u120 120)⟩,⟨⟨Z329,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z329,Z329⟩,⟨Z1186,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1186,Z1186⟩,⟨Z2093,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1371,(zp false [20,39] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.2.2.1,(zp false [20,39,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,31,47] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1583,(zp false [3,20,53] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 37 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z954,(zp true [14,21,28] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1612,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1612,Z1612⟩,⟨bk113.2.1.2.1.2.2,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z176,(zp true [7,14] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1113,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1113,Z1113⟩,⟨Z1887,(zp false [9,20,39] [] 0 0 (by decide)),Z1887,Z1887⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z352,(R (zp true [31,47] [32] 0 1 (by decide)) u32 32),Z352,Z352⟩,⟨Z1229,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1229,Z1229⟩,⟨Z2195,(zp false [18,20,39] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1440 90),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [23,33,39] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1018 84),(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [11,28] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1152,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z2021,(zp false [9,33,53] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨Z389,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z389,Z389⟩,⟨Z1280,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),Z1280,Z1280⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [11,14,41] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1458,(zp false [3,6,30] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk49.1.1.1.2.2.1,(zp false [24,39,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 51 4 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1034 84),(zp true [14,38,59] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1784,(zp false [6,18,53] [] 0 0 (by decide)),Z1784,Z1784⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z302,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z302,Z302⟩,⟨Z1168,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1168,Z1168⟩,⟨Z2056,(zp false [17,23,27] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [7,11,61] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1349 90),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u127 (zu 63 1 [62,61,47] (by decide)) 127)⟩,⟨⟨Z764,(zp true [11,22,61] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R Z1513 u94 94),(zp false [3,18,20] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1083,(zp true [21,28,47] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1850,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z1850,Z1850⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z333,(zp true [21,47] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1190,(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),Z1190,Z1190⟩,⟨(R (R Z2099 u102 102) u120 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,21,61] [] 0 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1388,(zp false [20,57] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨bk109.1.2.2.1.1,(zp false [20,53,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1593 u32 32),(zp false [3,23,27] [] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk113.1.2.2.1.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 39 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(zp true [14,21,41] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 Z1618 127),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk113.2.1.1.1.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z181 84),(zp true [7,35] [32] 0 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u70 Z1127 70),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨Z360,(R (zp true [31,61] [16] 1 0 (by decide)) u32 32),Z360,Z360⟩,⟨Z1235,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1235,Z1235⟩,⟨Z2204,(zp false [18,23,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u16 Z584 16),(zp true [7,38,59] [] 0 0 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1445,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1445,Z1445⟩,⟨Z2435,(zp false [23,39,51] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1022 84),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1731,(zp false [3,53,57] [] 0 0 (by decide)),Z1731,Z1731⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1156,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨Z2032,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z398,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨(R u90 Z1287 90),(zp false [3,39] [40] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,(zp false [20,23,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u127 (zu 62 1 [63,54,30] (by decide)) 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,14,61] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,(zp false [3,9,20] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 53 2 (by decide)),Z88,Z88⟩,⟨(R u84 Z1038 84),(zp true [14,47,61] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,20,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z310,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z310,Z310⟩,⟨Z1178,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1178,Z1178⟩,⟨Z2064,(zp false [17,23,39] [] 0 0 (by decide)),Z2064,Z2064⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp false [18,23] [40] 1 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,30,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u127 (zu 63 1 [62,47,31] (by decide)) 127)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1517 u94 94),(zp false [3,18,53] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2521 113),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 8 (by decide)),Z141,Z141⟩,⟨Z1093,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1093,Z1093⟩,⟨Z1866,(zp false [6,39,53] [] 0 0 (by decide)),Z1866,Z1866⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z340,(zp true [21,59] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1194,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u102 102),Z1194,Z1194⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,33,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,22,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1403,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1403,Z1403⟩,⟨bk109.2.1.2.1.1,(zp false [23,24,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z883,Z883⟩,⟨Z1600,(zp false [3,23,51] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z969 84),(zp true [14,21,61] [] 0 0 (by decide)),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1660,(zp false [3,30,51] [] 0 0 (by decide)),Z1660,Z1660⟩,(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z185,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z185,Z185⟩,⟨Z1134,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1134,Z1134⟩,⟨Z1949,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z1949,Z1949⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u84 Z1244 84),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u43 Z2225 43),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z611,(zp true [7,47,61] [] 0 0 (by decide)),Z611,Z611⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp false [33,53] [40] 1 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2478,(zp false [23,51,53] [] 0 0 (by decide)),Z2478,Z2478⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1026 84),(R (zp true [14,31,47] [] 0 0 (by decide)) u32 32),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1755,(zp false [6,17,20] [] 0 0 (by decide)),Z1755,Z1755⟩,bk49.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zp true [11,61] [32] 0 1 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1160,(zp true [26,28,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2046 u111 111),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1335 90),(zp false [6,20] [40] 1 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1477,(zp false [3,9,53] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 54 2 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1044,(R (zp true [21,22,31] [] 0 0 (by decide)) u32 32),Z1044,Z1044⟩,⟨bk107.1.2.1.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨Z324,(zp true [14,61] [16] 1 0 (by decide)),Z324,Z324⟩,⟨Z1182,(R (zp true [28,31,59] [] 0 0 (by decide)) u32 32),Z1182,Z1182⟩,⟨(R Z2075 u56 56),(zp false [17,24,39] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [7,14,61] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1361,(zp false [20,27] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨(R u16 Z784 16),(zp true [11,28,59] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(zp false [3,20,30] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(m.conC 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1097,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1097,Z1097⟩,⟨Z1876,(zp false [9,17,20] [] 0 0 (by decide)),Z1876,Z1876⟩,(R u127 (zu 54 1 [52,62,22] (by decide)) 127)⟩,⟨⟨Z344,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z344,Z344⟩,⟨Z1201,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,39,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1410,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1410,Z1410⟩,⟨bk45.2.1.2.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [11,41,61] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1604,(zp false [3,24,39] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 35 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1609,(zp false [3,27,63] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.2.1.1,(zp false [33,51,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z173 84),(zb 61 5 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1106,(zp true [21,41,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1884,(zp false [9,20,23] [] 0 0 (by decide)),Z1884,Z1884⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z349,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),Z349,Z349⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2177,(zp false [17,53,63] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z565,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z565,Z565⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z988,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,39,51] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,21] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1149,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z1969 u6 6),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u70 Z382 70),(R (R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u102 102) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1276 u26 26),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨(R Z616 u80 80),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1455 90),(zp false [53,63] [40] 1 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [24,27,63] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1031 84),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1780 u102 102),(zp false [6,17,53] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,bk113.2.2.1.1.1⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [14,28] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1165,(R (R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1165,Z1165⟩,⟨Z2051,(zp false [17,20,54] [] 0 0 (by decide)),Z2051,Z2051⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z455,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z455,Z455⟩,⟨(R u90 Z1343 90),(zp false [9,53] [40] 1 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z724,(zp true [11,21,61] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1507,(zp false [3,17,39] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.2.1.1,(zp false [27,53,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1067,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1067,Z1067⟩,⟨Z1843,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z1843,Z1843⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u102 102) u120 120)⟩,⟨⟨Z330,(zp true [21,41] [16] 1 0 (by decide)),Z330,Z330⟩,⟨Z1187,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R Z2096 u102 102) u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [7,21,47] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1383,(zp false [20,51] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk109.2.1.1.1.1,(zp false [20,39,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1584,(zp false [3,20,57] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 37 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z957 u20 20),(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 Z1613 127),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.2.1.2.2.1,(zp false [39,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zp true [7,21] [32] 0 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1119 u6 6),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1888,(zp false [9,20,53] [] 0 0 (by decide)),Z1888,Z1888⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z353,(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u56 56) u120 120),Z353,Z353⟩,⟨Z1230,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1230,Z1230⟩,⟨Z2201,(zp false [18,20,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,33,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1019 84),(zp true [14,28,47] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,39,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u84 (zu 51 1 [49,59,19] (by decide)) 84)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1153,(zp true [22,38,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2022,(zp false [9,39,53] [] 0 0 (by decide)),Z2022,Z2022⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R u70 Z391 70),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1281 90),(zp false [20] [40,46] 1 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u127 (zu 62 1 [63,60,54] (by decide)) 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,14,47] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u84 Z1459 84),(zp false [3,6,33] [] 0 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk49.1.1.2.1.2.1,(zp false [24,39,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 51 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1035 84),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z305,(zp true [14,47] [16] 1 0 (by decide)),Z305,Z305⟩,⟨Z1175,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1175,Z1175⟩,⟨Z2058,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,14,21] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1353 90),(zp false [17,39] [40] 1 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u127 (zu 63 1 [62,61,31] (by decide)) 127)⟩,⟨⟨Z767,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z767,Z767⟩,⟨(R Z1514 u94 94),(zp false [3,18,23] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 59 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1089,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1089,Z1089⟩,⟨Z1853,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,(R (R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56) u63 63)⟩,⟨⟨Z334,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Z334,Z334⟩,⟨Z1191,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1191,Z1191⟩,⟨(R Z2100 u120 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1391,(zp false [20,63] [40] 1 0 (by decide)),Z1391,Z1391⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1596 u32 32) u63 63),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 39 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z962,(zp true [14,21,47] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1619,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1619,Z1619⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z182,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z182,Z182⟩,⟨Z1128,(zp true [21,59,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u16 Z361 16),(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1238 84),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2206,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z589,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1446,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1446,Z1446⟩,⟨(R u16 Z2455 16),(zp false [23,39,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 10 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1023 84),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1742,(zp false [3,53,63] [] 0 0 (by decide)),Z1742,Z1742⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1157,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1157,Z1157⟩,⟨Z2038,(zp false [17,20,23] [] 0 0 (by decide)),Z2038,Z2038⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1290 90),(zp false [3,39] [40] 1 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,21,22] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1471,(zp false [3,9,23] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 53 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1039 84),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z320,(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1179,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z1179,Z1179⟩,⟨Z2067,(zp false [17,23,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [7,14,47] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,30,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1528,(zp false [3,20,23] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨Z2522,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 59 4 (by decide)),Z159,Z159⟩,⟨Z1094,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1094,Z1094⟩,⟨Z1869,(zp false [6,39,54] [] 0 0 (by decide)),Z1869,Z1869⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z341,(zp true [21,61] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1195,(R (R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u56 56) u102 102) u120 120),Z1195,Z1195⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,33,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,22,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1407,(zp false [23,39] [40] 1 0 (by decide)),Z1407,Z1407⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 3 2 (by decide))⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1601,(zp false [3,23,53] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z970 84),(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1669,(zp false [3,30,53] [] 0 0 (by decide)),Z1669,Z1669⟩,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨(R u84 Z186 84),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1137 70),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1955,(zp false [9,27,53] [] 0 0 (by decide)),Z1955,Z1955⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [35,59] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1251 u120 120),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1451 90),(zp false [39,53] [40] 1 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R Z2482 u111 111),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1027 84),(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1756,(zp false [6,17,23] [] 0 0 (by decide)),Z1756,Z1756⟩,bk49.2.1.2.2.1⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [14,21] [16] 1 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1161,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1161,Z1161⟩,⟨(R Z2047 u111 111),(zp false [17,20,33] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1336 90),(zp false [6,23] [40] 1 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,27,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,21,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1490,(zp false [3,17,20] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.1.1.2.1,(zp false [27,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1057,(zp true [21,22,47] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1833,(zp false [6,27,53] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z325,(zp true [14,61] [32] 0 1 (by decide)),Z325,Z325⟩,⟨Z1183,(R (zp true [28,31,61] [] 0 0 (by decide)) u32 32),Z1183,Z1183⟩,⟨Z2080,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u90 Z499 90),(zp true [7,21,22] [] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1362,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1362,Z1362⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120)⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp false [3,20,33] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.1.2.1.2.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 61 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨Z1877,(zp false [9,17,23] [] 0 0 (by decide)),Z1877,Z1877⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨Z345,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),Z345,Z345⟩,⟨Z1204,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1204,Z1204⟩,⟨Z2155,(zp false [17,39,63] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1411,(zp false [24,53] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u127 Z1605 127),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 37 0 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z936,(zp true [14,21,22] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1610,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1610,Z1610⟩,⟨bk49.2.1.1.2.2.2,(zp false [33,51,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z174,(m.conC 6 (by decide)),Z174,Z174⟩,⟨Z1108,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1885,(zp false [9,20,27] [] 0 0 (by decide)),Z1885,Z1885⟩,bk49.2.2.2.1.1⟩,⟨⟨Z350,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z350,Z350⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨Z2178,(zp false [18,20,27] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z568,(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),Z568,Z568⟩,⟨(R (R Z1437 u20 20) u26 26),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1016 84),(zp true [14,26,47] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1676 u80 80),(zp false [3,39,53] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u84 (zu 51 1 [50,59,19] (by decide)) 84)⟩,⟨⟨bk1.2.1.2.2.2.2,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1150,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1150,Z1150⟩,⟨Z1996,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u70 Z383 70),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1278 u26 26),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R Z617 u80 80),(zp true [11,14,35] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1456 84),(zp false [3,6,20] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 51 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1032 84),(R (R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1781,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1781,Z1781⟩,bk113.2.2.2.1.1⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1166,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1166,Z1166⟩,⟨Z2053,(zp false [17,20,63] [] 0 0 (by decide)),Z2053,Z2053⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨Z459,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨(R u90 Z1347 90),(zp false [17,20] [40] 1 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1509,(zp false [3,17,51] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.2.1.1.1,(zp false [27,57,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1068,(R (zp true [21,28,31] [] 0 0 (by decide)) u32 32),Z1068,Z1068⟩,⟨Z1847,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z1847,Z1847⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u102 102)⟩,⟨⟨Z331,(zp true [21,41] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1188,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1188,Z1188⟩,⟨(R Z2097 u102 102),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z512,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨Z1385,(zp false [20,53] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk109.1.2.2.1.2,(zp false [20,39,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 0 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1586,(zp false [3,20,63] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z958 u20 20),(zp true [14,21,35] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u127 Z1614 127),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.2.1.2.1.2.1,(zp false [39,53,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z178,(zp true [7,26] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R u70 Z1124 70),(zp true [21,47,61] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1889,(zp false [9,20,54] [] 0 0 (by decide)),Z1889,Z1889⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1232 84),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2202,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z579,(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z579,Z579⟩,⟨(R u90 Z1442 90),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,33,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1020 84),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,51,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [11,35] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1154,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1154,Z1154⟩,⟨Z2025,(zp false [9,51,53] [] 0 0 (by decide)),Z2025,Z2025⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u70 Z392 70),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1283 90),(zp false [3,20] [40] 1 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,23,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u127 (zu 62 1 [63,60,30] (by decide)) 127)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,(zp false [3,6,39] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1036 84),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1807,(zp false [6,20,27] [] 0 0 (by decide)),Z1807,Z1807⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z308,(zp true [14,47] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1176,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1176,Z1176⟩,⟨Z2060,(zp false [17,23,30] [] 0 0 (by decide)),Z2060,Z2060⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [7,14,22] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp false [17,53] [40] 1 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u127 (zu 63 1 [62,59,47] (by decide)) 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,26,35] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1515 u94 94),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1090,(zp true [21,28,59] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1856,(zp false [6,33,39] [] 0 0 (by decide)),Z1856,Z1856⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z335,(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨Z1192,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1192,Z1192⟩,⟨(R (R Z2101 u102 102) u120 120),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,bk45.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,22,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1397,(zp false [23,24] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1597 u32 32) u63 63),(zp false [3,23,33] [] 0 0 (by decide)),(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 30 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z967 84),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1656,(zp false [3,30,33] [] 0 0 (by decide)),Z1656,Z1656⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨(R u84 Z183 84),(zp true [7,41] [32] 0 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u70 Z1131 70),(zp true [22,26,28] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u16 Z362 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 Z1239 84),(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨Z599,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z599,Z599⟩,⟨(R u84 Z1448 84),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2456,(zp false [23,39,57] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1024 84),(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1748,(zp false [3,57,63] [] 0 0 (by decide)),Z1748,Z1748⟩,bk49.2.2.1.1.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1158,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z2043 u111 111),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z406,(zp true [47,59] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1293,(zp false [3,39] [46] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1474,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1474,Z1474⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 54 0 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨(R u84 Z1040 84),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨Z321,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z321,Z321⟩,⟨Z1180,(R (zp true [28,31,47] [] 0 0 (by decide)) u32 32),Z1180,Z1180⟩,⟨(R Z2072 u56 56),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp false [20,23] [40] 1 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,28,47] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(zp false [3,20,27] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 59 5 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,(zp true [21,35,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1873,(zp false [6,39,63] [] 0 0 (by decide)),Z1873,Z1873⟩,(R (zl 54 0 [52,50,62,38,22] (by decide)) u63 63)⟩,⟨⟨Z342,(zp true [21,61] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1197,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u102 102),Z1197,Z1197⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,33,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1408,(zp false [23,53] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u127 Z1602 127),(zp false [3,23,54] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z971 84),(zp true [14,22,47] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20)⟩,⟨⟨(R u84 Z187 84),(zp true [7,59] [32] 0 1 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u70 Z1140 70),(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨Z372,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z372,Z372⟩,⟨Z1254,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1452 90),(zp false [39,63] [40] 1 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2483 u80 80) u111 111),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 48 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1028 84),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1772,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1772,Z1772⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zp true [14,21] [32] 0 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1162,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),Z1162,Z1162⟩,⟨(R Z2048 u111 111),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [59,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1337 90),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,27,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,21,47] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1503,(zp false [3,17,23] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.2.1.2.2,(zp false [27,33,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 54 5 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1063,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1063,Z1063⟩,⟨Z1837,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z1837,Z1837⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u102 102) u120 120)⟩,⟨⟨Z326,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),Z326,Z326⟩,⟨Z1184,(zp true [28,35,59] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2082,(zp false [17,27,53] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,21,26] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1365,(zp false [20,30] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 Z2312 45),(zp false [20,39,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(zp false [3,20,39] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.2.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 61 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1100,(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),Z1100,Z1100⟩,⟨Z1879,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z1879,Z1879⟩,(R u127 (zu 54 1 [50,62,22] (by decide)) 127)⟩,⟨⟨Z346,(zp true [26,47] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2174,(zp false [17,51,53] [] 0 0 (by decide)),Z2174,Z2174⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1413,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1413,Z1413⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(zp true [11,47,59] [] 0 0 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1606,(zp false [3,27,39] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2575,(zp false [30,33,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 33 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
